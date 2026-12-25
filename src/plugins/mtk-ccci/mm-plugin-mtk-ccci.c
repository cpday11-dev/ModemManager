/* SPDX-License-Identifier: GPL-2.0-or-later */
/*
 * ModemManager plugin for mainline MediaTek MT6789 CCCI/DPMAIF WWAN modems
 * (/dev/wwan0at0 + wwan0..wwan7).
 *
 * Adapted for the mainline Linux WWAN subsystem from Zinwa Q25's
 * mm-plugin-mtk-ccci.c (GPL-2.0-or-later).
 */
#include <config.h>
#include <errno.h>
#include <fcntl.h>
#include <gmodule.h>
#include <string.h>
#include <unistd.h>

#include "mm-plugin-common.h"
#include "mm-base-modem-at.h"
#include "mm-base-sim.h"
#include "mm-bind.h"
#include "mm-broadband-modem.h"
#include "mm-broadband-bearer.h"
#include "mm-bearer-list.h"
#include "mm-iface-modem.h"
#include "mm-iface-modem-3gpp.h"
#include "mm-iface-modem-messaging.h"
#include "mm-iface-modem-voice.h"
#include "mm-call-list.h"
#include "mm-kernel-device.h"
#include "mm-log-object.h"
#include "mm-modem-helpers.h"
#include "mm-modem-helpers-mtk-ccci.h"
#include "mm-ims-bridge-mtk-ccci.h"

/* Forward declarations for DSDS in-process coordination across SIM1/SIM2 modems */
#define MM_TYPE_BROADBAND_MODEM_MTK_CCCI (mm_broadband_modem_mtk_ccci_get_type ())
G_DECLARE_FINAL_TYPE (MMBroadbandModemMtkCcci, mm_broadband_modem_mtk_ccci,
                      MM, BROADBAND_MODEM_MTK_CCCI, MMBroadbandModem)

static GList    *mtk_ccci_modems = NULL;
static gboolean  mtk_ccci_cfun4_in_progress = FALSE;
static GList    *mtk_ccci_cfun4_waiters = NULL;
static gboolean  mtk_ccci_efun_in_progress = FALSE;
static GQueue    mtk_ccci_efun_queue = G_QUEUE_INIT;

static guint                    mtk_ccci_compute_efun_mask (void);
static gboolean                 mtk_ccci_any_peer_radio_wanted (MMBroadbandModemMtkCcci *self);
static gboolean                 mtk_ccci_any_peer_data_allowed (MMBroadbandModemMtkCcci *self);
static MMBroadbandModemMtkCcci *mtk_ccci_find_peer_modem (MMBroadbandModemMtkCcci *self);
static void                     mtk_ccci_set_data_allowed (MMBroadbandModemMtkCcci *self, gboolean allowed);

typedef struct {
    MMBaseModemAtCommand commands[12];
    gchar *set_apn_creds;
    gchar *set_apn_params;
    gchar *initial_apn;
    gboolean apn_locked;
    GError *error;
} ApnSetup;

static MMBaseModemAtResponseProcessorResult
apn_lock_processor (MMBaseModem *self, gpointer user_data, const gchar *command,
                    const gchar *response, gboolean last_command,
                    const GError *error, GVariant **result,
                    GError **result_error)
{
    ApnSetup *ctx = user_data;

    if (error) {
        *result_error = g_error_copy (error);
        return MM_BASE_MODEM_AT_RESPONSE_PROCESSOR_RESULT_FAILURE;
    }
    ctx->apn_locked = TRUE;
    *result = NULL;
    return MM_BASE_MODEM_AT_RESPONSE_PROCESSOR_RESULT_CONTINUE;
}

static MMBaseModemAtResponseProcessorResult
apn_unlock_processor (MMBaseModem *self, gpointer user_data, const gchar *command,
                      const gchar *response, gboolean last_command,
                      const GError *error, GVariant **result,
                      GError **result_error)
{
    ApnSetup *ctx = user_data;

    if (error) {
        *result_error = g_error_copy (error);
        return MM_BASE_MODEM_AT_RESPONSE_PROCESSOR_RESULT_FAILURE;
    }
    ctx->apn_locked = FALSE;
    *result = NULL;
    return MM_BASE_MODEM_AT_RESPONSE_PROCESSOR_RESULT_CONTINUE;
}

static void
apn_setup_free (ApnSetup *ctx)
{
    g_free (ctx->set_apn_creds);
    g_free (ctx->set_apn_params);
    g_free (ctx->initial_apn);
    g_clear_error (&ctx->error);
    g_free (ctx);
}

static void
apn_unlock_ready (MMBaseModem *modem, GAsyncResult *res, GTask *task)
{
    ApnSetup *ctx = g_task_get_task_data (task);
    g_autoptr(GError) error = NULL;

    mm_base_modem_at_command_finish (modem, res, &error);
    if (error)
        mm_obj_warn (modem, "APN lock rollback failed: %s", error->message);
    g_task_return_error (task, g_steal_pointer (&ctx->error));
    g_object_unref (task);
}

static void
apn_sequence_ready (MMBaseModem *modem, GAsyncResult *res, GTask *task)
{
    ApnSetup *ctx = g_task_get_task_data (task);

    mm_base_modem_at_sequence_finish (modem, res, NULL, &ctx->error);
    if (ctx->error) {
        if (ctx->apn_locked) {
            ctx->apn_locked = FALSE;
            mm_base_modem_at_command (modem, "+EAPNLOCK=0", 10, FALSE,
                                      (GAsyncReadyCallback) apn_unlock_ready, task);
            return;
        }
        g_task_return_error (task, g_steal_pointer (&ctx->error));
        g_object_unref (task);
        return;
    }
    g_task_return_boolean (task, TRUE);
    g_object_unref (task);
}

static guint
mtk_auth_type (const gchar *user, const gchar *password, MMBearerAllowedAuth auth)
{
    if ((!user || !*user) && (!password || !*password))
        return 0;
    if (auth == MM_BEARER_ALLOWED_AUTH_PAP)
        return 1;
    if (auth == MM_BEARER_ALLOWED_AUTH_NONE)
        return 0;
    /*
     * Matches stock Android libmtk-ril.so RmcDcUtility::getAuthType():
     * 0=NONE, 1=PAP, 2=CHAP (PAP_OR_CHAP=3 is mapped to 2).
     */
    return 2;
}

static const gchar *
mtk_ip_protocol (MMBearerIpFamily family)
{
    if (family == MM_BEARER_IP_FAMILY_IPV4)
        return "IP";
    if (family == MM_BEARER_IP_FAMILY_IPV6)
        return "IPV6";
    return "IPV4V6";
}

static gboolean
mtk_ip_family_supported (MMBearerIpFamily family)
{
    return family == MM_BEARER_IP_FAMILY_NONE ||
           family == MM_BEARER_IP_FAMILY_ANY ||
           !!(family & (MM_BEARER_IP_FAMILY_IPV4 |
                        MM_BEARER_IP_FAMILY_IPV6 |
                        MM_BEARER_IP_FAMILY_IPV4V6));
}

static void
configure_apn (MMBaseModem *modem, const gchar *apn,
               const gchar *user, const gchar *password,
               MMBearerIpFamily family, MMBearerAllowedAuth auth,
               gboolean set_initial_attach,
               GAsyncReadyCallback callback, gpointer user_data)
{
    /*
     * Sequence verified against stock Android /vendor/lib64/libmtk-ril.so:
     *   +EGTYPE=4:         enable MTK 4G/EPS data mode
     *   lockAndClearApn(): AT+EAPNLOCK=1 -> AT+EAPNSET (clears APN table)
     *   syncApnItem():     AT+EAPNSET="<apn>",1,"<user>","<pwd>"
     *                      AT+EAPNSET="<apn>",2,"type=...;protocol=...;authtype=..."
     *   unlockApn():       AT+EAPNLOCK=0
     *   +ECNCFG=1,,,1,1,1: enable MTK cellular network config
     *   handleSetInitialAttachApnRequest():
     *                      AT+EIAAPN="<apn>",0,"<proto>","<proto>",<authtype>,"<user>","<pwd>"
     *   +EIAREG=1:         enable initial-EPS-attach registration URC
     */
    static const MMBaseModemAtCommand commands[] = {
        { "+EGTYPE=4", 10, FALSE, mm_base_modem_response_processor_no_result_continue },
        { "+EAPNLOCK=1", 10, FALSE, apn_lock_processor },
        { "+EAPNSET", 10, FALSE, mm_base_modem_response_processor_no_result_continue },
        { NULL, 10, FALSE, mm_base_modem_response_processor_no_result_continue },
        { NULL, 10, FALSE, mm_base_modem_response_processor_no_result_continue },
        { "+EAPNSET=\"ims\",1,\"\",\"\"", 10, FALSE, mm_base_modem_response_processor_no_result_continue },
        { "+EAPNSET=\"ims\",2,\"type=ims;protocol=IPV4V6;roaming_protocol=IPV4V6;authtype=0;carrier_enabled=1;max_conns=0;max_conns_time=0;wait_time=0;bearer_bitmask=0;inactive_timer=0\"",
          10, FALSE, mm_base_modem_response_processor_no_result_continue },
        { "+EAPNLOCK=0", 10, FALSE, apn_unlock_processor },
        { "+ECNCFG=1,,,1,1,1", 10, FALSE, mm_base_modem_response_processor_no_result_continue },
        { NULL, 10, FALSE, mm_base_modem_response_processor_no_result_continue },
        { "+EIAREG=1", 10, FALSE, mm_base_modem_response_processor_no_result_continue },
        { NULL }
    };
    GTask *task = g_task_new (modem, NULL, callback, user_data);
    ApnSetup *ctx = g_new0 (ApnSetup, 1);
    const gchar *u = user ? user : "";
    const gchar *p = password ? password : "";
    const gchar *proto = mtk_ip_protocol (family);
    guint authtype = mtk_auth_type (u, p, auth);

    G_STATIC_ASSERT (G_N_ELEMENTS (commands) == G_N_ELEMENTS (ctx->commands));
    memcpy (ctx->commands, commands, sizeof (commands));
    ctx->set_apn_creds = g_strdup_printf ("+EAPNSET=\"%s\",1,\"%s\",\"%s\"", apn, u, p);
    ctx->set_apn_params = g_strdup_printf (
        "+EAPNSET=\"%s\",2,\"type=default,supl;protocol=%s;roaming_protocol=%s;"
        "authtype=%u;carrier_enabled=1;max_conns=0;max_conns_time=0;wait_time=0;"
        "bearer_bitmask=0;inactive_timer=0\"", apn, proto, proto, authtype);
    ctx->commands[3].command = ctx->set_apn_creds;
    ctx->commands[4].command = ctx->set_apn_params;
    if (set_initial_attach) {
        ctx->initial_apn = g_strdup_printf ("+EIAAPN=\"%s\",0,\"%s\",\"%s\",%u,\"%s\",\"%s\"",
                                            apn, proto, proto, authtype, u, p);
        ctx->commands[9].command = ctx->initial_apn;
    } else {
        /* Skip +EIAAPN during data connect: changing IA APN on an already
         * attached LTE modem triggers a spurious +CGEV: ME DETACH that
         * aborts the immediately-following +EAPNACT with CME ERROR 5873. */
        ctx->commands[9].command = NULL;
    }
    g_task_set_task_data (task, ctx, (GDestroyNotify) apn_setup_free);
    mm_base_modem_at_sequence (modem, ctx->commands, ctx, NULL,
                               (GAsyncReadyCallback) apn_sequence_ready, task);
}

#define MM_TYPE_BEARER_MTK_CCCI (mm_bearer_mtk_ccci_get_type ())
G_DECLARE_FINAL_TYPE (MMBearerMtkCcci, mm_bearer_mtk_ccci, MM, BEARER_MTK_CCCI, MMBroadbandBearer)

struct _MMBearerMtkCcci {
    MMBroadbandBearer parent;
    GTask *pending;
    guint if_id;
    gboolean have_if_id;
    guint aid;
    gboolean have_aid;
};

G_DEFINE_TYPE (MMBearerMtkCcci, mm_bearer_mtk_ccci, MM_TYPE_BROADBAND_BEARER)

typedef enum {
    CONNECT_CONFIGURE_APN,
    CONNECT_RELEASE_PEER_ALLOW,
    CONNECT_ALLOW,
    CONNECT_ACTIVATE,
    CONNECT_WAIT_EIF,
    CONNECT_ACK_EIF,
    CONNECT_DNS,
    CONNECT_DONE,
} ConnectStep;

typedef struct {
    MMBaseModem *modem;
    MMBaseModem *eif_rx_modem;
    MMBroadbandModemMtkCcci *peer_modem;
    MMPortSerialAt *primary;
    ConnectStep step;
    gchar *apn;
    gchar *user;
    gchar *password;
    MMBearerIpFamily family;
    MMBearerAllowedAuth auth;
    gboolean activated;
    gboolean activate_retried;
    gboolean reset_retry_needed;
    gboolean have_eif_v4;
    gboolean have_eif_v6;
    gboolean link_lost;
    gboolean have_aid;
    guint aid;
    guint eif_id;
    guint eif_addr_type;
    MMMtkCcciEif eif_v4;
    MMMtkCcciEif eif_v6;
    guint wait_id;
    guint wait_count;
    guint dual_wait_count;
    GError *error;
    MMBearerIpConfig *ip_config;
    MMBearerIpConfig *ipv6_config;
    MMPort *data;
} ConnectContext;

static void connect_step (GTask *task);
static void connect_fail (GTask *task, GError *error);

static void
connect_context_free (ConnectContext *ctx)
{
    g_assert (!ctx->wait_id);
    g_clear_object (&ctx->modem);
    g_clear_object (&ctx->eif_rx_modem);
    g_clear_object (&ctx->peer_modem);
    g_clear_object (&ctx->primary);
    g_clear_object (&ctx->ip_config);
    g_clear_object (&ctx->ipv6_config);
    g_clear_object (&ctx->data);
    g_clear_error (&ctx->error);
    g_free (ctx->apn);
    g_free (ctx->user);
    g_free (ctx->password);
    g_free (ctx);
}

static void
connect_command (GTask *task, const gchar *command, guint timeout,
                 GAsyncReadyCallback callback)
{
    ConnectContext *ctx = g_task_get_task_data (task);

    mm_base_modem_at_command_full (ctx->modem, MM_IFACE_PORT_AT (ctx->primary),
                                   command, timeout, FALSE, FALSE, NULL, callback, task);
}

static void connect_cleanup (GTask *task);

static void
connect_cleanup_ready (MMBaseModem *modem, GAsyncResult *res, GTask *task)
{
    g_autoptr(GError) error = NULL;

    if (!mm_base_modem_at_command_full_finish (modem, res, &error))
        mm_obj_warn (g_task_get_source_object (task), "PDN rollback failed: %s", error->message);
    connect_cleanup (task);
}

static void
connect_cleanup_contrdp_ready (MMBaseModem *modem, GAsyncResult *res, GTask *task)
{
    ConnectContext *ctx = g_task_get_task_data (task);
    g_autoptr(GError) error = NULL;
    const gchar *response;
    guint cid = 0;

    response = mm_base_modem_at_command_full_finish (modem, res, &error);
    if (response && (mm_mtk_ccci_parse_contrdp_cid (response, ctx->apn, NULL, &cid) ||
                     mm_mtk_ccci_parse_contrdp_cid (response, NULL, NULL, &cid))) {
        g_autofree gchar *cmd = g_strdup_printf ("+EAPNACT=0,%u", cid);

        connect_command (task, cmd, 30, (GAsyncReadyCallback) connect_cleanup_ready);
        return;
    }
    connect_cleanup (task);
}

static void
connect_cleanup_edretry_ready (MMBaseModem *modem, GAsyncResult *res, GTask *task)
{
    g_autoptr(GError) error = NULL;

    if (!mm_base_modem_at_command_full_finish (modem, res, &error))
        mm_obj_dbg (g_task_get_source_object (task),
                    "PDN retry counter rollback ignored: %s", error->message);
    connect_cleanup (task);
}

static void
connect_cleanup (GTask *task)
{
    MMBearerMtkCcci *self = g_task_get_source_object (task);
    ConnectContext *ctx = g_task_get_task_data (task);

    if (ctx->activated) {
        ctx->activated = FALSE;
        if (ctx->have_aid) {
            g_autofree gchar *cmd = g_strdup_printf ("+EAPNACT=0,%u", ctx->aid);

            connect_command (task, cmd, 30, (GAsyncReadyCallback) connect_cleanup_ready);
        } else {
            connect_command (task, "+CGCONTRDP", 10,
                             (GAsyncReadyCallback) connect_cleanup_contrdp_ready);
        }
        return;
    }
    if (ctx->reset_retry_needed) {
        g_autofree gchar *cmd = g_strdup_printf ("+EDRETRY=1,\"%s\"", ctx->apn);

        ctx->reset_retry_needed = FALSE;
        connect_command (task, cmd, 10, (GAsyncReadyCallback) connect_cleanup_edretry_ready);
        return;
    }
    if (self->pending == task)
        self->pending = NULL;
    self->have_if_id = FALSE;
    self->have_aid = FALSE;
    g_task_return_error (task, g_steal_pointer (&ctx->error));
    g_object_unref (task);
}

static void
connect_fail (GTask *task, GError *error)
{
    ConnectContext *ctx = g_task_get_task_data (task);

    if (ctx->wait_id) {
        g_source_remove (ctx->wait_id);
        ctx->wait_id = 0;
    }
    ctx->error = error;
    connect_cleanup (task);
}

static gboolean
wait_eif (GTask *task)
{
    ConnectContext *ctx = g_task_get_task_data (task);

    ctx->wait_id = 0;
    ctx->wait_count++;
    connect_step (task);
    return G_SOURCE_REMOVE;
}

static gboolean
retry_activate (GTask *task)
{
    ConnectContext *ctx = g_task_get_task_data (task);

    ctx->wait_id = 0;
    connect_step (task);
    return G_SOURCE_REMOVE;
}

static void
retry_edretry_ready (MMBaseModem *modem, GAsyncResult *res, GTask *task)
{
    ConnectContext *ctx = g_task_get_task_data (task);
    GCancellable *cancellable = g_task_get_cancellable (task);
    g_autoptr(GError) error = NULL;

    if (!mm_base_modem_at_command_full_finish (modem, res, &error))
        mm_obj_dbg (g_task_get_source_object (task),
                    "PDN retry counter reset ignored: %s", error->message);
    if (cancellable && g_cancellable_is_cancelled (cancellable)) {
        connect_fail (task, g_error_new_literal (G_IO_ERROR, G_IO_ERROR_CANCELLED,
                                                 "CCCI connect cancelled"));
        return;
    }
    ctx->wait_id = g_timeout_add_seconds (2, (GSourceFunc) retry_activate, task);
}

static void
retry_deact_ready (MMBaseModem *modem, GAsyncResult *res, GTask *task)
{
    ConnectContext *ctx = g_task_get_task_data (task);
    GCancellable *cancellable = g_task_get_cancellable (task);
    g_autoptr(GError) error = NULL;
    g_autofree gchar *cmd = NULL;

    if (!mm_base_modem_at_command_full_finish (modem, res, &error))
        mm_obj_dbg (g_task_get_source_object (task),
                    "PDN pre-retry deactivate ignored: %s", error->message);
    if (cancellable && g_cancellable_is_cancelled (cancellable)) {
        connect_fail (task, g_error_new_literal (G_IO_ERROR, G_IO_ERROR_CANCELLED,
                                                 "CCCI connect cancelled"));
        return;
    }
    /* Clear MOLY per-APN data retry throttle (stock libmtk-ril.so requestResetMdDataRetryCount). */
    ctx->reset_retry_needed = FALSE;
    cmd = g_strdup_printf ("+EDRETRY=1,\"%s\"", ctx->apn);
    connect_command (task, cmd, 10, (GAsyncReadyCallback) retry_edretry_ready);
}

static void
retry_contrdp_ready (MMBaseModem *modem, GAsyncResult *res, GTask *task)
{
    ConnectContext *ctx = g_task_get_task_data (task);
    GCancellable *cancellable = g_task_get_cancellable (task);
    g_autoptr(GError) error = NULL;
    const gchar *response;
    guint cid = 0;

    response = mm_base_modem_at_command_full_finish (modem, res, &error);
    if (cancellable && g_cancellable_is_cancelled (cancellable)) {
        connect_fail (task, g_error_new_literal (G_IO_ERROR, G_IO_ERROR_CANCELLED,
                                                 "CCCI connect cancelled"));
        return;
    }
    if (response && (mm_mtk_ccci_parse_contrdp_cid (response, ctx->apn, NULL, &cid) ||
                     mm_mtk_ccci_parse_contrdp_cid (response, NULL, NULL, &cid))) {
        g_autofree gchar *cmd = g_strdup_printf ("+EAPNACT=0,%u", cid);

        mm_obj_msg (g_task_get_source_object (task),
                    "deactivating leftover PDN context cid %u before retry", cid);
        connect_command (task, cmd, 30, (GAsyncReadyCallback) retry_deact_ready);
        return;
    }
    /* No active non-IMS PDN to deactivate; proceed directly to retry throttle clear. */
    ctx->reset_retry_needed = FALSE;
    {
        g_autofree gchar *cmd = g_strdup_printf ("+EDRETRY=1,\"%s\"", ctx->apn);

        connect_command (task, cmd, 10, (GAsyncReadyCallback) retry_edretry_ready);
    }
}

static gboolean
write_sysfs_u32 (const gchar *path, guint value)
{
    g_autofree gchar *val = g_strdup_printf ("%u\n", value);
    gsize len = strlen (val);
    gsize off = 0;
    int fd;

    /*
     * Write directly rather than using g_file_set_contents(), which creates a
     * temporary file and calls rename() (always failing on sysfs).
     */
    fd = open (path, O_WRONLY | O_CLOEXEC);
    if (fd < 0)
        return FALSE;

    while (off < len) {
        ssize_t n = write (fd, val + off, len - off);

        if (n < 0) {
            if (errno == EINTR)
                continue;
            close (fd);
            return FALSE;
        }
        off += (gsize) n;
    }

    return close (fd) == 0;
}

static gboolean
bind_wwan_net_if_id (const gchar *ifname, guint net_if)
{
    g_autofree gchar *per_dev_path = NULL;

    if (!ifname || !*ifname)
        return FALSE;

    per_dev_path = g_strdup_printf ("/sys/class/net/%s/mtk_if_id", ifname);
    if (write_sysfs_u32 (per_dev_path, net_if))
        return TRUE;

    /* Fallback for older kernels exposing only wwan0_if_id on the platform device */
    if (g_str_equal (ifname, "wwan0"))
        return write_sysfs_u32 ("/sys/bus/platform/devices/d0cf000.modem/wwan0_if_id", net_if);

    return FALSE;
}

static void
connect_release_peer_ready (MMBaseModem *peer_modem, GAsyncResult *res, GTask *task)
{
    ConnectContext *ctx = g_task_get_task_data (task);
    GCancellable *cancellable = g_task_get_cancellable (task);
    g_autoptr(GError) error = NULL;

    if (!mm_base_modem_at_command_full_finish (peer_modem, res, &error))
        mm_obj_dbg (g_task_get_source_object (task),
                    "peer SIM +EDALLOW=0 handoff note: %s", error->message);
    mtk_ccci_set_data_allowed (MM_BROADBAND_MODEM_MTK_CCCI (peer_modem), FALSE);
    g_clear_object (&ctx->peer_modem);

    if (cancellable && g_cancellable_is_cancelled (cancellable)) {
        connect_fail (task, g_error_new_literal (G_IO_ERROR, G_IO_ERROR_CANCELLED,
                                                 "CCCI connect cancelled"));
        return;
    }
    ctx->step++;
    connect_step (task);
}

static void
connect_command_ready (MMBaseModem *modem, GAsyncResult *res, GTask *task)
{
    ConnectContext *ctx = g_task_get_task_data (task);
    GError *error = NULL;
    const gchar *response;

    response = mm_base_modem_at_command_full_finish (modem, res, &error);
    if (!response) {
        GCancellable *cancellable = g_task_get_cancellable (task);

        if (cancellable && g_cancellable_is_cancelled (cancellable)) {
            if (ctx->step == CONNECT_ACTIVATE)
                ctx->reset_retry_needed = TRUE;
            g_clear_error (&error);
            connect_fail (task, g_error_new_literal (G_IO_ERROR, G_IO_ERROR_CANCELLED,
                                                     "CCCI connect cancelled"));
            return;
        }
        if (ctx->step == CONNECT_ACTIVATE && !ctx->have_eif_v4 && !ctx->have_eif_v6) {
            ctx->reset_retry_needed = TRUE;
            if (!ctx->activate_retried) {
                ctx->activate_retried = TRUE;
                ctx->activated = FALSE;
                ctx->link_lost = FALSE;
                mm_obj_warn (g_task_get_source_object (task),
                             "PDN activation failed (%s); resetting PDN/retry state and retrying once in 2s",
                             error->message);
                g_clear_error (&error);
                connect_command (task, "+CGCONTRDP", 10,
                                 (GAsyncReadyCallback) retry_contrdp_ready);
                return;
            }
        }
        g_prefix_error (&error, "CCCI connect step %u: ", ctx->step);
        connect_fail (task, error);
        return;
    }
    if (ctx->step == CONNECT_ALLOW)
        mtk_ccci_set_data_allowed (MM_BROADBAND_MODEM_MTK_CCCI (modem), TRUE);
    if (ctx->step == CONNECT_DNS) {
        gboolean got_any_dns = FALSE;
        const gchar *eif_addr = ctx->have_eif_v4 ? ctx->eif_v4.address :
                                (ctx->have_eif_v6 ? ctx->eif_v6.address : NULL);

        if (mm_mtk_ccci_parse_contrdp_cid (response, ctx->apn, eif_addr, &ctx->aid) ||
            mm_mtk_ccci_parse_contrdp_cid (response, NULL, eif_addr, &ctx->aid))
            ctx->have_aid = TRUE;

        if (ctx->ip_config) {
            g_autoptr(GError) v4_err = NULL;
            g_auto(GStrv) dns = mm_mtk_ccci_parse_dns (response, ctx->apn,
                                                       ctx->eif_v4.address, FALSE, &v4_err);
            if (dns) {
                mm_bearer_ip_config_set_dns (ctx->ip_config, (const gchar **) dns);
                got_any_dns = TRUE;
            } else if (!ctx->ipv6_config) {
                connect_fail (task, g_steal_pointer (&v4_err));
                return;
            } else {
                mm_obj_warn (g_task_get_source_object (task),
                             "IPv4 DNS unavailable in +CGCONTRDP: %s", v4_err->message);
            }
        }
        if (ctx->ipv6_config) {
            g_autoptr(GError) v6_err = NULL;
            g_auto(GStrv) dns6 = mm_mtk_ccci_parse_dns (response, ctx->apn,
                                                        ctx->eif_v6.address, TRUE, &v6_err);
            if (dns6) {
                mm_bearer_ip_config_set_dns (ctx->ipv6_config, (const gchar **) dns6);
                got_any_dns = TRUE;
            } else if (!got_any_dns && !ctx->ip_config) {
                mm_obj_warn (g_task_get_source_object (task),
                             "IPv6 DNS unavailable in +CGCONTRDP: %s", v6_err->message);
            }
        }
    }
    ctx->step++;
    connect_step (task);
}

static void
connect_apn_ready (MMBaseModem *modem, GAsyncResult *res, GTask *task)
{
    ConnectContext *ctx = g_task_get_task_data (task);
    GError *error = NULL;

    if (!g_task_propagate_boolean (G_TASK (res), &error)) {
        connect_fail (task, error);
        return;
    }
    ctx->step++;
    connect_step (task);
}

static void
connect_step (GTask *task)
{
    MMBearerMtkCcci *self = g_task_get_source_object (task);
    ConnectContext *ctx = g_task_get_task_data (task);
    g_autofree gchar *command = NULL;
    GCancellable *cancellable = g_task_get_cancellable (task);

    if (cancellable && g_cancellable_is_cancelled (cancellable)) {
        connect_fail (task, g_error_new_literal (G_IO_ERROR, G_IO_ERROR_CANCELLED, "CCCI connect cancelled"));
        return;
    }
    if (ctx->link_lost) {
        connect_fail (task, g_error_new_literal (MM_CORE_ERROR, MM_CORE_ERROR_FAILED,
                                                "PDN disconnected during activation"));
        return;
    }
    switch (ctx->step) {
    case CONNECT_CONFIGURE_APN:
        configure_apn (ctx->modem, ctx->apn, ctx->user, ctx->password,
                       ctx->family, ctx->auth, FALSE,
                       (GAsyncReadyCallback) connect_apn_ready, task);
        return;
    case CONNECT_RELEASE_PEER_ALLOW: {
        MMBroadbandModemMtkCcci *peer;
        MMPortSerialAt *peer_primary;

        peer = mtk_ccci_find_peer_modem (MM_BROADBAND_MODEM_MTK_CCCI (ctx->modem));
        peer_primary = peer ? mm_base_modem_peek_port_primary (MM_BASE_MODEM (peer)) : NULL;
        if (peer && peer_primary) {
            ctx->peer_modem = g_object_ref (peer);
            mm_obj_msg (self, "releasing mobile data slot on peer SIM (+EDALLOW=0) before activation");
            mm_base_modem_at_command_full (MM_BASE_MODEM (peer),
                                           MM_IFACE_PORT_AT (peer_primary),
                                           "+EDALLOW=0", 10, FALSE, FALSE, cancellable,
                                           (GAsyncReadyCallback) connect_release_peer_ready, task);
            return;
        }
        ctx->step++;
        connect_step (task);
        return;
    }
    case CONNECT_ALLOW:
        command = g_strdup ("+EDALLOW=1");
        break;
    case CONNECT_ACTIVATE:
        ctx->activated = TRUE;
        command = g_strdup_printf ("+EAPNACT=1,\"%s\",\"default\",0", ctx->apn);
        break;
    case CONNECT_WAIT_EIF: {
        gboolean want_v4 = (ctx->family == MM_BEARER_IP_FAMILY_NONE ||
                            ctx->family == MM_BEARER_IP_FAMILY_ANY ||
                            !!(ctx->family & (MM_BEARER_IP_FAMILY_IPV4 | MM_BEARER_IP_FAMILY_IPV4V6)));
        gboolean want_v6 = (ctx->family == MM_BEARER_IP_FAMILY_NONE ||
                            ctx->family == MM_BEARER_IP_FAMILY_ANY ||
                            !!(ctx->family & (MM_BEARER_IP_FAMILY_IPV6 | MM_BEARER_IP_FAMILY_IPV4V6)));
        gboolean have_match = (want_v4 && ctx->have_eif_v4) || (want_v6 && ctx->have_eif_v6);

        if (!have_match) {
            if (ctx->wait_count >= 30) {
                connect_fail (task, g_error_new_literal (MM_CORE_ERROR, MM_CORE_ERROR_TIMEOUT,
                                                        "No matching +EIF indication after PDN activation"));
                return;
            }
            ctx->wait_id = g_timeout_add_seconds (1, (GSourceFunc) wait_eif, task);
            return;
        }
        /* For dual-stack, allow a brief window for the peer IP family +EIF line. */
        if (want_v4 && want_v6 && !(ctx->have_eif_v4 && ctx->have_eif_v6) &&
            ctx->dual_wait_count < 2) {
            ctx->dual_wait_count++;
            ctx->wait_id = g_timeout_add_seconds (1, (GSourceFunc) wait_eif, task);
            return;
        }
        {
            guint net_if = ctx->eif_id % 100;
            MMPort *best_net = mm_base_modem_peek_best_data_port (ctx->modem, MM_PORT_TYPE_NET);
            const gchar *ifname = best_net ? mm_port_get_device (best_net) : NULL;

            if (ifname && bind_wwan_net_if_id (ifname, net_if)) {
                mm_obj_msg (self, "bound %s to DPMAIF net_if %u (EIF %u, addr_type=%u)",
                            ifname, net_if, ctx->eif_id, ctx->eif_addr_type);
                ctx->data = g_object_ref (best_net);
            } else {
                command = g_strdup_printf ("wwan%u", net_if);
                ctx->data = mm_base_modem_get_port (ctx->modem, command);
            }
        }
        if (!ctx->data || mm_port_get_port_type (ctx->data) != MM_PORT_TYPE_NET ||
            mm_port_get_connected (ctx->data)) {
            connect_fail (task, g_error_new (MM_CORE_ERROR, MM_CORE_ERROR_NOT_FOUND,
                                            "EIF %u requires available net port %s",
                                            ctx->eif_id, command ? command : "(none)"));
            return;
        }
        if (want_v4 && ctx->have_eif_v4) {
            ctx->ip_config = mm_bearer_ip_config_new ();
            mm_bearer_ip_config_set_method (ctx->ip_config, MM_BEARER_IP_METHOD_STATIC);
            mm_bearer_ip_config_set_address (ctx->ip_config, ctx->eif_v4.address);
            mm_bearer_ip_config_set_prefix (ctx->ip_config, 32);
            mm_bearer_ip_config_set_mtu (ctx->ip_config, 1400);
        }
        if (want_v6 && ctx->have_eif_v6) {
            g_autoptr(GInetAddress) v6 = g_inet_address_new_from_string (ctx->eif_v6.address);
            gboolean is_ll = v6 && g_inet_address_get_is_link_local (v6);

            ctx->ipv6_config = mm_bearer_ip_config_new ();
            mm_bearer_ip_config_set_method (ctx->ipv6_config,
                                            is_ll ? MM_BEARER_IP_METHOD_DHCP : MM_BEARER_IP_METHOD_STATIC);
            mm_bearer_ip_config_set_address (ctx->ipv6_config, ctx->eif_v6.address);
            mm_bearer_ip_config_set_prefix (ctx->ipv6_config, 64);
            mm_bearer_ip_config_set_mtu (ctx->ipv6_config, 1400);
        }
        ctx->step++;
        connect_step (task);
        return;
    }
    case CONNECT_ACK_EIF: {
        MMBaseModem *ack_modem = ctx->eif_rx_modem ? ctx->eif_rx_modem : ctx->modem;
        MMPortSerialAt *ack_port = mm_base_modem_peek_port_primary (ack_modem);

        command = g_strdup_printf ("+EIF=%u,\"ifst\",\"up\",%u",
                                   ctx->eif_id, ctx->eif_addr_type ? ctx->eif_addr_type : 3);
        if (ack_port && ack_modem != ctx->modem) {
            mm_obj_dbg (self, "acknowledging EIF %u on receiving modem AT channel", ctx->eif_id);
            mm_base_modem_at_command_full (ack_modem, MM_IFACE_PORT_AT (ack_port),
                                           command, 10, FALSE, FALSE, NULL,
                                           (GAsyncReadyCallback) connect_command_ready, task);
            return;
        }
        break;
    }
    case CONNECT_DNS:
        command = g_strdup ("+CGCONTRDP");
        break;
    case CONNECT_DONE:
        self->if_id = ctx->eif_id;
        self->have_if_id = TRUE;
        self->aid = ctx->aid;
        self->have_aid = ctx->have_aid;
        if (self->pending == task)
            self->pending = NULL;
        g_task_return_pointer (task,
                               mm_bearer_connect_result_new (ctx->data, ctx->ip_config, ctx->ipv6_config),
                               (GDestroyNotify) mm_bearer_connect_result_unref);
        g_object_unref (task);
        return;
    default:
        g_assert_not_reached ();
    }
    connect_command (task, command, ctx->step == CONNECT_ACTIVATE ? 60 : 10,
                     (GAsyncReadyCallback) connect_command_ready);
}

static void
connect_3gpp (MMBroadbandBearer *bearer, MMBroadbandModem *modem,
              MMPortSerialAt *primary, MMPortSerialAt *secondary,
              GCancellable *cancellable, GAsyncReadyCallback callback, gpointer user_data)
{
    MMBearerMtkCcci *self = MM_BEARER_MTK_CCCI (bearer);
    MMBearerProperties *config = mm_base_bearer_peek_config (MM_BASE_BEARER (self));
    ConnectContext *ctx;
    GTask *task = g_task_new (self, cancellable, callback, user_data);
    const gchar *apn = mm_bearer_properties_get_apn (config);
    const gchar *user = mm_bearer_properties_get_user (config);
    const gchar *password = mm_bearer_properties_get_password (config);
    MMBearerIpFamily family = mm_bearer_properties_get_ip_type (config);
    MMBearerAllowedAuth auth = mm_bearer_properties_get_allowed_auth (config);

    if (self->pending) {
        g_task_return_new_error (task, MM_CORE_ERROR, MM_CORE_ERROR_IN_PROGRESS,
                                 "CCCI bearer connection already in progress");
        g_object_unref (task);
        return;
    }
    if (!mm_mtk_ccci_valid_apn (apn) || !mm_mtk_ccci_valid_cred (user) ||
        !mm_mtk_ccci_valid_cred (password) || !mtk_ip_family_supported (family)) {
        g_task_return_new_error (task, MM_CORE_ERROR, MM_CORE_ERROR_UNSUPPORTED,
                                 "CCCI requires a valid APN and IPv4, IPv6, or IPv4v6");
        g_object_unref (task);
        return;
    }
    ctx = g_new0 (ConnectContext, 1);
    ctx->modem = g_object_ref (MM_BASE_MODEM (modem));
    ctx->primary = g_object_ref (primary);
    ctx->apn = g_strdup (apn);
    ctx->user = g_strdup (user);
    ctx->password = g_strdup (password);
    ctx->family = family;
    ctx->auth = auth;
    g_task_set_task_data (task, ctx, (GDestroyNotify) connect_context_free);
    g_task_set_check_cancellable (task, FALSE);
    self->pending = task;
    connect_step (task);
}

static MMBearerConnectResult *
connect_3gpp_finish (MMBroadbandBearer *self, GAsyncResult *res, GError **error)
{
    return g_task_propagate_pointer (G_TASK (res), error);
}

typedef struct {
    MMBaseModem *modem;
    gchar *apn;
    gboolean tried_contrdp;
    gboolean have_tried_cid;
    guint tried_cid;
} DisconnectContext;

static void
disconnect_context_free (DisconnectContext *ctx)
{
    g_clear_object (&ctx->modem);
    g_free (ctx->apn);
    g_free (ctx);
}

static void disconnect_contrdp_ready (MMBaseModem *modem, GAsyncResult *res, GTask *task);

static void
disconnect_ready (MMBaseModem *modem, GAsyncResult *res, GTask *task)
{
    MMBearerMtkCcci *self = g_task_get_source_object (task);
    DisconnectContext *ctx = g_task_get_task_data (task);
    GError *error = NULL;

    if (!mm_base_modem_at_command_finish (modem, res, &error)) {
        /*
         * If the cached AID was already inactive (CME 54015) or mismatched,
         * fall back once to +CGCONTRDP to locate the real active data CID.
         */
        if (!ctx->tried_contrdp) {
            mm_obj_dbg (self, "PDN deactivate failed (%s); checking +CGCONTRDP for active CID",
                        error->message);
            g_clear_error (&error);
            ctx->tried_contrdp = TRUE;
            mm_base_modem_at_command (modem, "+CGCONTRDP", 10, FALSE,
                                      (GAsyncReadyCallback) disconnect_contrdp_ready, task);
            return;
        }
        if (error->message && strstr (error->message, "54015")) {
            mm_obj_dbg (self, "PDN already inactive (%s); treating as disconnected", error->message);
            g_clear_error (&error);
            self->have_if_id = FALSE;
            self->have_aid = FALSE;
            g_task_return_boolean (task, TRUE);
        } else {
            g_task_return_error (task, error);
        }
    } else {
        self->have_if_id = FALSE;
        self->have_aid = FALSE;
        g_task_return_boolean (task, TRUE);
    }
    g_object_unref (task);
}

static void
disconnect_contrdp_ready (MMBaseModem *modem, GAsyncResult *res, GTask *task)
{
    MMBearerMtkCcci *self = g_task_get_source_object (task);
    DisconnectContext *ctx = g_task_get_task_data (task);
    g_autoptr(GError) error = NULL;
    const gchar *response;
    guint cid = 0;

    response = mm_base_modem_at_command_finish (modem, res, &error);
    if (response && (mm_mtk_ccci_parse_contrdp_cid (response, ctx->apn, NULL, &cid) ||
                     mm_mtk_ccci_parse_contrdp_cid (response, NULL, NULL, &cid))) {
        if (!ctx->have_tried_cid || cid != ctx->tried_cid) {
            g_autofree gchar *cmd = g_strdup_printf ("+EAPNACT=0,%u", cid);

            ctx->have_tried_cid = TRUE;
            ctx->tried_cid = cid;
            mm_obj_msg (self, "deactivating PDN context cid %u", cid);
            mm_base_modem_at_command (modem, cmd, 30, FALSE,
                                      (GAsyncReadyCallback) disconnect_ready, task);
            return;
        }
    }

    /* No matching active PDN context remains in +CGCONTRDP. */
    self->have_if_id = FALSE;
    self->have_aid = FALSE;
    g_task_return_boolean (task, TRUE);
    g_object_unref (task);
}

static void
disconnect_3gpp (MMBroadbandBearer *_self, MMBroadbandModem *modem,
                 MMPortSerialAt *primary, MMPortSerialAt *secondary, MMPort *data,
                 guint cid, GAsyncReadyCallback callback, gpointer user_data)
{
    MMBearerMtkCcci *self = MM_BEARER_MTK_CCCI (_self);
    MMBearerProperties *config = mm_base_bearer_peek_config (MM_BASE_BEARER (self));
    GTask *task = g_task_new (self, NULL, callback, user_data);
    DisconnectContext *ctx = g_new0 (DisconnectContext, 1);

    ctx->modem = g_object_ref (MM_BASE_MODEM (modem));
    ctx->apn = g_strdup (config ? mm_bearer_properties_get_apn (config) : NULL);
    g_task_set_task_data (task, ctx, (GDestroyNotify) disconnect_context_free);

    if (self->have_aid) {
        g_autofree gchar *cmd = g_strdup_printf ("+EAPNACT=0,%u", self->aid);

        ctx->have_tried_cid = TRUE;
        ctx->tried_cid = self->aid;
        mm_base_modem_at_command (MM_BASE_MODEM (modem), cmd, 30, FALSE,
                                  (GAsyncReadyCallback) disconnect_ready, task);
    } else {
        ctx->tried_contrdp = TRUE;
        mm_base_modem_at_command (MM_BASE_MODEM (modem), "+CGCONTRDP", 10, FALSE,
                                  (GAsyncReadyCallback) disconnect_contrdp_ready, task);
    }
}

static gboolean
disconnect_3gpp_finish (MMBroadbandBearer *self, GAsyncResult *res, GError **error)
{
    return g_task_propagate_boolean (G_TASK (res), error);
}

typedef struct {
    MMMtkCcciEif eif;
    MMBaseModem *rx_modem;
} EifDispatch;

static void
bearer_process_eif (MMBaseBearer *bearer, EifDispatch *disp)
{
    MMBearerMtkCcci *self = MM_BEARER_MTK_CCCI (bearer);
    const MMMtkCcciEif *eif = &disp->eif;

    if (self->pending) {
        ConnectContext *ctx = g_task_get_task_data (self->pending);

        if (ctx->error || !ctx->activated)
            return;
        if (eif->up) {
            /*
             * Ignore an ifup belonging to a different EIF ID once we already
             * captured our PDN's EIF ID (e.g. a concurrent IMS PDN activation).
             */
            if ((ctx->have_eif_v4 || ctx->have_eif_v6) && ctx->eif_id != eif->id)
                return;
            ctx->eif_id = eif->id;
            g_set_object (&ctx->eif_rx_modem, disp->rx_modem);
            if (eif->is_ipv6) {
                ctx->eif_v6 = *eif;
                ctx->have_eif_v6 = TRUE;
            } else {
                ctx->eif_v4 = *eif;
                ctx->have_eif_v4 = TRUE;
            }
            if (eif->addr_type == 3 || (ctx->have_eif_v4 && ctx->have_eif_v6))
                ctx->eif_addr_type = 3;
            else if (eif->addr_type == 1 || eif->addr_type == 2)
                ctx->eif_addr_type = eif->addr_type;
        } else if ((ctx->have_eif_v4 || ctx->have_eif_v6) && ctx->eif_id == eif->id) {
            ctx->link_lost = TRUE;
        }
    } else if (!eif->up && self->have_if_id && self->if_id == eif->id &&
               mm_base_bearer_get_status (bearer) == MM_BEARER_STATUS_CONNECTED) {
        self->have_if_id = FALSE;
        self->have_aid = FALSE;
        mm_base_bearer_report_connection_status (bearer, MM_BEARER_CONNECTION_STATUS_DISCONNECTED);
    }
}

static MMBearerConnectionStatus
load_connection_status_finish (MMBaseBearer *self, GAsyncResult *res, GError **error)
{
    gssize ret = g_task_propagate_int (G_TASK (res), error);

    return (ret < 0) ? MM_BEARER_CONNECTION_STATUS_UNKNOWN : (MMBearerConnectionStatus) ret;
}

static void
cgact_query_ready (MMBaseModem *modem, GAsyncResult *res, GTask *task)
{
    MMBearerMtkCcci *self = g_task_get_source_object (task);
    GError *error = NULL;
    const gchar *response;
    guint active = 0;

    response = mm_base_modem_at_command_finish (modem, res, &error);
    if (!response) {
        g_task_return_error (task, error);
    } else if (!mm_mtk_ccci_parse_cgact (response, &active)) {
        g_task_return_int (task, MM_BEARER_CONNECTION_STATUS_UNKNOWN);
    } else if (active > 0) {
        g_task_return_int (task, MM_BEARER_CONNECTION_STATUS_CONNECTED);
    } else {
        self->have_if_id = FALSE;
        self->have_aid = FALSE;
        g_task_return_int (task, MM_BEARER_CONNECTION_STATUS_DISCONNECTED);
    }
    g_object_unref (task);
}

static void
load_connection_status (MMBaseBearer *self, GAsyncReadyCallback callback, gpointer user_data)
{
    g_autoptr(MMBaseModem) modem = NULL;
    GTask *task = g_task_new (self, NULL, callback, user_data);

    g_object_get (self, MM_BASE_BEARER_MODEM, &modem, NULL);
    if (!modem) {
        g_task_return_int (task, MM_BEARER_CONNECTION_STATUS_UNKNOWN);
        g_object_unref (task);
        return;
    }
    mm_base_modem_at_command (modem, "+CGACT?", 5, FALSE,
                              (GAsyncReadyCallback) cgact_query_ready, task);
}

static void mm_bearer_mtk_ccci_init (MMBearerMtkCcci *self) {}

static void
mm_bearer_mtk_ccci_class_init (MMBearerMtkCcciClass *klass)
{
    MMBroadbandBearerClass *bearer_class = MM_BROADBAND_BEARER_CLASS (klass);
    MMBaseBearerClass *base_class = MM_BASE_BEARER_CLASS (klass);

    bearer_class->connect_3gpp = connect_3gpp;
    bearer_class->connect_3gpp_finish = connect_3gpp_finish;
    bearer_class->disconnect_3gpp = disconnect_3gpp;
    bearer_class->disconnect_3gpp_finish = disconnect_3gpp_finish;
    base_class->load_connection_status = load_connection_status;
    base_class->load_connection_status_finish = load_connection_status_finish;
#if defined WITH_SUSPEND_RESUME
    base_class->reload_connection_status = load_connection_status;
    base_class->reload_connection_status_finish = load_connection_status_finish;
#endif
}

/* ================================================ SIM object with eUICC EID */
#define MM_TYPE_SIM_MTK_CCCI (mm_sim_mtk_ccci_get_type ())
G_DECLARE_FINAL_TYPE (MMSimMtkCcci, mm_sim_mtk_ccci, MM, SIM_MTK_CCCI, MMBaseSim)

struct _MMSimMtkCcci {
    MMBaseSim parent;
};

G_DEFINE_TYPE (MMSimMtkCcci, mm_sim_mtk_ccci, MM_TYPE_BASE_SIM)

/* GSMA SGP.22 ISD-R Application Identifier */
#define MTK_ISDR_AID "A0000005591010FFFFFFFF8900000100"

typedef struct {
    MMBaseModem *modem;
    guint        channel;
    gboolean     did_get_response;
    gchar       *eid;
    GError      *error;
} EidLoadCtx;

static void
eid_load_ctx_free (EidLoadCtx *ctx)
{
    g_clear_object (&ctx->modem);
    g_free (ctx->eid);
    g_clear_error (&ctx->error);
    g_free (ctx);
}

static guint8
iso7816_cla_for_channel (guint ch)
{
    if (ch <= 3)
        return (guint8) (0x80U | ch);
    return (guint8) (0xC0U | ((ch - 4U) & 0x0FU));
}

static gboolean
parse_ccho_channel (const gchar *response, guint *out_ch)
{
    const gchar *p = response;
    gchar *end = NULL;
    guint64 val;

    if (!p)
        return FALSE;
    while (*p && (g_ascii_isspace (*p) || *p == '\r' || *p == '\n'))
        p++;
    if (g_str_has_prefix (p, "+CCHO:")) {
        p += 6;
        while (*p && g_ascii_isspace (*p))
            p++;
    }
    val = g_ascii_strtoull (p, &end, 10);
    if (end == p || val < 1 || val > 19)
        return FALSE;
    *out_ch = (guint) val;
    return TRUE;
}

static gchar *
extract_cgla_hex (const gchar *response)
{
    const gchar *q1, *q2;

    if (!response)
        return NULL;
    q1 = strchr (response, '"');
    if (!q1)
        return NULL;
    q2 = strchr (q1 + 1, '"');
    if (!q2 || q2 <= q1 + 1)
        return NULL;
    return g_ascii_strup (q1 + 1, (gssize) (q2 - q1 - 1));
}

static gchar *
parse_eid_from_apdu_hex (const gchar *hex)
{
    gsize len, i;

    if (!hex)
        return NULL;
    len = strlen (hex);
    if (len < 4 + 36)
        return NULL;
    /* Strip trailing SW1SW2 (9000) */
    len -= 4;
    for (i = 0; i + 36 <= len; i += 2) {
        if (hex[i] == '5' && hex[i + 1] == 'A' &&
            hex[i + 2] == '1' && hex[i + 3] == '0') {
            gsize j;
            gboolean ok = TRUE;

            for (j = 0; j < 32; j++) {
                if (!g_ascii_isxdigit (hex[i + 4 + j])) {
                    ok = FALSE;
                    break;
                }
            }
            if (ok)
                return g_strndup (hex + i + 4, 32);
        }
    }
    return NULL;
}

static void
eid_cchc_ready (MMBaseModem *modem, GAsyncResult *res, GTask *task)
{
    MMBaseSim *self = g_task_get_source_object (task);
    EidLoadCtx *ctx = g_task_get_task_data (task);
    g_autoptr(GError) close_err = NULL;

    if (!mm_base_modem_at_command_finish (modem, res, &close_err))
        mm_obj_dbg (self, "ISD-R channel %u close warning: %s",
                    ctx->channel, close_err->message);

    if (ctx->eid) {
        const gchar *iccid = mm_gdbus_sim_get_sim_identifier (MM_GDBUS_SIM (self));

        mm_gdbus_sim_set_sim_type (MM_GDBUS_SIM (self), MM_SIM_TYPE_ESIM);
        mm_gdbus_sim_set_removability (MM_GDBUS_SIM (self), MM_SIM_REMOVABILITY_REMOVABLE);
        mm_gdbus_sim_set_esim_status (MM_GDBUS_SIM (self),
                                      (iccid && *iccid) ? MM_SIM_ESIM_STATUS_WITH_PROFILES :
                                                          MM_SIM_ESIM_STATUS_NO_PROFILES);
        g_task_return_pointer (task, g_steal_pointer (&ctx->eid), g_free);
    } else if (ctx->error) {
        g_task_return_error (task, g_steal_pointer (&ctx->error));
    } else {
        g_task_return_new_error (task, MM_CORE_ERROR, MM_CORE_ERROR_UNSUPPORTED,
                                 "eUICC EID not found in ISD-R response");
    }
    g_object_unref (task);
}

static void
eid_close_channel (GTask *task)
{
    EidLoadCtx *ctx = g_task_get_task_data (task);
    g_autofree gchar *cmd = g_strdup_printf ("+CCHC=%u", ctx->channel);

    mm_base_modem_at_command (ctx->modem, cmd, 5, FALSE,
                              (GAsyncReadyCallback) eid_cchc_ready, task);
}

static void
eid_cgla_ready (MMBaseModem *modem, GAsyncResult *res, GTask *task)
{
    EidLoadCtx *ctx = g_task_get_task_data (task);
    const gchar *response;
    g_autofree gchar *hex = NULL;
    gsize hex_len;

    response = mm_base_modem_at_command_finish (modem, res, &ctx->error);
    if (!response) {
        eid_close_channel (task);
        return;
    }

    hex = extract_cgla_hex (response);
    hex_len = hex ? strlen (hex) : 0;
    if (hex && hex_len >= 4) {
        const gchar *sw = hex + hex_len - 4;

        if (!ctx->did_get_response && sw[0] == '6' && sw[1] == '1') {
            g_autofree gchar *cmd = g_strdup_printf ("+CGLA=%u,10,\"%02XC00000%.2s\"",
                                                     ctx->channel,
                                                     iso7816_cla_for_channel (ctx->channel),
                                                     sw + 2);

            ctx->did_get_response = TRUE;
            mm_base_modem_at_command (modem, cmd, 10, FALSE,
                                      (GAsyncReadyCallback) eid_cgla_ready, task);
            return;
        }
        if (g_str_equal (sw, "9000"))
            ctx->eid = parse_eid_from_apdu_hex (hex);
    }

    eid_close_channel (task);
}

static void
eid_ccho_ready (MMBaseModem *modem, GAsyncResult *res, GTask *task)
{
    MMBaseSim *self = g_task_get_source_object (task);
    EidLoadCtx *ctx = g_task_get_task_data (task);
    g_autoptr(GError) error = NULL;
    const gchar *response;
    guint ch = 0;

    response = mm_base_modem_at_command_finish (modem, res, &error);
    if (!response || !parse_ccho_channel (response, &ch)) {
        /* Standard physical UICC does not expose SGP.22 ISD-R */
        mm_gdbus_sim_set_sim_type (MM_GDBUS_SIM (self), MM_SIM_TYPE_PHYSICAL);
        mm_gdbus_sim_set_removability (MM_GDBUS_SIM (self), MM_SIM_REMOVABILITY_REMOVABLE);
        g_task_return_new_error (task, MM_CORE_ERROR, MM_CORE_ERROR_UNSUPPORTED,
                                 "SIM does not expose SGP.22 ISD-R (%s)",
                                 error ? error->message : "invalid +CCHO reply");
        g_object_unref (task);
        return;
    }

    ctx->channel = ch;
    {
        /* SGP.22 GetEuiccData(tag=0x5A EID): BF3E 03 5C 01 5A */
        g_autofree gchar *cmd = g_strdup_printf ("+CGLA=%u,24,\"%02XE2910006BF3E035C015A00\"",
                                                 ch, iso7816_cla_for_channel (ch));

        mm_base_modem_at_command (modem, cmd, 10, FALSE,
                                  (GAsyncReadyCallback) eid_cgla_ready, task);
    }
}

static void
sim_load_eid (MMBaseSim *self, GAsyncReadyCallback callback, gpointer user_data)
{
    GTask *task = g_task_new (self, NULL, callback, user_data);
    EidLoadCtx *ctx = g_new0 (EidLoadCtx, 1);

    g_object_get (self, MM_BASE_SIM_MODEM, &ctx->modem, NULL);
    g_task_set_task_data (task, ctx, (GDestroyNotify) eid_load_ctx_free);

    if (!ctx->modem) {
        g_task_return_new_error (task, MM_CORE_ERROR, MM_CORE_ERROR_FAILED,
                                 "SIM has no associated modem");
        g_object_unref (task);
        return;
    }

    mm_base_modem_at_command (ctx->modem, "+CCHO=\"" MTK_ISDR_AID "\"", 10, FALSE,
                              (GAsyncReadyCallback) eid_ccho_ready, task);
}

static gchar *
sim_load_eid_finish (MMBaseSim *self, GAsyncResult *res, GError **error)
{
    return g_task_propagate_pointer (G_TASK (res), error);
}

static void
mm_sim_mtk_ccci_init (MMSimMtkCcci *self)
{
}

static void
mm_sim_mtk_ccci_class_init (MMSimMtkCcciClass *klass)
{
    MMBaseSimClass *base_sim_class = MM_BASE_SIM_CLASS (klass);

    base_sim_class->load_eid = sim_load_eid;
    base_sim_class->load_eid_finish = sim_load_eid_finish;
}

struct _MMBroadbandModemMtkCcci {
    MMBroadbandModem parent;
    MMBearerProperties *initial_eps_settings;
    MMMtkCcciImsBridge *ims_bridge;
    guint sim_slot;
    gboolean radio_wanted;
    gboolean data_allowed;
    gboolean powering_down;
    gboolean was_registered;
    gboolean bridge_reg_notified;
    gboolean rf_recovery_in_progress;
    guint rf_recovery_attempts;
    guint rf_recovery_timer_id;
    guint rf_recovery_delay_id;
    gint64 last_rf_recovery_us;
    guint reg_poll_timer_id;
    gboolean reg_poll_in_progress;
};

static gboolean
mtk_ccci_modem_is_radio_active (MMBroadbandModemMtkCcci *m)
{
    MMModemState st = MM_MODEM_STATE_UNKNOWN;

    if (m->powering_down)
        return FALSE;
    if (m->radio_wanted)
        return TRUE;
    g_object_get (m, MM_IFACE_MODEM_STATE, &st, NULL);
    return st >= MM_MODEM_STATE_ENABLED;
}

static guint
mtk_ccci_compute_efun_mask (void)
{
    guint mask = 0;
    GList *l;

    for (l = mtk_ccci_modems; l; l = g_list_next (l)) {
        MMBroadbandModemMtkCcci *m = MM_BROADBAND_MODEM_MTK_CCCI (l->data);

        if (mtk_ccci_modem_is_radio_active (m) && m->sim_slot >= 1 && m->sim_slot <= 2)
            mask |= (1U << (m->sim_slot - 1U));
    }
    return mask;
}

static gboolean
mtk_ccci_any_peer_radio_wanted (MMBroadbandModemMtkCcci *self)
{
    GList *l;

    for (l = mtk_ccci_modems; l; l = g_list_next (l)) {
        MMBroadbandModemMtkCcci *m = MM_BROADBAND_MODEM_MTK_CCCI (l->data);

        if (m != self && mtk_ccci_modem_is_radio_active (m))
            return TRUE;
    }
    return FALSE;
}

static gboolean
mtk_ccci_any_peer_data_allowed (MMBroadbandModemMtkCcci *self)
{
    GList *l;

    for (l = mtk_ccci_modems; l; l = g_list_next (l)) {
        MMBroadbandModemMtkCcci *m = MM_BROADBAND_MODEM_MTK_CCCI (l->data);

        if (m != self && m->data_allowed)
            return TRUE;
    }
    return FALSE;
}

static MMBroadbandModemMtkCcci *
mtk_ccci_find_peer_modem (MMBroadbandModemMtkCcci *self)
{
    GList *l;

    for (l = mtk_ccci_modems; l; l = g_list_next (l)) {
        MMBroadbandModemMtkCcci *m = MM_BROADBAND_MODEM_MTK_CCCI (l->data);

        if (m != self && mm_base_modem_peek_port_primary (MM_BASE_MODEM (m)))
            return m;
    }
    return NULL;
}

static void
mtk_ccci_set_data_allowed (MMBroadbandModemMtkCcci *self, gboolean allowed)
{
    if (self)
        self->data_allowed = allowed;
}

static void schedule_rf_recovery_check (MMBroadbandModemMtkCcci *self);

static void iface_modem_init (MMIfaceModemInterface *iface);
static void iface_modem_3gpp_init (MMIfaceModem3gppInterface *iface);
static void iface_modem_messaging_init (MMIfaceModemMessagingInterface *iface);
static void iface_modem_voice_init (MMIfaceModemVoiceInterface *iface);

static MMIfaceModem3gppInterface *iface_modem_3gpp_parent;
static MMIfaceModemVoiceInterface *iface_modem_voice_parent;

G_DEFINE_TYPE_EXTENDED (MMBroadbandModemMtkCcci, mm_broadband_modem_mtk_ccci,
                        MM_TYPE_BROADBAND_MODEM, 0,
                        G_IMPLEMENT_INTERFACE (MM_TYPE_IFACE_MODEM, iface_modem_init)
                        G_IMPLEMENT_INTERFACE (MM_TYPE_IFACE_MODEM_3GPP, iface_modem_3gpp_init)
                        G_IMPLEMENT_INTERFACE (MM_TYPE_IFACE_MODEM_MESSAGING, iface_modem_messaging_init)
                        G_IMPLEMENT_INTERFACE (MM_TYPE_IFACE_MODEM_VOICE, iface_modem_voice_init))

static void
initialization_complete (GTask *task, GError *error)
{
    MMBroadbandModem *self = g_task_get_source_object (task);
    gpointer parent_context = g_task_get_task_data (task);

    if (error) {
        MM_BROADBAND_MODEM_CLASS (mm_broadband_modem_mtk_ccci_parent_class)->initialization_stopped (
            self, parent_context, NULL);
        g_task_return_error (task, error);
    } else
        g_task_return_pointer (task, parent_context, NULL);
    g_object_unref (task);
}

static void
initialize_sim_ready (MMBaseModem *modem, GAsyncResult *res, GTask *task)
{
    GError *error = NULL;
    GList *waiters;
    GList *l;

    mm_base_modem_at_command_finish (modem, res, &error);
    if (error && mtk_ccci_any_peer_radio_wanted (MM_BROADBAND_MODEM_MTK_CCCI (modem))) {
        mm_obj_warn (modem, "ignoring +CFUN=4 failure while peer SIM radio is active: %s",
                     error->message);
        g_clear_error (&error);
    }

    mtk_ccci_cfun4_in_progress = FALSE;
    waiters = g_steal_pointer (&mtk_ccci_cfun4_waiters);
    initialization_complete (task, error);

    for (l = waiters; l; l = g_list_next (l))
        initialization_complete (G_TASK (l->data), NULL);
    g_list_free (waiters);
}

static void
initial_power_state_ready (MMBaseModem *modem, GAsyncResult *res, GTask *task)
{
    MMBroadbandModemMtkCcci *self = MM_BROADBAND_MODEM_MTK_CCCI (modem);
    GError *error = NULL;
    const gchar *response;
    guint state;

    response = mm_base_modem_at_command_finish (modem, res, &error);
    if (!response || !mm_3gpp_parse_cfun_query_response (response, &state, &error)) {
        initialization_complete (task, error);
        return;
    }
    if (state == 1) {
        self->radio_wanted = TRUE;
        initialization_complete (task, NULL);
        return;
    }
    if (state == 0 && !mtk_ccci_any_peer_radio_wanted (self)) {
        if (mtk_ccci_cfun4_in_progress) {
            mm_obj_dbg (modem, "waiting for peer SIM +CFUN=4 initialization to complete");
            mtk_ccci_cfun4_waiters = g_list_append (mtk_ccci_cfun4_waiters, task);
            return;
        }
        /* Cold MOLY boots with SIM powered down; CFUN=4 powers SIM without RF TX. */
        mtk_ccci_cfun4_in_progress = TRUE;
        mm_base_modem_at_command (modem, "+CFUN=4", 30, FALSE,
                                  (GAsyncReadyCallback) initialize_sim_ready, task);
        return;
    }
    initialization_complete (task, NULL);
}

static void
parent_initialization_ready (MMBroadbandModem *self, GAsyncResult *res, GTask *task)
{
    GError *error = NULL;
    gpointer parent_context;

    parent_context = MM_BROADBAND_MODEM_CLASS (mm_broadband_modem_mtk_ccci_parent_class)->initialization_started_finish (
        self, res, &error);
    if (error) {
        g_task_return_error (task, error);
        g_object_unref (task);
        return;
    }
    g_task_set_task_data (task, parent_context, NULL);
    mm_base_modem_at_command (MM_BASE_MODEM (self), "+CFUN?", 5, FALSE,
                              (GAsyncReadyCallback) initial_power_state_ready, task);
}

static void
initialization_started (MMBroadbandModem *self, GAsyncReadyCallback callback, gpointer user_data)
{
    GTask *task = g_task_new (self, NULL, callback, user_data);

    MM_BROADBAND_MODEM_CLASS (mm_broadband_modem_mtk_ccci_parent_class)->initialization_started (
        self, (GAsyncReadyCallback) parent_initialization_ready, task);
}

static gpointer
initialization_started_finish (MMBroadbandModem *self, GAsyncResult *res, GError **error)
{
    return g_task_propagate_pointer (G_TASK (res), error);
}

static MMBearerProperties *
load_initial_eps_bearer_finish (MMIfaceModem3gpp *self, GAsyncResult *res, GError **error)
{
    return g_task_propagate_pointer (G_TASK (res), error);
}

static void
load_initial_eps_bearer_ready (MMBaseModem *modem, GAsyncResult *res, GTask *task)
{
    GError *error = NULL;
    const gchar *response;
    g_autofree gchar *apn = NULL;

    response = mm_base_modem_at_command_finish (modem, res, &error);
    if (!response) {
        g_task_return_error (task, error);
        g_object_unref (task);
        return;
    }

    apn = mm_mtk_ccci_parse_initial_eps_apn (response);
    if (apn && *apn) {
        MMBearerProperties *props = mm_bearer_properties_new ();

        mm_bearer_properties_set_apn (props, apn);
        g_task_return_pointer (task, props, g_object_unref);
    } else {
        g_task_return_new_error (task, MM_CORE_ERROR, MM_CORE_ERROR_NOT_FOUND,
                                 "Initial EPS bearer APN is empty");
    }
    g_object_unref (task);
}

static void
load_initial_eps_bearer (MMIfaceModem3gpp *iface, GAsyncReadyCallback callback, gpointer user_data)
{
    GTask *task = g_task_new (iface, NULL, callback, user_data);

    mm_base_modem_at_command (MM_BASE_MODEM (iface), "+CGCONTRDP", 5, FALSE,
                              (GAsyncReadyCallback) load_initial_eps_bearer_ready, task);
}

static MMBearerProperties *
load_initial_eps_settings_finish (MMIfaceModem3gpp *self, GAsyncResult *res, GError **error)
{
    return g_task_propagate_pointer (G_TASK (res), error);
}

static void
load_initial_eps_settings (MMIfaceModem3gpp *iface, GAsyncReadyCallback callback, gpointer user_data)
{
    MMBroadbandModemMtkCcci *self = MM_BROADBAND_MODEM_MTK_CCCI (iface);
    GTask *task = g_task_new (self, NULL, callback, user_data);

    if (self->initial_eps_settings)
        g_task_return_pointer (task, g_object_ref (self->initial_eps_settings), g_object_unref);
    else
        g_task_return_new_error (task, MM_CORE_ERROR, MM_CORE_ERROR_NOT_FOUND,
                                 "Initial attach APN has not been configured this session");
    g_object_unref (task);
}

static void
initial_eps_apn_ready (MMBaseModem *modem, GAsyncResult *res, GTask *task)
{
    MMBroadbandModemMtkCcci *self = g_task_get_source_object (task);
    GError *error = NULL;

    if (!g_task_propagate_boolean (G_TASK (res), &error))
        g_task_return_error (task, error);
    else {
        g_set_object (&self->initial_eps_settings, g_task_get_task_data (task));
        g_task_return_boolean (task, TRUE);
    }
    g_object_unref (task);
}

static gboolean
set_initial_eps_settings_finish (MMIfaceModem3gpp *self, GAsyncResult *res, GError **error)
{
    return g_task_propagate_boolean (G_TASK (res), error);
}

static void
set_initial_eps_settings (MMIfaceModem3gpp *self, MMBearerProperties *config,
                          GAsyncReadyCallback callback, gpointer user_data)
{
    GTask *task = g_task_new (self, NULL, callback, user_data);
    const gchar *apn = mm_bearer_properties_get_apn (config);
    const gchar *user = mm_bearer_properties_get_user (config);
    const gchar *password = mm_bearer_properties_get_password (config);
    MMBearerIpFamily family = mm_bearer_properties_get_ip_type (config);
    MMBearerAllowedAuth auth = mm_bearer_properties_get_allowed_auth (config);

    if (!mm_mtk_ccci_valid_apn (apn) || !mm_mtk_ccci_valid_cred (user) ||
        !mm_mtk_ccci_valid_cred (password) || !mtk_ip_family_supported (family)) {
        g_task_return_new_error (task, MM_CORE_ERROR, MM_CORE_ERROR_UNSUPPORTED,
                                 "CCCI initial attach requires a valid APN and IPv4, IPv6, or IPv4v6");
        g_object_unref (task);
        return;
    }
    g_task_set_task_data (task, g_object_ref (config), g_object_unref);
    configure_apn (MM_BASE_MODEM (self), apn, user, password, family, auth, TRUE,
                   (GAsyncReadyCallback) initial_eps_apn_ready, task);
}

static gboolean
register_in_network_finish (MMIfaceModem3gpp  *self,
                            GAsyncResult      *res,
                            GError           **error)
{
    return g_task_propagate_boolean (G_TASK (res), error);
}

static void
parent_register_in_network_ready (MMIfaceModem3gpp *self,
                                  GAsyncResult     *res,
                                  GTask            *task)
{
    GError *error = NULL;

    if (!iface_modem_3gpp_parent->register_in_network_finish (self, res, &error))
        g_task_return_error (task, error);
    else
        g_task_return_boolean (task, TRUE);
    g_object_unref (task);
}

static gboolean
parse_cops_mode (const gchar *response,
                 guint       *out_mode)
{
    g_autoptr(GRegex) r = NULL;
    g_autoptr(GMatchInfo) match_info = NULL;

    if (!response)
        return FALSE;

    r = g_regex_new ("\\+COPS:\\s*(\\d+)", 0, 0, NULL);
    if (!r || !g_regex_match (r, response, 0, &match_info))
        return FALSE;

    return mm_get_uint_from_match_info (match_info, 1, out_mode);
}

static void
cops_mode_query_ready (MMBaseModem  *modem,
                       GAsyncResult *res,
                       GTask        *task)
{
    MMIfaceModem3gpp *self = g_task_get_source_object (task);
    GCancellable *cancellable = g_task_get_cancellable (task);
    g_autoptr(GError) error = NULL;
    const gchar *response;
    guint mode = G_MAXUINT;

    response = mm_base_modem_at_command_full_finish (modem, res, &error);
    if (cancellable && g_cancellable_is_cancelled (cancellable)) {
        g_task_return_new_error (task, G_IO_ERROR, G_IO_ERROR_CANCELLED,
                                 "3GPP registration cancelled");
        g_object_unref (task);
        return;
    }
    if (response && parse_cops_mode (response, &mode) && mode == 0) {
        mm_obj_msg (self,
                    "modem already in automatic selection mode (+COPS: 0); skipping redundant +COPS=0");
        schedule_rf_recovery_check (MM_BROADBAND_MODEM_MTK_CCCI (self));
        g_task_return_boolean (task, TRUE);
        g_object_unref (task);
        return;
    }

    iface_modem_3gpp_parent->register_in_network (
        self,
        NULL,
        cancellable,
        (GAsyncReadyCallback) parent_register_in_network_ready,
        task);
}

static void
register_in_network (MMIfaceModem3gpp    *self,
                     const gchar         *operator_id,
                     GCancellable        *cancellable,
                     GAsyncReadyCallback  callback,
                     gpointer             user_data)
{
    GTask *task;

    task = g_task_new (self, cancellable, callback, user_data);

    /*
     * On MT6789 MOLY Gen95, sending AT+COPS=0 while the modem is already in
     * automatic selection mode (+COPS: 0) — regardless of whether 3GPP state is
     * SEARCHING, IDLE, or DENIED — restarts a 90-120s blocking full-band PLMN
     * scan on the single primary AT channel; if ModemManager times out and sends
     * another command while +COPS=0 is still pending, MOLY ATCI locks up with
     * permanent +CME ERROR: 57 until modem reboot. Always check +COPS? first and
     * skip redundant +COPS=0 whenever already in automatic mode 0.
     */
    if (!operator_id) {
        MMIfacePortAt *port;
        GError *error = NULL;

        port = mm_base_modem_peek_best_at_port (MM_BASE_MODEM (self), &error);
        if (port) {
            mm_base_modem_at_command_full (MM_BASE_MODEM (self),
                                           port,
                                           "+COPS?",
                                           5,
                                           FALSE,
                                           FALSE,
                                           cancellable,
                                           (GAsyncReadyCallback) cops_mode_query_ready,
                                           task);
            return;
        }
        g_clear_error (&error);
    }

    iface_modem_3gpp_parent->register_in_network (
        self,
        operator_id,
        cancellable,
        (GAsyncReadyCallback) parent_register_in_network_ready,
        task);
}

static void
iface_modem_3gpp_init (MMIfaceModem3gppInterface *iface)
{
    iface_modem_3gpp_parent = g_type_interface_peek_parent (iface);

    iface->load_initial_eps_bearer = load_initial_eps_bearer;
    iface->load_initial_eps_bearer_finish = load_initial_eps_bearer_finish;
    iface->load_initial_eps_bearer_settings = load_initial_eps_settings;
    iface->load_initial_eps_bearer_settings_finish = load_initial_eps_settings_finish;
    iface->set_initial_eps_bearer_settings = set_initial_eps_settings;
    iface->set_initial_eps_bearer_settings_finish = set_initial_eps_settings_finish;
    iface->register_in_network = register_in_network;
    iface->register_in_network_finish = register_in_network_finish;
}

static void
messaging_load_supported_storages (MMIfaceModemMessaging *self,
                                   GAsyncReadyCallback callback,
                                   gpointer user_data)
{
    GTask *task = g_task_new (self, NULL, callback, user_data);

    g_task_return_boolean (task, TRUE);
    g_object_unref (task);
}

static gboolean
messaging_load_supported_storages_finish (MMIfaceModemMessaging *self,
                                          GAsyncResult *res,
                                          GArray **mem1,
                                          GArray **mem2,
                                          GArray **mem3,
                                          GError **error)
{
    /*
     * Stock libmtk-ril.so uses SIM SMS storage (+CPMS="SM","SM","SM").
     * During early modem initialization (before +CFUN=1), MOLY can reject
     * +CPMS=? with SIM-not-ready, leaving ModemManager with an empty storage
     * list and triggering "cannot set default storage". Advertise SM directly
     * so MMIfaceModemMessaging selects SM cleanly once powered up.
     */
    static const MMSmsStorage storages[] = { MM_SMS_STORAGE_SM };

    if (!g_task_propagate_boolean (G_TASK (res), error))
        return FALSE;

    *mem1 = g_array_sized_new (FALSE, FALSE, sizeof (MMSmsStorage), G_N_ELEMENTS (storages));
    g_array_append_vals (*mem1, storages, G_N_ELEMENTS (storages));
    *mem2 = g_array_sized_new (FALSE, FALSE, sizeof (MMSmsStorage), G_N_ELEMENTS (storages));
    g_array_append_vals (*mem2, storages, G_N_ELEMENTS (storages));
    *mem3 = g_array_sized_new (FALSE, FALSE, sizeof (MMSmsStorage), G_N_ELEMENTS (storages));
    g_array_append_vals (*mem3, storages, G_N_ELEMENTS (storages));
    return TRUE;
}

static MMBaseSms *
messaging_create_sms (MMBroadbandModem *self)
{
    return mm_sms_mtk_ims_new (MM_BASE_MODEM (self));
}

static void
iface_modem_messaging_init (MMIfaceModemMessagingInterface *iface)
{
    iface->load_supported_storages = messaging_load_supported_storages;
    iface->load_supported_storages_finish = messaging_load_supported_storages_finish;
}

static MMBaseCall *
voice_create_call (MMIfaceModemVoice *self,
                   MMCallDirection    direction,
                   const gchar       *number,
                   const guint        dtmf_tone_duration)
{
    return mm_call_mtk_ims_new (MM_BASE_MODEM (self), direction, number, dtmf_tone_duration);
}

static void
voice_parent_load_call_list_ready (MMIfaceModemVoice *self,
                                   GAsyncResult      *res,
                                   GTask             *task)
{
    GList *list = NULL;
    GError *error = NULL;

    if (!iface_modem_voice_parent->load_call_list_finish (self, res, &list, &error))
        g_task_return_error (task, error);
    else
        g_task_return_pointer (task, list, (GDestroyNotify) mm_3gpp_call_info_list_free);
    g_object_unref (task);
}

static void
voice_load_call_list (MMIfaceModemVoice   *_self,
                      GAsyncReadyCallback  callback,
                      gpointer             user_data)
{
    MMBroadbandModemMtkCcci *self = MM_BROADBAND_MODEM_MTK_CCCI (_self);
    GTask *task = g_task_new (self, NULL, callback, user_data);

    if (mm_mtk_ccci_ims_bridge_has_call (self->ims_bridge)) {
        g_task_return_pointer (task,
                               mm_mtk_ccci_ims_bridge_dup_call_list (self->ims_bridge),
                               (GDestroyNotify) mm_3gpp_call_info_list_free);
        g_object_unref (task);
        return;
    }
    iface_modem_voice_parent->load_call_list (
        _self, (GAsyncReadyCallback) voice_parent_load_call_list_ready, task);
}

static gboolean
voice_load_call_list_finish (MMIfaceModemVoice  *self,
                             GAsyncResult       *res,
                             GList             **call_info_list,
                             GError            **error)
{
    GError *inner_error = NULL;
    GList *list = g_task_propagate_pointer (G_TASK (res), &inner_error);

    if (inner_error) {
        g_propagate_error (error, inner_error);
        return FALSE;
    }
    *call_info_list = list;
    return TRUE;
}

static void
voice_hangup_all_ready (GObject *source, GAsyncResult *res, GTask *task)
{
    GError *error = NULL;

    if (!mm_mtk_ccci_ims_bridge_hangup_all_finish (res, &error))
        g_task_return_error (task, error);
    else
        g_task_return_boolean (task, TRUE);
    g_object_unref (task);
}

static void
voice_parent_hangup_all_ready (MMIfaceModemVoice *self, GAsyncResult *res, GTask *task)
{
    GError *error = NULL;

    if (!iface_modem_voice_parent->hangup_all_finish (self, res, &error))
        g_task_return_error (task, error);
    else
        g_task_return_boolean (task, TRUE);
    g_object_unref (task);
}

static void
voice_hangup_all (MMIfaceModemVoice   *_self,
                  GAsyncReadyCallback  callback,
                  gpointer             user_data)
{
    MMBroadbandModemMtkCcci *self = MM_BROADBAND_MODEM_MTK_CCCI (_self);
    GTask *task = g_task_new (self, NULL, callback, user_data);

    if (mm_mtk_ccci_ims_bridge_has_call (self->ims_bridge)) {
        mm_mtk_ccci_ims_bridge_hangup_all (self->ims_bridge,
                                           (GAsyncReadyCallback) voice_hangup_all_ready,
                                           task);
        return;
    }
    iface_modem_voice_parent->hangup_all (
        _self, (GAsyncReadyCallback) voice_parent_hangup_all_ready, task);
}

static gboolean
voice_hangup_all_finish (MMIfaceModemVoice *self, GAsyncResult *res, GError **error)
{
    return g_task_propagate_boolean (G_TASK (res), error);
}

static void
iface_modem_voice_init (MMIfaceModemVoiceInterface *iface)
{
    iface_modem_voice_parent = g_type_interface_peek_parent (iface);

    iface->create_call = voice_create_call;
    iface->load_call_list = voice_load_call_list;
    iface->load_call_list_finish = voice_load_call_list_finish;
    iface->hangup_all = voice_hangup_all;
    iface->hangup_all_finish = voice_hangup_all_finish;
}

static void
bearer_new_ready (GObject *source, GAsyncResult *res, GTask *task)
{
    GError *error = NULL;
    GObject *bearer = g_async_initable_new_finish (G_ASYNC_INITABLE (source), res, &error);

    if (!bearer)
        g_task_return_error (task, error);
    else {
        mm_base_bearer_export (MM_BASE_BEARER (bearer));
        g_task_return_pointer (task, bearer, g_object_unref);
    }
    g_object_unref (task);
}

static void
create_bearer (MMIfaceModem *self, MMBearerProperties *properties,
               GAsyncReadyCallback callback, gpointer user_data)
{
    GTask *task = g_task_new (self, NULL, callback, user_data);

    g_async_initable_new_async (MM_TYPE_BEARER_MTK_CCCI, G_PRIORITY_DEFAULT, NULL,
                                (GAsyncReadyCallback) bearer_new_ready, task,
                                MM_BASE_BEARER_MODEM, self, MM_BIND_TO, G_OBJECT (self),
                                MM_BASE_BEARER_CONFIG, properties, NULL);
}

static MMBaseBearer *
create_bearer_finish (MMIfaceModem *self, GAsyncResult *res, GError **error)
{
    return g_task_propagate_pointer (G_TASK (res), error);
}

static MMBearerList *
create_bearer_list (MMIfaceModem *self)
{
    return mm_bearer_list_new (1, 0);
}

static MMBaseModemAtResponseProcessorResult
optional_at_continue (MMBaseModem *self, gpointer none, const gchar *command,
                      const gchar *response, gboolean last_command,
                      const GError *error, GVariant **result,
                      GError **result_error)
{
    if (error)
        mm_obj_dbg (self, "optional voice/SMS AT '%s' skipped: %s",
                    command, error->message);
    *result = NULL;
    return MM_BASE_MODEM_AT_RESPONSE_PROCESSOR_RESULT_CONTINUE;
}

static void
power_up_secondary_urc_ready (MMBaseModem *modem, GAsyncResult *res, GTask *task)
{
    g_autoptr(GError) error = NULL;

    mm_base_modem_at_sequence_full_finish (modem, res, NULL, &error);
    if (error)
        mm_obj_dbg (modem, "optional secondary-port URC init incomplete: %s", error->message);
    g_task_return_boolean (task, TRUE);
    g_object_unref (task);
}

static void
power_up_voice_sms_ready (MMBaseModem *modem, GAsyncResult *res, GTask *task)
{
    static const MMBaseModemAtCommand sec_commands[] = {
        { "+EIAREG=1", 5, FALSE, optional_at_continue },
        { "+CGEREP=2,1", 5, FALSE, optional_at_continue },
        { "+EAIC=0", 5, FALSE, optional_at_continue },
        { "+CLIP=1", 5, FALSE, optional_at_continue },
        { "+COLP=1", 5, FALSE, optional_at_continue },
        { "+CSSN=1,1", 5, FALSE, optional_at_continue },
        { NULL }
    };
    MMPortSerialAt *secondary;
    g_autoptr(GError) error = NULL;

    mm_base_modem_at_sequence_finish (modem, res, NULL, &error);
    if (error)
        mm_obj_warn (modem, "optional voice/SMS AT init incomplete: %s", error->message);

    secondary = mm_base_modem_peek_port_secondary (modem);
    if (secondary) {
        mm_base_modem_at_sequence_full (modem, MM_IFACE_PORT_AT (secondary),
                                        sec_commands, NULL, NULL, NULL,
                                        (GAsyncReadyCallback) power_up_secondary_urc_ready, task);
        return;
    }

    g_task_return_boolean (task, TRUE);
    g_object_unref (task);
}

typedef enum {
    EFUN_OP_POWER_UP,
    EFUN_OP_POWER_DOWN,
} EfunOpType;

typedef struct {
    EfunOpType               type;
    MMBroadbandModemMtkCcci *modem;
    GTask                   *task;
} EfunOp;

static void mtk_ccci_efun_run_next (void);

static void
power_up_radio_ready (MMBaseModem *modem, GAsyncResult *res, GTask *task)
{
    /*
     * Stock MOLY CS voice and SMS initialization verified from libmtk-ril.so:
     *   - CS voice: enable CS call, caller ID (+CLIP/+COLP/+CSSN), voice mode
     *     (+CMOD=0), disable auto-answer (ATS0=0). Keep +EAIC=0 so standard
     *     RING/+CLCC/ATD/ATA/ATH work natively with ModemManager voice iface.
     *   - SMS: enable SMS, PDU mode (+CMGF=0), Phase 2+ (+CSMS=1), SIM storage
     *     (+CPMS="SM","SM","SM"). Leave +CNMI to MMIfaceModemMessaging so CS
     *     SMS arrives via +CMTI on SM instead of unhandled +CMT.
     * Use optional_at_continue so an unsupported or SIM-busy response on one
     * command never aborts the rest of the sequence.
     */
    static const MMBaseModemAtCommand post_commands[] = {
        { "+CEMODE=2", 10, FALSE, optional_at_continue },
        { "+ECFGSET=\"disable_cs_call\",\"0\"", 5, FALSE, optional_at_continue },
        { "+ECFGSET=\"disable_sms\",\"0\"", 5, FALSE, optional_at_continue },
        { "+EAIC=0", 5, FALSE, optional_at_continue },
        { "+CLIP=1", 5, FALSE, optional_at_continue },
        { "+COLP=1", 5, FALSE, optional_at_continue },
        { "+CSSN=1,1", 5, FALSE, optional_at_continue },
        { "+CMOD=0", 5, FALSE, optional_at_continue },
        { "ATS0=0", 5, FALSE, optional_at_continue },
        { "+CMGF=0", 5, FALSE, optional_at_continue },
        { "+CSMS=1", 5, FALSE, optional_at_continue },
        { "+CPMS=\"SM\",\"SM\",\"SM\"", 5, FALSE, optional_at_continue },
        { NULL }
    };
    GError *error = NULL;

    mtk_ccci_efun_in_progress = FALSE;
    mm_base_modem_at_sequence_finish (modem, res, NULL, &error);
    mtk_ccci_efun_run_next ();

    if (error) {
        MM_BROADBAND_MODEM_MTK_CCCI (modem)->radio_wanted = FALSE;
        g_task_return_error (task, error);
        g_object_unref (task);
        return;
    }

    mm_base_modem_at_sequence (modem, post_commands, NULL, NULL,
                               (GAsyncReadyCallback) power_up_voice_sms_ready, task);
}

typedef struct {
    MMBaseModemAtCommand commands[13];
    gchar *ia_cmd;
} PowerUpIaCtx;

static void
power_up_ia_ctx_free (PowerUpIaCtx *ctx)
{
    g_free (ctx->ia_cmd);
    g_free (ctx);
}

typedef struct {
    MMBaseModemAtCommand commands[3];
    gchar *efun_cmd;
} PowerUpRadioCtx;

static void
power_up_radio_ctx_free (PowerUpRadioCtx *ctx)
{
    g_free (ctx->efun_cmd);
    g_free (ctx);
}

static void
power_down_cmd_ready (MMBaseModem *modem, GAsyncResult *res, GTask *task)
{
    GError *error = NULL;

    mtk_ccci_efun_in_progress = FALSE;
    if (!mm_base_modem_at_command_finish (modem, res, &error))
        g_task_return_error (task, error);
    else
        g_task_return_boolean (task, TRUE);
    g_object_unref (task);
    mtk_ccci_efun_run_next ();
}

static void
mtk_ccci_efun_run_next (void)
{
    EfunOp *op;

    if (mtk_ccci_efun_in_progress)
        return;
    op = g_queue_pop_head (&mtk_ccci_efun_queue);
    if (!op)
        return;

    mtk_ccci_efun_in_progress = TRUE;
    if (op->type == EFUN_OP_POWER_UP) {
        MMBroadbandModemMtkCcci *self = op->modem;
        PowerUpRadioCtx *ctx = g_new0 (PowerUpRadioCtx, 1);
        guint mask = mtk_ccci_compute_efun_mask ();

        if (!mask)
            mask = (self->sim_slot >= 1 && self->sim_slot <= 2) ? (1U << (self->sim_slot - 1U)) : 1U;

        ctx->efun_cmd = g_strdup_printf ("+EFUN=%u", mask);
        ctx->commands[0].command = ctx->efun_cmd;
        ctx->commands[0].timeout = 30;
        ctx->commands[0].allow_cached = FALSE;
        ctx->commands[0].response_processor = mm_base_modem_response_processor_no_result_continue;
        ctx->commands[1].command = "+CFUN=1";
        ctx->commands[1].timeout = 30;
        ctx->commands[1].allow_cached = FALSE;
        ctx->commands[1].response_processor = mm_base_modem_response_processor_no_result_continue;
        ctx->commands[2].command = NULL;

        g_task_set_task_data (op->task, ctx, (GDestroyNotify) power_up_radio_ctx_free);
        mm_obj_msg (self, "enabling radio on SIM%u (+EFUN=%u, +CFUN=1)",
                    self->sim_slot ? self->sim_slot : 1U, mask);
        mm_base_modem_at_sequence (MM_BASE_MODEM (self), ctx->commands, NULL, NULL,
                                   (GAsyncReadyCallback) power_up_radio_ready, op->task);
    } else {
        MMBroadbandModemMtkCcci *self = op->modem;
        guint remaining_mask = mtk_ccci_compute_efun_mask ();

        if (remaining_mask > 0) {
            g_autofree gchar *cmd = g_strdup_printf ("+EFUN=%u", remaining_mask);

            mm_obj_msg (self, "powering down SIM%u radio only (+EFUN=%u; peer SIM remains active)",
                        self->sim_slot ? self->sim_slot : 1U, remaining_mask);
            mm_base_modem_at_command (MM_BASE_MODEM (self), cmd, 30, FALSE,
                                      (GAsyncReadyCallback) power_down_cmd_ready, op->task);
        } else {
            mm_base_modem_at_command (MM_BASE_MODEM (self), "+CFUN=4", 30, FALSE,
                                      (GAsyncReadyCallback) power_down_cmd_ready, op->task);
        }
    }
    g_object_unref (op->modem);
    g_free (op);
}

static void
mtk_ccci_efun_enqueue (EfunOpType type, MMBroadbandModemMtkCcci *modem, GTask *task)
{
    EfunOp *op = g_new0 (EfunOp, 1);

    op->type = type;
    op->modem = g_object_ref (modem);
    op->task = task;
    g_queue_push_tail (&mtk_ccci_efun_queue, op);
    mtk_ccci_efun_run_next ();
}

static void
power_up_enable_radio (MMBaseModem *modem, GTask *task)
{
    MMBroadbandModemMtkCcci *self = MM_BROADBAND_MODEM_MTK_CCCI (modem);

    self->radio_wanted = TRUE;
    mtk_ccci_efun_enqueue (EFUN_OP_POWER_UP, self, task);
}

static void
power_up_ia_ready (MMBaseModem *modem, GAsyncResult *res, GTask *task)
{
    g_autoptr(GError) error = NULL;

    mm_base_modem_at_sequence_finish (modem, res, NULL, &error);
    if (error)
        mm_obj_warn (modem, "pre-RF IA/APN init incomplete: %s", error->message);
    power_up_enable_radio (modem, task);
}

static void
power_up_run_pre_rf_ia (MMBaseModem *modem, GTask *task)
{
    MMBroadbandModemMtkCcci *self = MM_BROADBAND_MODEM_MTK_CCCI (modem);
    /*
     * Stock MT6789 nvdata (NVRAM/NVD_DATA/D2A0_001) caches the previous SIM's
     * ICCID and Initial Attach APN (mounted read-only on Linux). When a
     * different SIM is cold-booted or MOLY gets stuck detached after a network
     * detach, MOLY fails LTE attach (searching -> idle/denied) until the AP
     * initializes MTK 4G data mode and sets an Initial Attach APN before RF
     * power-up. Configure empty "" IA APN (3GPP TS 24.301 network-assigned
     * default APN) or the user's explicit initial_eps_settings while RF is
     * still off (CFUN=4).
     */
    static const MMBaseModemAtCommand base_cmds[] = {
        { "+EGTYPE=4", 10, FALSE, optional_at_continue },
        { "+EAPNLOCK=1", 10, FALSE, optional_at_continue },
        { "+EAPNSET", 10, FALSE, optional_at_continue },
        { "+EAPNSET=\"ims\",1,\"\",\"\"", 10, FALSE, optional_at_continue },
        { "+EAPNSET=\"ims\",2,\"type=ims;protocol=IPV4V6;roaming_protocol=IPV4V6;authtype=0;carrier_enabled=1;max_conns=0;max_conns_time=0;wait_time=0;bearer_bitmask=0;inactive_timer=0\"",
          10, FALSE, optional_at_continue },
        { "+EAPNLOCK=0", 10, FALSE, optional_at_continue },
        { "+ECNCFG=1,,,1,1,1", 10, FALSE, optional_at_continue },
        { NULL, 10, FALSE, optional_at_continue },
        { "+EIAREG=1", 10, FALSE, optional_at_continue },
        /*
         * 3GPP TS 24.301 CS/PS mode 2 (data-centric): keeps both EPS (4G LTE)
         * and CS (CSFB) attached while preventing MOLY from detaching E-UTRA
         * after ~150s when host mtk-imsd owns SIP/VoLTE registration and MOLY's
         * internal Android IMC remains unregistered (+CIREGU: 0).
         */
        { "+CEMODE=2", 10, FALSE, optional_at_continue },
        { NULL, 10, FALSE, optional_at_continue },
        { NULL }
    };
    PowerUpIaCtx *ctx = g_new0 (PowerUpIaCtx, 1);
    const gchar *apn = "";
    const gchar *user = "";
    const gchar *pwd = "";
    const gchar *proto = "IPV4V6";
    guint authtype = 0;

    if (self->initial_eps_settings) {
        const gchar *cfg_apn = mm_bearer_properties_get_apn (self->initial_eps_settings);
        const gchar *cfg_user = mm_bearer_properties_get_user (self->initial_eps_settings);
        const gchar *cfg_pwd = mm_bearer_properties_get_password (self->initial_eps_settings);

        if (cfg_apn && mm_mtk_ccci_valid_apn (cfg_apn))
            apn = cfg_apn;
        if (cfg_user && mm_mtk_ccci_valid_cred (cfg_user))
            user = cfg_user;
        if (cfg_pwd && mm_mtk_ccci_valid_cred (cfg_pwd))
            pwd = cfg_pwd;
        proto = mtk_ip_protocol (mm_bearer_properties_get_ip_type (self->initial_eps_settings));
        authtype = mtk_auth_type (user, pwd,
                                  mm_bearer_properties_get_allowed_auth (self->initial_eps_settings));
    }

    G_STATIC_ASSERT (G_N_ELEMENTS (base_cmds) <= G_N_ELEMENTS (ctx->commands));
    memcpy (ctx->commands, base_cmds, sizeof (base_cmds));
    ctx->ia_cmd = g_strdup_printf ("+EIAAPN=\"%s\",0,\"%s\",\"%s\",%u,\"%s\",\"%s\"",
                                   apn, proto, proto, authtype, user, pwd);
    ctx->commands[7].command = ctx->ia_cmd;
    /* Only claim default mobile-data slot on SIM1 boot (or when no peer holds it) */
    if ((self->sim_slot <= 1 || !mtk_ccci_find_peer_modem (self)) &&
        !mtk_ccci_any_peer_data_allowed (self)) {
        ctx->commands[10].command = "+EDALLOW=1";
        self->data_allowed = TRUE;
    }
    g_task_set_task_data (task, ctx, (GDestroyNotify) power_up_ia_ctx_free);

    mm_obj_msg (modem, "initializing MTK pre-RF LTE attach on SIM%u (IA APN='%s', proto=%s)",
                self->sim_slot ? self->sim_slot : 1U, apn, proto);
    mm_base_modem_at_sequence (modem, ctx->commands, NULL, NULL,
                               (GAsyncReadyCallback) power_up_ia_ready, task);
}

static void
power_up_cfun_query_ready (MMBaseModem *modem, GAsyncResult *res, GTask *task)
{
    g_autoptr(GError) error = NULL;
    const gchar *response;
    guint state = 0;

    response = mm_base_modem_at_command_finish (modem, res, &error);
    if (response && mm_3gpp_parse_cfun_query_response (response, &state, NULL) && state == 1) {
        /* Modem radio is already online; skip +EIAAPN to avoid a spurious +CGEV: ME DETACH. */
        power_up_enable_radio (modem, task);
        return;
    }

    power_up_run_pre_rf_ia (modem, task);
}

static void
power_up (MMIfaceModem *iface, GAsyncReadyCallback callback, gpointer user_data)
{
    MMBroadbandModemMtkCcci *self = MM_BROADBAND_MODEM_MTK_CCCI (iface);
    GTask *task = g_task_new (self, NULL, callback, user_data);

    self->powering_down = FALSE;
    self->rf_recovery_attempts = 0;
    g_clear_handle_id (&self->rf_recovery_timer_id, g_source_remove);

    mm_base_modem_at_command (MM_BASE_MODEM (self), "+CFUN?", 5, FALSE,
                              (GAsyncReadyCallback) power_up_cfun_query_ready, task);
}

static gboolean
power_up_finish (MMIfaceModem *self, GAsyncResult *res, GError **error)
{
    return g_task_propagate_boolean (G_TASK (res), error);
}

static void
power_down (MMIfaceModem *iface, GAsyncReadyCallback callback, gpointer user_data)
{
    MMBroadbandModemMtkCcci *self = MM_BROADBAND_MODEM_MTK_CCCI (iface);
    GTask *task = g_task_new (self, NULL, callback, user_data);

    self->powering_down = TRUE;
    self->radio_wanted = FALSE;
    self->data_allowed = FALSE;
    self->was_registered = FALSE;
    g_clear_handle_id (&self->reg_poll_timer_id, g_source_remove);
    g_clear_handle_id (&self->rf_recovery_timer_id, g_source_remove);
    if (self->rf_recovery_delay_id) {
        g_clear_handle_id (&self->rf_recovery_delay_id, g_source_remove);
        self->rf_recovery_in_progress = FALSE;
    }

    mtk_ccci_efun_enqueue (EFUN_OP_POWER_DOWN, self, task);
}

static void
count_live_calls_cb (MMBaseCall *call, gpointer user_data)
{
    gboolean *has_call = user_data;
    MMCallState st = mm_base_call_get_state (call);

    if (st != MM_CALL_STATE_TERMINATED && st != MM_CALL_STATE_UNKNOWN)
        *has_call = TRUE;
}

static gboolean
modem_has_active_voice_call (MMBroadbandModemMtkCcci *self)
{
    g_autoptr(MMCallList) call_list = NULL;
    gboolean has_call = FALSE;

    if (self->ims_bridge && mm_mtk_ccci_ims_bridge_has_call (self->ims_bridge))
        return TRUE;

    g_object_get (self, MM_IFACE_MODEM_VOICE_CALL_LIST, &call_list, NULL);
    if (call_list)
        mm_call_list_foreach (call_list, count_live_calls_cb, &has_call);
    return has_call;
}

static gboolean
modem_should_recover_rf (MMBroadbandModemMtkCcci *self,
                         MMModem3gppRegistrationState *out_reg_state)
{
    MMModemState modem_state = MM_MODEM_STATE_UNKNOWN;
    MMModem3gppRegistrationState reg_state = MM_MODEM_3GPP_REGISTRATION_STATE_UNKNOWN;

    if (self->powering_down)
        return FALSE;

    g_object_get (self,
                  MM_IFACE_MODEM_STATE, &modem_state,
                  MM_IFACE_MODEM_3GPP_REGISTRATION_STATE, &reg_state,
                  NULL);

    if (modem_state != MM_MODEM_STATE_ENABLED)
        return FALSE;

    if (reg_state != MM_MODEM_3GPP_REGISTRATION_STATE_IDLE &&
        reg_state != MM_MODEM_3GPP_REGISTRATION_STATE_DENIED)
        return FALSE;

    if (out_reg_state)
        *out_reg_state = reg_state;
    return TRUE;
}

static guint
rf_recovery_cooldown_sec (guint attempts)
{
    if (attempts == 0)
        return 0;
    if (attempts == 1)
        return 60;
    if (attempts == 2)
        return 180;
    return 300;
}

static void
rf_recovery_power_up_ready (GObject *source, GAsyncResult *res, gpointer user_data)
{
    MMBroadbandModemMtkCcci *self = MM_BROADBAND_MODEM_MTK_CCCI (source);
    g_autoptr(GError) error = NULL;

    self->rf_recovery_in_progress = FALSE;
    self->was_registered = FALSE;

    if (!g_task_propagate_boolean (G_TASK (res), &error))
        mm_obj_warn (self, "RF recovery failed: %s", error->message);
    else
        mm_obj_msg (self, "RF recovery completed; waiting for LTE re-attachment");

    schedule_rf_recovery_check (self);
}

static gboolean
rf_recovery_resume_cb (gpointer user_data)
{
    MMBroadbandModemMtkCcci *self = MM_BROADBAND_MODEM_MTK_CCCI (user_data);
    GTask *task;

    self->rf_recovery_delay_id = 0;
    if (self->powering_down) {
        self->rf_recovery_in_progress = FALSE;
        return G_SOURCE_REMOVE;
    }

    task = g_task_new (self, NULL, rf_recovery_power_up_ready, NULL);
    power_up_run_pre_rf_ia (MM_BASE_MODEM (self), task);
    return G_SOURCE_REMOVE;
}

static void
rf_recovery_cfun4_ready (MMBaseModem *modem, GAsyncResult *res, MMBroadbandModemMtkCcci *self)
{
    g_autoptr(GError) error = NULL;

    if (!mm_base_modem_at_command_finish (modem, res, &error)) {
        mm_obj_warn (self, "RF recovery +CFUN=4 failed: %s", error->message);
        self->rf_recovery_in_progress = FALSE;
        schedule_rf_recovery_check (self);
        g_object_unref (self);
        return;
    }
    if (self->powering_down) {
        self->rf_recovery_in_progress = FALSE;
        g_object_unref (self);
        return;
    }

    /* Brief settle delay before re-initializing IA APN and re-enabling RF. */
    self->rf_recovery_delay_id = g_timeout_add_seconds_full (
        G_PRIORITY_DEFAULT, 1, rf_recovery_resume_cb, self, g_object_unref);
}

static void
rf_recovery_cfun_query_ready (MMBaseModem *modem, GAsyncResult *res, MMBroadbandModemMtkCcci *self)
{
    g_autoptr(GError) error = NULL;
    const gchar *response;
    guint state = 0;

    response = mm_base_modem_at_command_finish (modem, res, &error);
    if (!response || !mm_3gpp_parse_cfun_query_response (response, &state, NULL) ||
        state != 1 || !modem_should_recover_rf (self, NULL) ||
        modem_has_active_voice_call (self)) {
        self->rf_recovery_in_progress = FALSE;
        g_object_unref (self);
        return;
    }

    self->last_rf_recovery_us = g_get_monotonic_time ();
    self->rf_recovery_attempts++;
    {
        guint slot_bit = (self->sim_slot >= 1 && self->sim_slot <= 2) ? (1U << (self->sim_slot - 1U)) : 1U;
        guint other_mask = mtk_ccci_compute_efun_mask () & ~slot_bit;
        g_autofree gchar *off_cmd = other_mask ? g_strdup_printf ("+EFUN=%u", other_mask) :
                                                 g_strdup ("+CFUN=4");

        mm_obj_msg (self, "cycling SIM%u RF (%s -> pre-RF IA -> +EFUN/+CFUN=1) to recover LTE registration (attempt %u)",
                    self->sim_slot ? self->sim_slot : 1U, off_cmd, self->rf_recovery_attempts);
        mm_base_modem_at_command (modem, off_cmd, 30, FALSE,
                                  (GAsyncReadyCallback) rf_recovery_cfun4_ready, self);
    }
}

static gboolean
rf_recovery_timer_cb (gpointer user_data)
{
    MMBroadbandModemMtkCcci *self = MM_BROADBAND_MODEM_MTK_CCCI (user_data);
    MMModem3gppRegistrationState reg_state = MM_MODEM_3GPP_REGISTRATION_STATE_UNKNOWN;

    self->rf_recovery_timer_id = 0;
    if (self->rf_recovery_in_progress || !modem_should_recover_rf (self, &reg_state))
        return G_SOURCE_REMOVE;

    if (modem_has_active_voice_call (self)) {
        mm_obj_dbg (self, "deferring RF recovery during active voice call");
        self->rf_recovery_timer_id = g_timeout_add_seconds (30, rf_recovery_timer_cb, self);
        return G_SOURCE_REMOVE;
    }

    self->rf_recovery_in_progress = TRUE;
    mm_obj_msg (self, "3GPP registration stuck in '%s'; checking +CFUN? for RF recovery",
                mm_modem_3gpp_registration_state_get_string (reg_state));
    mm_base_modem_at_command (MM_BASE_MODEM (self), "+CFUN?", 5, FALSE,
                              (GAsyncReadyCallback) rf_recovery_cfun_query_ready,
                              g_object_ref (self));
    return G_SOURCE_REMOVE;
}

static void
schedule_rf_recovery_check (MMBroadbandModemMtkCcci *self)
{
    guint delay;
    gint64 min_cd_us;

    if (self->rf_recovery_in_progress || self->rf_recovery_timer_id)
        return;
    if (!modem_should_recover_rf (self, NULL))
        return;

    delay = self->was_registered ? 12 : 25;
    min_cd_us = (gint64) rf_recovery_cooldown_sec (self->rf_recovery_attempts) * G_USEC_PER_SEC;
    if (self->last_rf_recovery_us > 0 && min_cd_us > 0) {
        gint64 elapsed = g_get_monotonic_time () - self->last_rf_recovery_us;

        if (elapsed < min_cd_us) {
            guint rem = (guint) ((min_cd_us - elapsed + G_USEC_PER_SEC - 1) / G_USEC_PER_SEC);

            if (rem > delay)
                delay = rem;
        }
    }

    mm_obj_dbg (self, "scheduling MTK RF recovery check in %us (attempts=%u)",
                delay, self->rf_recovery_attempts);
    self->rf_recovery_timer_id = g_timeout_add_seconds (delay, rf_recovery_timer_cb, self);
}

static void
searching_reg_poll_ready (MMIfaceModem3gpp *iface,
                          GAsyncResult     *res,
                          gpointer          user_data G_GNUC_UNUSED)
{
    MMBroadbandModemMtkCcci *self = MM_BROADBAND_MODEM_MTK_CCCI (iface);
    g_autoptr(GError) error = NULL;

    self->reg_poll_in_progress = FALSE;
    if (!mm_iface_modem_3gpp_run_registration_checks_finish (iface, res, &error))
        mm_obj_dbg (self, "searching registration poll error: %s", error->message);
}

static gboolean
searching_reg_poll_cb (gpointer user_data)
{
    MMBroadbandModemMtkCcci *self = MM_BROADBAND_MODEM_MTK_CCCI (user_data);
    MMModemState modem_state = MM_MODEM_STATE_UNKNOWN;
    MMModem3gppRegistrationState reg_state = MM_MODEM_3GPP_REGISTRATION_STATE_UNKNOWN;

    if (self->powering_down) {
        self->reg_poll_timer_id = 0;
        return G_SOURCE_REMOVE;
    }

    g_object_get (self,
                  MM_IFACE_MODEM_STATE, &modem_state,
                  MM_IFACE_MODEM_3GPP_REGISTRATION_STATE, &reg_state,
                  NULL);

    if (mm_modem_3gpp_registration_state_is_registered (reg_state) ||
        modem_state < MM_MODEM_STATE_ENABLED) {
        self->reg_poll_timer_id = 0;
        return G_SOURCE_REMOVE;
    }

    if (reg_state != MM_MODEM_3GPP_REGISTRATION_STATE_SEARCHING &&
        reg_state != MM_MODEM_3GPP_REGISTRATION_STATE_UNKNOWN) {
        self->reg_poll_timer_id = 0;
        return G_SOURCE_REMOVE;
    }

    if (!self->reg_poll_in_progress && !self->rf_recovery_in_progress) {
        self->reg_poll_in_progress = TRUE;
        mm_iface_modem_3gpp_run_registration_checks (
            MM_IFACE_MODEM_3GPP (self),
            (GAsyncReadyCallback) searching_reg_poll_ready,
            NULL);
    }
    return G_SOURCE_CONTINUE;
}

static void
schedule_searching_reg_poll (MMBroadbandModemMtkCcci *self)
{
    if (self->reg_poll_timer_id || self->powering_down)
        return;
    /*
     * On MT6789 MOLY DSDS, secondary SIM (Protocol 2) registers on the network
     * cleanly via +EFUN=3/+CFUN=1 without emitting unsolicited +CREG/+CEREG
     * URCs. Poll registration checks every 5s strictly while SEARCHING so
     * ModemManager transitions to REGISTERED immediately with zero overhead
     * once registered.
     */
    mm_obj_dbg (self, "enabling 5s registration poll while searching on SIM%u",
                self->sim_slot ? self->sim_slot : 1U);
    self->reg_poll_timer_id = g_timeout_add_seconds (5, searching_reg_poll_cb, self);
}

static void
modem_state_or_reg_changed (MMBroadbandModemMtkCcci *self,
                            GParamSpec              *pspec G_GNUC_UNUSED,
                            gpointer                 user_data G_GNUC_UNUSED)
{
    MMModemState modem_state = MM_MODEM_STATE_UNKNOWN;
    MMModem3gppRegistrationState reg_state = MM_MODEM_3GPP_REGISTRATION_STATE_UNKNOWN;

    if (self->powering_down)
        return;

    g_object_get (self,
                  MM_IFACE_MODEM_STATE, &modem_state,
                  MM_IFACE_MODEM_3GPP_REGISTRATION_STATE, &reg_state,
                  NULL);

    if (mm_modem_3gpp_registration_state_is_registered (reg_state)) {
        self->was_registered = TRUE;
        self->rf_recovery_attempts = 0;
        g_clear_handle_id (&self->reg_poll_timer_id, g_source_remove);
        g_clear_handle_id (&self->rf_recovery_timer_id, g_source_remove);
        if (!self->bridge_reg_notified && self->ims_bridge) {
            self->bridge_reg_notified = TRUE;
            mm_mtk_ccci_ims_bridge_urc (self->ims_bridge, "+MTKREG: 1");
        }
        return;
    }

    if ((modem_state == MM_MODEM_STATE_ENABLED || modem_state == MM_MODEM_STATE_SEARCHING) &&
        (reg_state == MM_MODEM_3GPP_REGISTRATION_STATE_SEARCHING ||
         reg_state == MM_MODEM_3GPP_REGISTRATION_STATE_UNKNOWN))
        schedule_searching_reg_poll (self);
    else
        g_clear_handle_id (&self->reg_poll_timer_id, g_source_remove);

    if (self->bridge_reg_notified &&
        (reg_state == MM_MODEM_3GPP_REGISTRATION_STATE_IDLE ||
         reg_state == MM_MODEM_3GPP_REGISTRATION_STATE_DENIED)) {
        self->bridge_reg_notified = FALSE;
        if (self->ims_bridge)
            mm_mtk_ccci_ims_bridge_urc (self->ims_bridge, "+MTKREG: 0");
    }

    if (modem_should_recover_rf (self, NULL))
        schedule_rf_recovery_check (self);
    else
        g_clear_handle_id (&self->rf_recovery_timer_id, g_source_remove);
}

static gboolean
power_down_finish (MMIfaceModem *self, GAsyncResult *res, GError **error)
{
    return g_task_propagate_boolean (G_TASK (res), error);
}

static void
load_signal_quality (MMIfaceModem *self, GAsyncReadyCallback callback, gpointer user_data)
{
    mm_base_modem_at_command (MM_BASE_MODEM (self), "+CESQ", 5, FALSE, callback, user_data);
}

static guint
load_signal_quality_finish (MMIfaceModem *self, GAsyncResult *res, GError **error)
{
    const gchar *response;
    guint rxlev, ber, rscp, ecno, rsrq, rsrp;

    response = mm_base_modem_at_command_finish (MM_BASE_MODEM (self), res, error);
    if (!response || !mm_3gpp_parse_cesq_response (response, &rxlev, &ber, &rscp, &ecno, &rsrq, &rsrp, error))
        return 0;
    if (rsrp <= 97)
        return MIN (rsrp * 100 / 97, 100);
    if (rscp <= 96)
        return MIN (rscp * 100 / 96, 100);
    if (rxlev <= 63)
        return MIN (rxlev * 100 / 63, 100);
    g_set_error_literal (error, MM_CORE_ERROR, MM_CORE_ERROR_FAILED, "CESQ signal unavailable");
    return 0;
}

static void
load_supported_modes (MMIfaceModem *self, GAsyncReadyCallback callback, gpointer user_data)
{
    static const MMModemModeCombination modes[] = {
        { MM_MODEM_MODE_2G, MM_MODEM_MODE_NONE },
        { MM_MODEM_MODE_3G, MM_MODEM_MODE_NONE },
        { MM_MODEM_MODE_4G, MM_MODEM_MODE_NONE },
        { MM_MODEM_MODE_2G | MM_MODEM_MODE_3G, MM_MODEM_MODE_NONE },
        { MM_MODEM_MODE_2G | MM_MODEM_MODE_3G, MM_MODEM_MODE_3G },
        { MM_MODEM_MODE_2G | MM_MODEM_MODE_4G, MM_MODEM_MODE_NONE },
        { MM_MODEM_MODE_2G | MM_MODEM_MODE_4G, MM_MODEM_MODE_4G },
        { MM_MODEM_MODE_3G | MM_MODEM_MODE_4G, MM_MODEM_MODE_NONE },
        { MM_MODEM_MODE_3G | MM_MODEM_MODE_4G, MM_MODEM_MODE_4G },
        { MM_MODEM_MODE_2G | MM_MODEM_MODE_3G | MM_MODEM_MODE_4G, MM_MODEM_MODE_NONE },
        { MM_MODEM_MODE_2G | MM_MODEM_MODE_3G | MM_MODEM_MODE_4G, MM_MODEM_MODE_3G },
        { MM_MODEM_MODE_2G | MM_MODEM_MODE_3G | MM_MODEM_MODE_4G, MM_MODEM_MODE_4G },
    };
    GTask *task = g_task_new (self, NULL, callback, user_data);
    GArray *combinations = g_array_sized_new (FALSE, FALSE,
                                              sizeof (MMModemModeCombination),
                                              G_N_ELEMENTS (modes));

    g_array_append_vals (combinations, modes, G_N_ELEMENTS (modes));
    g_task_return_pointer (task, combinations, (GDestroyNotify) g_array_unref);
    g_object_unref (task);
}

static GArray *
load_supported_modes_finish (MMIfaceModem *self, GAsyncResult *res, GError **error)
{
    return g_task_propagate_pointer (G_TASK (res), error);
}

static void
load_current_modes (MMIfaceModem *self, GAsyncReadyCallback callback, gpointer user_data)
{
    mm_base_modem_at_command (MM_BASE_MODEM (self), "+ERAT?", 5, FALSE, callback, user_data);
}

static gboolean
load_current_modes_finish (MMIfaceModem *self, GAsyncResult *res,
                           MMModemMode *allowed, MMModemMode *preferred, GError **error)
{
    g_autoptr(GMatchInfo) match_info = NULL;
    g_autoptr(GRegex) r = NULL;
    const gchar *response;
    gint erat_mode = -1, erat_pref = -1;

    response = mm_base_modem_at_command_finish (MM_BASE_MODEM (self), res, error);
    if (!response)
        return FALSE;

    r = g_regex_new ("\\+ERAT:\\s*[0-9]+,\\s*[0-9]+,\\s*([0-9]+),\\s*([0-9]+)", 0, 0, error);
    if (!r)
        return FALSE;
    if (!g_regex_match (r, response, 0, &match_info) ||
        !mm_get_int_from_match_info (match_info, 1, &erat_mode) ||
        !mm_get_int_from_match_info (match_info, 2, &erat_pref)) {
        g_set_error (error, MM_CORE_ERROR, MM_CORE_ERROR_FAILED,
                     "Couldn't parse +ERAT response: '%s'", response);
        return FALSE;
    }

    switch (erat_mode) {
    case 0: *allowed = MM_MODEM_MODE_2G; break;
    case 1: *allowed = MM_MODEM_MODE_3G; break;
    case 2: *allowed = MM_MODEM_MODE_2G | MM_MODEM_MODE_3G; break;
    case 3: *allowed = MM_MODEM_MODE_4G; break;
    case 4: *allowed = MM_MODEM_MODE_2G | MM_MODEM_MODE_4G; break;
    case 5: *allowed = MM_MODEM_MODE_3G | MM_MODEM_MODE_4G; break;
    case 6: *allowed = MM_MODEM_MODE_2G | MM_MODEM_MODE_3G | MM_MODEM_MODE_4G; break;
    default:
        g_set_error (error, MM_CORE_ERROR, MM_CORE_ERROR_FAILED,
                     "Unsupported +ERAT mode %d", erat_mode);
        return FALSE;
    }

    switch (erat_pref) {
    case 0: *preferred = MM_MODEM_MODE_NONE; break;
    case 1: *preferred = MM_MODEM_MODE_2G; break;
    case 2: *preferred = MM_MODEM_MODE_3G; break;
    case 3:
    case 4: *preferred = MM_MODEM_MODE_4G; break;
    default:
        *preferred = MM_MODEM_MODE_NONE;
        break;
    }

    return TRUE;
}

static gboolean
set_current_modes_finish (MMIfaceModem *self, GAsyncResult *res, GError **error)
{
    return g_task_propagate_boolean (G_TASK (res), error);
}

static void
set_current_modes_ready (MMBaseModem *modem, GAsyncResult *res, GTask *task)
{
    GError *error = NULL;

    if (!mm_base_modem_at_command_finish (modem, res, &error))
        g_task_return_error (task, error);
    else
        g_task_return_boolean (task, TRUE);
    g_object_unref (task);
}

static void
set_current_modes (MMIfaceModem *self, MMModemMode allowed, MMModemMode preferred,
                   GAsyncReadyCallback callback, gpointer user_data)
{
    GTask *task = g_task_new (self, NULL, callback, user_data);
    g_autofree gchar *command = NULL;
    gint erat_mode = -1, erat_pref = 0;

    if (allowed == MM_MODEM_MODE_ANY) {
        erat_mode = 6;
        erat_pref = 4;
    } else if (allowed == MM_MODEM_MODE_2G) {
        erat_mode = 0;
    } else if (allowed == MM_MODEM_MODE_3G) {
        erat_mode = 1;
    } else if (allowed == (MM_MODEM_MODE_2G | MM_MODEM_MODE_3G)) {
        erat_mode = 2;
    } else if (allowed == MM_MODEM_MODE_4G) {
        erat_mode = 3;
    } else if (allowed == (MM_MODEM_MODE_2G | MM_MODEM_MODE_4G)) {
        erat_mode = 4;
    } else if (allowed == (MM_MODEM_MODE_3G | MM_MODEM_MODE_4G)) {
        erat_mode = 5;
    } else if (allowed == (MM_MODEM_MODE_2G | MM_MODEM_MODE_3G | MM_MODEM_MODE_4G)) {
        erat_mode = 6;
    }

    if (erat_mode < 0) {
        g_task_return_new_error (task, MM_CORE_ERROR, MM_CORE_ERROR_UNSUPPORTED,
                                 "Unsupported RAT mode mask 0x%x", allowed);
        g_object_unref (task);
        return;
    }

    if (allowed != MM_MODEM_MODE_ANY) {
        if (preferred == MM_MODEM_MODE_4G)
            erat_pref = 4;
        else if (preferred == MM_MODEM_MODE_3G)
            erat_pref = 2;
        else if (preferred == MM_MODEM_MODE_2G)
            erat_pref = 1;
        else
            erat_pref = 0;
    }

    command = g_strdup_printf ("+ERAT=%d,%d", erat_mode, erat_pref);
    mm_base_modem_at_command (MM_BASE_MODEM (self), command, 30, FALSE,
                              (GAsyncReadyCallback) set_current_modes_ready, task);
}

static void
load_supported_ip_families (MMIfaceModem *self, GAsyncReadyCallback callback, gpointer user_data)
{
    GTask *task = g_task_new (self, NULL, callback, user_data);

    g_task_return_int (task, MM_BEARER_IP_FAMILY_IPV4 |
                             MM_BEARER_IP_FAMILY_IPV6 |
                             MM_BEARER_IP_FAMILY_IPV4V6);
    g_object_unref (task);
}

static MMBearerIpFamily
load_supported_ip_families_finish (MMIfaceModem *self, GAsyncResult *res, GError **error)
{
    return g_task_propagate_int (G_TASK (res), error);
}

static void
eif_received (MMPortSerialAt *port, GMatchInfo *match, MMBroadbandModem *self)
{
    g_autofree gchar *line = g_match_info_fetch (match, 0);
    EifDispatch disp;
    gboolean parsed;
    GList *l;

    /*
     * On MT6789 MOLY DSDS, the modem delivers +EIF indications for BOTH SIM1
     * and SIM2 PDNs on SIM1's primary AT channel (DLCI 3). Fan out every +EIF
     * line across all active mtk-ccci modems (IMS bridges and bearer lists) so
     * SIM2 data and IMS PDNs receive their +EIF events and ACK on the exact AT
     * channel that emitted them.
     */
    parsed = mm_mtk_ccci_parse_eif (line, &disp.eif);
    disp.rx_modem = MM_BASE_MODEM (self);

    for (l = mtk_ccci_modems; l; l = g_list_next (l)) {
        MMBroadbandModemMtkCcci *m = MM_BROADBAND_MODEM_MTK_CCCI (l->data);

        if (m->ims_bridge)
            mm_mtk_ccci_ims_bridge_urc (m->ims_bridge, line);
        if (parsed) {
            g_autoptr(MMBearerList) list = NULL;

            g_object_get (m, MM_IFACE_MODEM_BEARER_LIST, &list, NULL);
            if (list)
                mm_bearer_list_foreach (list, (MMBearerListForeachFunc) bearer_process_eif, &disp);
        }
    }
}

static void
ims_urc_received (MMPortSerialAt *port, GMatchInfo *match, MMBroadbandModem *self)
{
    g_autofree gchar *line = g_match_info_fetch (match, 0);

    mm_mtk_ccci_ims_bridge_urc (MM_BROADBAND_MODEM_MTK_CCCI (self)->ims_bridge, line);
}

static void
modem_create_sim (MMIfaceModem *self, GAsyncReadyCallback callback, gpointer user_data)
{
    g_async_initable_new_async (MM_TYPE_SIM_MTK_CCCI,
                                G_PRIORITY_DEFAULT,
                                NULL,
                                callback,
                                user_data,
                                MM_BASE_SIM_MODEM, MM_BASE_MODEM (self),
                                MM_BIND_TO, G_OBJECT (self),
                                "active", TRUE,
                                NULL);
}

static MMBaseSim *
modem_create_sim_finish (MMIfaceModem *self, GAsyncResult *res, GError **error)
{
    return mm_base_sim_new_finish (res, error);
}

static void
setup_ports (MMBroadbandModem *_self)
{
    MMBroadbandModemMtkCcci *self = MM_BROADBAND_MODEM_MTK_CCCI (_self);
    MMPortSerialAt *ports[2];
    g_autoptr(GRegex) regex = NULL;
    g_autoptr(GRegex) ims_regex = NULL;
    g_autoptr(GRegex) ignore_regex = NULL;
    guint i;

    MM_BROADBAND_MODEM_CLASS (mm_broadband_modem_mtk_ccci_parent_class)->setup_ports (_self);
    ports[0] = mm_base_modem_peek_port_primary (MM_BASE_MODEM (self));
    ports[1] = mm_base_modem_peek_port_secondary (MM_BASE_MODEM (self));

    if (!self->sim_slot) {
        guint slot = 1;

        if (ports[0]) {
            MMKernelDevice *kd = mm_port_peek_kernel_device (MM_PORT (ports[0]));
            const gchar *sim_prop = kd ? mm_kernel_device_get_property (kd, "ID_MM_MTK_CCCI_SIM") : NULL;

            if (sim_prop && g_str_equal (sim_prop, "2"))
                slot = 2;
        }
        if (slot == 1) {
            const gchar *dev = mm_base_modem_get_device (MM_BASE_MODEM (self));

            if (dev && g_str_has_suffix (dev, "-sim2"))
                slot = 2;
        }
        self->sim_slot = slot;
    }

    if (!g_list_find (mtk_ccci_modems, self))
        mtk_ccci_modems = g_list_append (mtk_ccci_modems, self);

    if (!self->ims_bridge) {
        self->ims_bridge = mm_mtk_ccci_ims_bridge_new (MM_BASE_MODEM (self), self->sim_slot);
        g_object_set_data (G_OBJECT (self), MM_MTK_CCCI_IMS_BRIDGE_KEY, self->ims_bridge);
    }

    regex = g_regex_new ("\\r\\n\\+EIF:[^\\r\\n]*\\r\\n", G_REGEX_RAW | G_REGEX_OPTIMIZE, 0, NULL);
    ims_regex = g_regex_new ("\\r\\n\\+(?:CIREGU|EIMSPDN|EIMSPDIS|EIMS|CGEV):[^\\r\\n]*\\r\\n",
                             G_REGEX_RAW | G_REGEX_OPTIMIZE, 0, NULL);
    /* Strip MTK unsolicited status URCs that otherwise contaminate +CEMODE? / AT replies. */
    ignore_regex = g_regex_new ("\\r\\n\\+(?:ECEVDP|EWIFIPDNACT|EIMCFLAG):[^\\r\\n]*\\r\\n",
                                G_REGEX_RAW | G_REGEX_OPTIMIZE, 0, NULL);
    for (i = 0; i < 2; i++) {
        if (!ports[i])
            continue;
        mm_port_serial_at_add_unsolicited_msg_handler (ports[i], regex,
                                                       (MMPortSerialAtUnsolicitedMsgFn) eif_received, _self, NULL);
        mm_port_serial_at_add_unsolicited_msg_handler (ports[i], ims_regex,
                                                       (MMPortSerialAtUnsolicitedMsgFn) ims_urc_received, _self, NULL);
        mm_port_serial_at_add_unsolicited_msg_handler (ports[i], ignore_regex, NULL, NULL, NULL);
    }
}

static void
iface_modem_init (MMIfaceModemInterface *iface)
{
    iface->create_sim = modem_create_sim;
    iface->create_sim_finish = modem_create_sim_finish;
    iface->create_bearer = create_bearer;
    iface->create_bearer_finish = create_bearer_finish;
    iface->create_bearer_list = create_bearer_list;
    iface->modem_power_up = power_up;
    iface->modem_power_up_finish = power_up_finish;
    iface->modem_power_down = power_down;
    iface->modem_power_down_finish = power_down_finish;
    iface->load_signal_quality = load_signal_quality;
    iface->load_signal_quality_finish = load_signal_quality_finish;
    iface->load_supported_modes = load_supported_modes;
    iface->load_supported_modes_finish = load_supported_modes_finish;
    iface->load_current_modes = load_current_modes;
    iface->load_current_modes_finish = load_current_modes_finish;
    iface->set_current_modes = set_current_modes;
    iface->set_current_modes_finish = set_current_modes_finish;
    iface->load_supported_ip_families = load_supported_ip_families;
    iface->load_supported_ip_families_finish = load_supported_ip_families_finish;
    iface->setup_flow_control = NULL;
    iface->setup_flow_control_finish = NULL;
}

static void
mm_broadband_modem_mtk_ccci_init (MMBroadbandModemMtkCcci *self)
{
    g_signal_connect (self,
                      "notify::" MM_IFACE_MODEM_STATE,
                      G_CALLBACK (modem_state_or_reg_changed),
                      NULL);
    g_signal_connect (self,
                      "notify::" MM_IFACE_MODEM_3GPP_REGISTRATION_STATE,
                      G_CALLBACK (modem_state_or_reg_changed),
                      NULL);
}

static void
modem_dispose (GObject *object)
{
    MMBroadbandModemMtkCcci *self = MM_BROADBAND_MODEM_MTK_CCCI (object);

    self->powering_down = TRUE;
    self->radio_wanted = FALSE;
    self->data_allowed = FALSE;
    mtk_ccci_modems = g_list_remove (mtk_ccci_modems, self);
    g_clear_handle_id (&self->reg_poll_timer_id, g_source_remove);
    g_clear_handle_id (&self->rf_recovery_timer_id, g_source_remove);
    g_clear_handle_id (&self->rf_recovery_delay_id, g_source_remove);
    g_object_set_data (object, MM_MTK_CCCI_IMS_BRIDGE_KEY, NULL);
    g_clear_pointer (&self->ims_bridge, mm_mtk_ccci_ims_bridge_free);
    G_OBJECT_CLASS (mm_broadband_modem_mtk_ccci_parent_class)->dispose (object);
}

static void
modem_finalize (GObject *object)
{
    g_clear_object (&MM_BROADBAND_MODEM_MTK_CCCI (object)->initial_eps_settings);
    G_OBJECT_CLASS (mm_broadband_modem_mtk_ccci_parent_class)->finalize (object);
}

static void
mm_broadband_modem_mtk_ccci_class_init (MMBroadbandModemMtkCcciClass *klass)
{
    G_OBJECT_CLASS (klass)->dispose = modem_dispose;
    G_OBJECT_CLASS (klass)->finalize = modem_finalize;
    MM_BROADBAND_MODEM_CLASS (klass)->setup_ports = setup_ports;
    MM_BROADBAND_MODEM_CLASS (klass)->initialization_started = initialization_started;
    MM_BROADBAND_MODEM_CLASS (klass)->initialization_started_finish = initialization_started_finish;
    MM_BROADBAND_MODEM_CLASS (klass)->create_sms = messaging_create_sms;
}

#define MM_TYPE_PLUGIN_MTK_CCCI (mm_plugin_mtk_ccci_get_type ())
MM_DEFINE_PLUGIN (MTK_CCCI, mtk_ccci, MtkCcci)

static MMBaseModem *
create_modem (MMPlugin *self, const gchar *uid, const gchar *physdev,
              const gchar **drivers, guint16 vendor, guint16 product,
              guint16 subsystem_vendor, guint16 subsystem_device, GList *probes, GError **error)
{
    return g_object_new (MM_TYPE_BROADBAND_MODEM_MTK_CCCI,
                          MM_BASE_MODEM_DEVICE, uid,
                          MM_BASE_MODEM_PHYSDEV, physdev,
                          MM_BASE_MODEM_DRIVERS, drivers,
                          MM_BASE_MODEM_PLUGIN, mm_plugin_get_name (self),
                          MM_BASE_MODEM_VENDOR_ID, vendor,
                          MM_BASE_MODEM_PRODUCT_ID, product,
                          MM_BASE_MODEM_DATA_NET_SUPPORTED, TRUE,
                          MM_BASE_MODEM_DATA_TTY_SUPPORTED, FALSE,
                          NULL);
}

MM_PLUGIN_NAMED_CREATOR_SCOPE MMPlugin *
mm_plugin_create_mtk_ccci (void)
{
    static const gchar *subsystems[] = { "wwan", "net", NULL };
    static const gchar *tags[] = { "ID_MM_MTK_CCCI", NULL };

    return g_object_new (MM_TYPE_PLUGIN_MTK_CCCI,
                          MM_PLUGIN_NAME, MM_MODULE_NAME,
                          MM_PLUGIN_ALLOWED_SUBSYSTEMS, subsystems,
                          MM_PLUGIN_ALLOWED_UDEV_TAGS, tags,
                          MM_PLUGIN_ALLOWED_AT, TRUE,
                          MM_PLUGIN_SEND_LF, TRUE,
                          NULL);
}

static void mm_plugin_mtk_ccci_init (MMPluginMtkCcci *self) {}

static void
mm_plugin_mtk_ccci_class_init (MMPluginMtkCcciClass *klass)
{
    MM_PLUGIN_CLASS (klass)->create_modem = create_modem;
}
