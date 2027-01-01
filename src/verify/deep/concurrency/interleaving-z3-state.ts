// Symbolic Z3 QF_LIA encoders for query-cache coherency, optimistic rollback, IndexedDB, and Service Worker multi-tab races.
import { mv, runConcurrencyQuery, smtBool, type ConcurrencySmtOptions, type SmtCheckOutcome } from "./interleaving-z3"

export const checkQueryPrefixSmt = (
  params: {
    readonly opApi: string
    readonly opKey: string
    readonly queryApi: string
    readonly queryKey: string
    readonly prefixLen: number
    readonly queryLen: number
    readonly mismatchIdx: number
  },
  opts: ConcurrencySmtOptions
): Promise<SmtCheckOutcome> => {
  const query = [
    "(set-logic QF_LIA)",
    "(declare-const t_get_start Int)",
    "(declare-const t_mut_write Int)",
    "(declare-const t_get_resolve Int)",
    "(declare-const prefix_len Int)",
    "(declare-const query_len Int)",
    "(declare-const mismatch_idx Int)",
    "(declare-const covered Int)",
    "(declare-const stale_resurrect Int)",
    "(assert (>= t_get_start 0))",
    "(assert (< t_get_start t_mut_write))",
    "(assert (< t_mut_write t_get_resolve))",
    `(assert (= prefix_len ${params.prefixLen}))`,
    `(assert (= query_len ${params.queryLen}))`,
    `(assert (= mismatch_idx ${params.mismatchIdx}))`,
    "(assert (= covered (ite (and (<= prefix_len query_len) (< mismatch_idx 0)) 1 0)))",
    "(assert (= stale_resurrect (ite (= covered 0) 1 0)))",
    "(assert (= stale_resurrect 1))",
    "(check-sat)",
    "(get-model)",
  ].join("\n")
  return runConcurrencyQuery("screenproof/query-cache/prefix-coverage", query, opts, (m) => {
    const t0 = mv(m, "t_get_start", 0)
    const t1 = mv(m, "t_mut_write", 1)
    const t2 = mv(m, "t_get_resolve", 2)
    return `${params.opApi} prefix ${params.opKey} does not cover ${params.queryApi} key ${params.queryKey} -> GET (t=${t0}) survives mutation write (t=${t1}) and resolves at t=${t2} resurrecting stale cache data.`
  })
}

export const checkOptimisticRollbackSmt = (wholesaleRollback: boolean, opts: ConcurrencySmtOptions): Promise<SmtCheckOutcome> => {
  const query = [
    "(set-logic QF_LIA)",
    "(declare-const e1 Int)",
    "(declare-const e2 Int)",
    "(declare-const t1_snap Int)",
    "(declare-const t2_commit Int)",
    "(declare-const t1_rollback Int)",
    "(declare-const base_items Int)",
    "(declare-const snap_items Int)",
    "(declare-const after_m2_items Int)",
    "(declare-const after_rb_items Int)",
    "(declare-const wholesale Int)",
    "(declare-const lost_m2 Int)",
    "(assert (>= e1 0))",
    "(assert (< e1 e2))",
    "(assert (>= t1_snap 0))",
    "(assert (< t1_snap t2_commit))",
    "(assert (< t2_commit t1_rollback))",
    "(assert (> base_items 0))",
    "(assert (= snap_items base_items))",
    "(assert (= after_m2_items (+ base_items 2)))",
    `(assert (= wholesale ${smtBool(wholesaleRollback)}))`,
    "(assert (= after_rb_items (ite (= wholesale 1) snap_items (- after_m2_items 1))))",
    "(assert (= lost_m2 (ite (< after_rb_items (+ base_items 1)) 1 0)))",
    "(assert (= lost_m2 1))",
    "(check-sat)",
    "(get-model)",
  ].join("\n")
  return runConcurrencyQuery("screenproof/query-cache/optimistic-rollback", query, opts, (m) => {
    const e1 = mv(m, "e1", 0)
    const e2 = mv(m, "e2", 1)
    const ts = mv(m, "t1_snap", 0)
    const tc = mv(m, "t2_commit", 1)
    const tr = mv(m, "t1_rollback", 2)
    const afterM2 = mv(m, "after_m2_items", 3)
    const afterRb = mv(m, "after_rb_items", 1)
    return `Mutation #1 (epoch ${e1}, snapshot at t=${ts}) runs while Mutation #2 (epoch ${e2}) commits at t=${tc} (items=${afterM2}); wholesale rollback at t=${tr} restores items=${afterRb} and erases committed Mutation #2.`
  })
}

export const checkOptimisticCancelSmt = (hasCancel: boolean, opts: ConcurrencySmtOptions): Promise<SmtCheckOutcome> => {
  const query = [
    "(set-logic QF_LIA)",
    "(declare-const t_get_start Int)",
    "(declare-const t_mut_write Int)",
    "(declare-const t_get_resolve Int)",
    "(declare-const has_cancel Int)",
    "(declare-const aborted Int)",
    "(declare-const stale_overwrite Int)",
    "(assert (>= t_get_start 0))",
    "(assert (< t_get_start t_mut_write))",
    "(assert (< t_mut_write t_get_resolve))",
    `(assert (= has_cancel ${smtBool(hasCancel)}))`,
    "(assert (= aborted (ite (= has_cancel 1) 1 0)))",
    "(assert (= stale_overwrite (ite (= aborted 0) 1 0)))",
    "(assert (= stale_overwrite 1))",
    "(check-sat)",
    "(get-model)",
  ].join("\n")
  return runConcurrencyQuery("screenproof/query-cache/optimistic-cancel", query, opts, (m) => {
    const t0 = mv(m, "t_get_start", 0)
    const t1 = mv(m, "t_mut_write", 1)
    const t2 = mv(m, "t_get_resolve", 2)
    return `GET request (started at t=${t0}) stays in flight without cancelQueries during optimistic setQueryData (t=${t1}) and resolves at t=${t2}, overwriting optimistic cache state.`
  })
}

export const checkIdbTxAutoCommitSmt = (txName: string, method: string, reason: string, yielded: boolean, opts: ConcurrencySmtOptions): Promise<SmtCheckOutcome> => {
  const query = [
    "(set-logic QF_LIA)",
    "(declare-const t_open Int)",
    "(declare-const t_step Int)",
    "(declare-const t_call Int)",
    "(declare-const yielded_non_idb Int)",
    "(declare-const txAutoCommitted Int)",
    "(declare-const tx_inactive_error Int)",
    "(assert (>= t_open 0))",
    "(assert (< t_open t_step))",
    "(assert (< t_step t_call))",
    `(assert (= yielded_non_idb ${smtBool(yielded)}))`,
    "(assert (= txAutoCommitted (ite (and (= yielded_non_idb 1) (< t_open t_step)) 1 0)))",
    "(assert (= tx_inactive_error (ite (and (= txAutoCommitted 1) (< t_step t_call)) 1 0)))",
    "(assert (= tx_inactive_error 1))",
    "(check-sat)",
    "(get-model)",
  ].join("\n")
  return runConcurrencyQuery("screenproof/sw-multitab/idb-tx-auto-commit", query, opts, (m) => {
    const tOpen = mv(m, "t_open", 0)
    const tYield = mv(m, "t_step", 1)
    const tCall = mv(m, "t_call", 2)
    const auto = mv(m, "txAutoCommitted", 1)
    return `IndexedDB transaction "${txName}" opens at t=${tOpen}, yields to ${reason} at t=${tYield} (txAutoCommitted=${auto}), and calls .${method}() at t=${tCall} on an auto-committed inactive transaction.`
  })
}

export const checkSwSplitBrainSmt = (hasGuard: boolean, opts: ConcurrencySmtOptions): Promise<SmtCheckOutcome> => {
  const query = [
    "(set-logic QF_LIA)",
    "(declare-const tab1 Int)",
    "(declare-const tab2 Int)",
    "(declare-const t_tab1_load Int)",
    "(declare-const t_sw2_claim Int)",
    "(declare-const t_sw2_delete Int)",
    "(declare-const t_tab1_lazy Int)",
    "(declare-const has_guard Int)",
    "(declare-const v1_cache_alive Int)",
    "(declare-const chunk_skew_404 Int)",
    "(assert (>= tab1 1))",
    "(assert (>= tab2 1))",
    "(assert (distinct tab1 tab2))",
    "(assert (>= t_tab1_load 0))",
    "(assert (< t_tab1_load t_sw2_claim))",
    "(assert (< t_sw2_claim t_sw2_delete))",
    "(assert (< t_sw2_delete t_tab1_lazy))",
    `(assert (= has_guard ${smtBool(hasGuard)}))`,
    "(assert (= v1_cache_alive (ite (= has_guard 1) 1 0)))",
    "(assert (= chunk_skew_404 (ite (and (distinct tab1 tab2) (= v1_cache_alive 0) (< t_tab1_load t_tab1_lazy)) 1 0)))",
    "(assert (= chunk_skew_404 1))",
    "(check-sat)",
    "(get-model)",
  ].join("\n")
  return runConcurrencyQuery("screenproof/sw-multitab/sw-split-brain", query, opts, (m) => {
    const tab1 = mv(m, "tab1", 1)
    const tab2 = mv(m, "tab2", 2)
    const tl = mv(m, "t_tab1_load", 0)
    const tc = mv(m, "t_sw2_claim", 1)
    const td = mv(m, "t_sw2_delete", 2)
    const tz = mv(m, "t_tab1_lazy", 3)
    return `Tab #${tab1} loads v1 bundle at t=${tl}; SW v2 (from Tab #${tab2} != Tab #${tab1}) runs skipWaiting/clients.claim at t=${tc} and deletes v1 cache at t=${td} (v1CacheAlive=0); Tab #${tab1} fetches a lazy v1 chunk at t=${tz} and hits a split-brain 404.`
  })
}

export const checkIdbVersionChangeSmt = (hasClose: boolean, opts: ConcurrencySmtOptions): Promise<SmtCheckOutcome> => {
  const query = [
    "(set-logic QF_LIA)",
    "(declare-const tab1 Int)",
    "(declare-const tab2 Int)",
    "(declare-const t_tab1_open Int)",
    "(declare-const t_tab2_upgrade Int)",
    "(declare-const has_close Int)",
    "(declare-const tab1_conn_open Int)",
    "(declare-const upgrade_deadlock Int)",
    "(assert (>= tab1 1))",
    "(assert (>= tab2 1))",
    "(assert (distinct tab1 tab2))",
    "(assert (>= t_tab1_open 0))",
    "(assert (< t_tab1_open t_tab2_upgrade))",
    `(assert (= has_close ${smtBool(hasClose)}))`,
    "(assert (= tab1_conn_open (ite (= has_close 1) 0 1)))",
    "(assert (= upgrade_deadlock (ite (and (distinct tab1 tab2) (= tab1_conn_open 1)) 1 0)))",
    "(assert (= upgrade_deadlock 1))",
    "(check-sat)",
    "(get-model)",
  ].join("\n")
  return runConcurrencyQuery("screenproof/sw-multitab/idb-versionchange", query, opts, (m) => {
    const tab1 = mv(m, "tab1", 1)
    const tab2 = mv(m, "tab2", 2)
    const t1 = mv(m, "t_tab1_open", 0)
    const t2 = mv(m, "t_tab2_upgrade", 1)
    return `Tab #${tab1} holds IDB v1 open from t=${t1} without closing on versionchange; Tab #${tab2} (!= Tab #${tab1}) calls indexedDB.open() for upgrade at t=${t2} and blocks on a permanent upgrade deadlock.`
  })
}

export const checkAuthResurrectionSmt = (hasEpochGuard: boolean, opts: ConcurrencySmtOptions): Promise<SmtCheckOutcome> => {
  const query = [
    "(set-logic QF_LIA)",
    "(declare-const tab1 Int)",
    "(declare-const tab2 Int)",
    "(declare-const e1 Int)",
    "(declare-const e2 Int)",
    "(declare-const t_refresh_start Int)",
    "(declare-const t_logout Int)",
    "(declare-const t_refresh_write Int)",
    "(declare-const has_epoch_guard Int)",
    "(declare-const logged_out Int)",
    "(declare-const auth_resurrected Int)",
    "(assert (>= tab1 1))",
    "(assert (>= tab2 1))",
    "(assert (distinct tab1 tab2))",
    "(assert (>= e1 0))",
    "(assert (< e1 e2))",
    "(assert (>= t_refresh_start 0))",
    "(assert (< t_refresh_start t_logout))",
    "(assert (< t_logout t_refresh_write))",
    "(assert (= logged_out 1))",
    `(assert (= has_epoch_guard ${smtBool(hasEpochGuard)}))`,
    "(assert (= auth_resurrected (ite (or (= has_epoch_guard 0) (not (< e1 e2))) 1 0)))",
    "(assert (= auth_resurrected 1))",
    "(check-sat)",
    "(get-model)",
  ].join("\n")
  return runConcurrencyQuery("screenproof/sw-multitab/auth-resurrection", query, opts, (m) => {
    const tab1 = mv(m, "tab1", 1)
    const tab2 = mv(m, "tab2", 2)
    const e1 = mv(m, "e1", 0)
    const e2 = mv(m, "e2", 1)
    const ts = mv(m, "t_refresh_start", 0)
    const tl = mv(m, "t_logout", 1)
    const tw = mv(m, "t_refresh_write", 2)
    return `Tab #${tab1} (epoch ${e1}, refresh started at t=${ts}) resolves at t=${tw} after Tab #${tab2} (!= Tab #${tab1}) broadcasts logout (epoch ${e2}, t=${tl}) without a monotonic session epoch guard and resurrects the cleared auth token.`
  })
}
