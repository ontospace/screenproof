// lemmascript-exempt(io-adapter): Lowers Effect Command.Service, StreamService, InfiniteService, and QueryService specs into Dafny modules verified against verified Effect framework kernels via Bayleaf.
import type { EffectCommandConcurrency, EffectCommandSpec, EffectQuerySpec, EffectStreamSpec, EffectUiReport, EffectUiSpec } from "../../effect/ui-types"
import { stableStringify } from "../../effect/ui-types"
import type { RuleDiagnostic } from "../../kernel/types"
import type { BayleafBackend } from "../../verify/bayleaf"
import type { VcCache } from "../../verify/cache"
import { proveAgainstFrameworkKernel, type ComposeKernelResult, type KernelId } from "../../verify/kernel-compose"

export interface EffectComposeOptions {
  readonly timeoutMs?: number
  readonly backend?: BayleafBackend
  readonly cache?: VcCache
  readonly signal?: AbortSignal
}

export interface EffectKernelObligation {
  readonly subject: string
  readonly kind: "command" | "stream" | "infinite" | "query-cache-key"
  readonly kernelId: KernelId
  readonly property: string
  readonly result: ComposeKernelResult
  readonly diagnostic?: RuleDiagnostic
}

export interface EffectBayleafReport {
  readonly ok: boolean
  readonly name: string
  readonly obligations: readonly EffectKernelObligation[]
  readonly diagnostics: readonly RuleDiagnostic[]
  readonly baseReport?: EffectUiReport
}

const safeIdent = (raw: string, fallback: string): string => {
  const cleaned = raw.replace(/[^A-Za-z0-9_]/g, "_").replace(/^_+|_+$/g, "")
  if (cleaned.length === 0) return fallback
  return /^[0-9]/.test(cleaned) ? `_${cleaned}` : cleaned
}

const buildDiagnostic = (ruleId: string, location: string, message: string, proofLevel: RuleDiagnostic["proofLevel"]): RuleDiagnostic => ({
  ruleId,
  severity: "error",
  location,
  message,
  proofLevel,
})

const mapProofLevel = (res: ComposeKernelResult): RuleDiagnostic["proofLevel"] => (res.status === "refuted" ? "smt-proved" : "bounded-model-checked")

const optFields = (opts: EffectComposeOptions): Partial<Pick<EffectComposeOptions, "backend" | "cache" | "signal">> => ({
  ...(opts.backend !== undefined ? { backend: opts.backend } : {}),
  ...(opts.cache !== undefined ? { cache: opts.cache } : {}),
  ...(opts.signal !== undefined ? { signal: opts.signal } : {}),
})

const runKernel = (kernelId: KernelId, userModuleName: string, userModuleSource: string, ruleId: string, opts: EffectComposeOptions): Promise<ComposeKernelResult> =>
  proveAgainstFrameworkKernel({ kernelId, userModuleName, userModuleSource, ruleId, timeoutMs: opts.timeoutMs ?? 8_000, ...optFields(opts) })

const buildSwitchSource = (mod: string, cancelsInFlight: boolean): string =>
  cancelsInFlight
    ? `module ${mod} {
  import opened EffectCommandConcurrency
  lemma UserSwitchPreservesSafety(events: seq<SwitchEvent>, v1: int, v2: int)
    ensures ValidSwitchState(RunSwitchTrace(InitCommand(Switch), events))
    ensures |RunSwitchTrace(InitCommand(Switch), events).active| <= 1
    ensures var s1 := StartSwitch(InitCommand(Switch), v1);
            var s2 := StartSwitch(s1, v2);
            s2.active[0].seqNum == 1 && 0 in s2.canceledIds && CompleteSwitch(s2, 0).lastCommittedSeq == -1
  {
    SwitchTracePreservesInvariant(events);
    var s0 := InitCommand(Switch);
    var s1 := StartSwitch(s0, v1);
    SwitchStartCancelsPriorFlights(s0, v1);
    assert s1.active == [Flight(0, 0, v1)];
    var s2 := StartSwitch(s1, v2);
    SwitchStartCancelsPriorFlights(s1, v2);
    assert s1.active[0].id in s2.canceledIds;
    SwitchNoStaleOverwrite(s2, 0);
  }
}`
    : `module ${mod} {
  import opened EffectCommandConcurrency
  function UncanceledSwitch(s: CommandState, value: int): CommandState
    requires ValidSwitchState(s)
  {
    var f := Flight(s.nextSeq, s.nextSeq, value);
    CommandState(Switch, s.nextSeq + 1, [f] + s.active, [], s.committed, s.canceledIds, s.lastCommittedSeq)
  }
  lemma UserSwitchStaleOverwriteBlocked(v1: int, v2: int)
    ensures var s2 := UncanceledSwitch(UncanceledSwitch(InitCommand(Switch), v1), v2);
            |s2.active| <= 1 && 0 in s2.canceledIds
  {}
}`

const buildQueueSource = (mod: string, preservesOrder: boolean): string =>
  preservesOrder
    ? `module ${mod} {
  import opened EffectCommandConcurrency
  lemma UserQueuePreservesFifo(events: seq<QueueEvent>)
    ensures ValidQueueState(RunQueueTrace(InitCommand(Queue), events))
    ensures StrictlyIncreasingSeq(RunQueueTrace(InitCommand(Queue), events).committed)
    ensures |RunQueueTrace(InitCommand(Queue), events).active| <= 1
  { QueueTracePreservesInvariant(events); }
}`
    : `module ${mod} {
  import opened EffectCommandConcurrency
  function OutOfOrderCommit(v1: int, v2: int): seq<Flight> { [Flight(1, 1, v2), Flight(0, 0, v1)] }
  lemma UserQueuePreservesFifo(v1: int, v2: int)
    ensures StrictlyIncreasingSeq(OutOfOrderCommit(v1, v2))
  {}
}`

const buildDropSource = (mod: string, tracksActiveFlight: boolean): string =>
  tracksActiveFlight
    ? `module ${mod} {
  import opened EffectCommandConcurrency
  lemma UserDropBoundsConcurrency(events: seq<DropEvent>, v1: int, v2: int)
    ensures ValidDropState(RunDropTrace(InitCommand(Drop), events))
    ensures |RunDropTrace(InitCommand(Drop), events).active| <= 1
    ensures StartDrop(StartDrop(InitCommand(Drop), v1), v2) == StartDrop(InitCommand(Drop), v1)
  { DropTracePreservesInvariant(events); DropIgnoresWhileActive(StartDrop(InitCommand(Drop), v1), v2); }
}`
    : `module ${mod} {
  import opened EffectCommandConcurrency
  function UntrackedStart(s: CommandState, value: int): CommandState
    requires ValidDropState(s)
  {
    var f := Flight(s.nextSeq, s.nextSeq, value);
    CommandState(Drop, s.nextSeq + 1, s.active + [f], [], s.committed, s.canceledIds, s.lastCommittedSeq)
  }
  lemma UserDropBoundsConcurrency(v1: int, v2: int)
    ensures |UntrackedStart(UntrackedStart(InitCommand(Drop), v1), v2).active| <= 1
  {}
}`

const commandSourceFor = (cmd: EffectCommandSpec, mod: string): string => {
  if (cmd.concurrency === "switch") return buildSwitchSource(mod, cmd.cancelsInFlight !== false)
  if (cmd.concurrency === "queue") return buildQueueSource(mod, cmd.preservesOrder !== false)
  return buildDropSource(mod, cmd.tracksActiveFlight !== false)
}

const COMMAND_FAILURE_TEXT: Readonly<Record<EffectCommandConcurrency, string>> = {
  switch: "does not cancel an older in-flight request when a newer one starts, so stale results can overwrite the latest state.",
  queue: "does not preserve FIFO execution order, so a later command can commit before an earlier one.",
  drop: "does not track the active in-flight command, so overlapping executions can run concurrently.",
  exhaust: "does not track the active in-flight command, so overlapping executions can run concurrently.",
}

/** Verify one Effect `Command.Service` definition against `effect/CommandConcurrency` using Bayleaf. */
export const verifyEffectCommandWithBayleaf = async (cmd: EffectCommandSpec, opts: EffectComposeOptions = {}): Promise<EffectKernelObligation> => {
  const mod = `EffectCmd_${safeIdent(cmd.id, "cmd")}`
  const source = commandSourceFor(cmd, mod)
  const ruleId = `screenproof/effect-kernel-command-${cmd.concurrency}`
  const result = await runKernel("effect/CommandConcurrency", mod, source, ruleId, opts)
  const property = `Command.Service "${cmd.id}" (${cmd.concurrency}) concurrency invariant`
  const diagnostic = result.ok
    ? undefined
    : buildDiagnostic(ruleId, cmd.id, `Command.Service "${cmd.id}" (${cmd.concurrency}) ${COMMAND_FAILURE_TEXT[cmd.concurrency]}`, mapProofLevel(result))
  return { subject: cmd.id, kind: "command", kernelId: "effect/CommandConcurrency", property, result, ...(diagnostic !== undefined ? { diagnostic } : {}) }
}

const buildStreamSource = (s: EffectStreamSpec, mod: string): string => {
  if (s.handlesRevocationTerminal !== true) return buildRevocationBugStreamSource(mod)
  if (s.reconnectAfterRevocation === true) return buildRevocationBugStreamSource(mod)
  return buildConnectedStreamSource(s, mod)
}

const buildRevocationBugStreamSource = (mod: string): string => `
module ${mod} {
  import opened EffectStreamAndQuery

  function UserStep(s: StreamState, e: StreamEvent): StreamState
  {
    match s.status {
      case Revoked =>
        if e.Reconnect? then StreamState(Connecting, s.lastSeq, s.chunksReceived) else s
      case _ => StepStream(s, e)
    }
  }

  lemma UserRevokedIsTerminal(s: StreamState, e: StreamEvent)
    requires s.status == Revoked
    ensures UserStep(s, e).status == Revoked
  {
  }
}
`

const buildPauseBugStreamSource = (mod: string): string => `
module ${mod} {
  import opened EffectStreamAndQuery

  function UserStep(s: StreamState, e: StreamEvent): StreamState
  {
    if s.status == Streaming && e.Disconnected? then s
    else StepStream(s, e)
  }

  lemma UserDisconnectPauses(s: StreamState)
    requires s.status == Streaming
    ensures UserStep(s, Disconnected).status == Paused
  {
  }
}
`

const buildReconnectBugStreamSource = (mod: string): string => `
module ${mod} {
  import opened EffectStreamAndQuery

  function UserStep(s: StreamState, e: StreamEvent): StreamState
  {
    if s.status == Paused && e.Reconnect? then s
    else StepStream(s, e)
  }

  lemma UserReconnectsFromPause(s: StreamState)
    requires s.status == Paused
    ensures UserStep(s, Reconnect).status == Connecting
  {
  }
}
`

const buildConnectedStreamSource = (s: EffectStreamSpec, mod: string): string => {
  if (!s.handlesDisconnectPause) return buildPauseBugStreamSource(mod)
  if (!s.handlesReconnect) return buildReconnectBugStreamSource(mod)
  return `
module ${mod} {
  import opened EffectStreamAndQuery

  lemma UserStreamLifecycleSafe(s: StreamState, events: seq<StreamEvent>)
    requires ValidStream(s)
    ensures ValidStream(RunStreamTrace(s, events))
    ensures RunStreamTrace(s, events).lastSeq >= s.lastSeq
    ensures s.status == Revoked ==> RunStreamTrace(s, events).status == Revoked
    ensures s.status == Streaming ==> StepStream(s, Disconnected).status == Paused
    ensures s.status == Paused ==> StepStream(s, Reconnect).status == Connecting
  {
    StreamTracePreservesInvariant(s, events);
    if s.status == Revoked {
      RevokedPermanentAcrossTrace(s, events);
    }
  }
}
`
}

const streamFailureReason = (s: EffectStreamSpec): string => {
  if (!s.handlesRevocationTerminal || s.reconnectAfterRevocation === true) {
    return "does not absorb revocation as a terminal state, allowing traffic or reconnection after access is revoked."
  }
  if (!s.handlesDisconnectPause) {
    return "does not transition to a paused state when the stream disconnects."
  }
  return "does not provide a reconnect transition out of the paused state."
}

/** Verify one Effect `StreamService` definition against `effect/StreamAndQuery` using Bayleaf. */
export const verifyEffectStreamWithBayleaf = async (s: EffectStreamSpec, opts: EffectComposeOptions = {}): Promise<EffectKernelObligation> => {
  const mod = `EffectStream_${safeIdent(s.id, "stream")}`
  const source = buildStreamSource(s, mod)
  const ruleId = "screenproof/effect-kernel-stream-lifecycle"
  const result = await runKernel("effect/StreamAndQuery", mod, source, ruleId, opts)
  const property = `StreamService "${s.id}" lifecycle & terminal revocation`
  const diagnostic = result.ok ? undefined : buildDiagnostic(ruleId, s.id, `StreamService "${s.id}" ${streamFailureReason(s)}`, mapProofLevel(result))
  return { subject: s.id, kind: "stream", kernelId: "effect/StreamAndQuery", property, result, ...(diagnostic !== undefined ? { diagnostic } : {}) }
}

const buildInfiniteSource = (q: EffectQuerySpec, mod: string): string => {
  if (q.resetsPageOnKeyChange !== true) {
    return `
module ${mod} {
  import opened EffectStreamAndQuery

  function UserChangeFilter(st: InfiniteState, newFilterId: int): InfiniteState
  {
    InfiniteState(st.activeEpoch, newFilterId, st.pages, st.seenIndices)
  }

  lemma UserFilterChangeResetsAndAdvances(st: InfiniteState, newFilterId: int)
    requires ValidInfinite(st)
    ensures UserChangeFilter(st, newFilterId).activeEpoch > st.activeEpoch &&
            UserChangeFilter(st, newFilterId).pages == []
  {
  }
}
`
  }
  if (q.dedupesPages === false) {
    return `
module ${mod} {
  import opened EffectStreamAndQuery

  function UserMergePage(st: InfiniteState, p: Page): InfiniteState
  {
    if p.epoch == st.activeEpoch && p.pageIndex >= 0 then
      InfiniteState(st.activeEpoch, st.filterId, st.pages + [p], st.seenIndices + {p.pageIndex})
    else
      st
  }

  lemma UserMergeDeduplicates(st: InfiniteState, p: Page)
    requires ValidInfinite(st)
    requires p.epoch == st.activeEpoch && p.pageIndex >= 0 && p.pageIndex in st.seenIndices
    ensures ValidInfinite(UserMergePage(st, p))
  {
  }
}
`
  }
  return `
module ${mod} {
  import opened EffectStreamAndQuery

  lemma UserInfiniteSafe(st: InfiniteState, events: seq<InfiniteEvent>, p: Page, fid: int)
    requires ValidInfinite(st)
    ensures ValidInfinite(RunInfiniteTrace(st, events))
    ensures RunInfiniteTrace(st, events).activeEpoch >= st.activeEpoch
    ensures ChangeFilter(st, fid).activeEpoch == st.activeEpoch + 1
    ensures ChangeFilter(st, fid).pages == []
    ensures p.epoch != st.activeEpoch ==> MergePage(st, p) == st
  {
    InfiniteTracePreservesInvariant(st, events);
    FilterChangeResetsPages(st, fid);
    if p.epoch != st.activeEpoch {
      StaleEpochPageRejected(st, p);
    }
  }
}
`
}

const infiniteFailureReason = (q: EffectQuerySpec): string =>
  q.resetsPageOnKeyChange !== true
    ? "does not advance the filter epoch and reset cached pages on filter change, so stale pages from a previous filter can leak."
    : "does not deduplicate overlapping page indices within the active filter epoch."

/** Verify one Effect `InfiniteService` definition against `effect/StreamAndQuery` using Bayleaf. */
export const verifyEffectInfiniteWithBayleaf = async (q: EffectQuerySpec, opts: EffectComposeOptions = {}): Promise<EffectKernelObligation> => {
  const mod = `EffectInfinite_${safeIdent(q.id, "inf")}`
  const source = buildInfiniteSource(q, mod)
  const ruleId = "screenproof/effect-kernel-infinite-epoch"
  const result = await runKernel("effect/StreamAndQuery", mod, source, ruleId, opts)
  const property = `InfiniteService "${q.id}" filter-epoch monotonicity & page dedupe`
  const diagnostic = result.ok ? undefined : buildDiagnostic(ruleId, q.id, `InfiniteService "${q.id}" ${infiniteFailureReason(q)}`, mapProofLevel(result))
  return { subject: q.id, kind: "infinite", kernelId: "effect/StreamAndQuery", property, result, ...(diagnostic !== undefined ? { diagnostic } : {}) }
}

const buildCacheKeySource = (mod: string, keyIds: readonly number[]): string => {
  const rest = keyIds
    .slice(1)
    .map((kid, i) => `    else if paramIdx == ${i + 1} then ${kid}`)
    .join("\n")
  const body = keyIds.length === 0 ? "    0" : `    if paramIdx == 0 then ${keyIds[0]}${rest.length > 0 ? `\n${rest}` : ""}\n    else -1`
  return `
module ${mod} {
  import opened EffectStreamAndQuery

  function UserCacheKeyBucket(paramIdx: int): int
  {
${body}
  }

  lemma UserCacheKeyInjective(a: int, b: int)
    requires 0 <= a < ${keyIds.length} && 0 <= b < ${keyIds.length} && a != b
    ensures UserCacheKeyBucket(a) != UserCacheKeyBucket(b)
  {
  }
}
`
}

const getOrAssignBucket = (buckets: Map<string, number>, keyText: string): number => {
  const existing = buckets.get(keyText)
  if (existing !== undefined) return existing
  const id = buckets.size
  buckets.set(keyText, id)
  return id
}

const indexCacheKeySamples = (q: EffectQuerySpec): readonly number[] => {
  const uniqueParams = new Map<string, string>()
  for (const sample of q.paramSamples ?? []) {
    uniqueParams.set(stableStringify(sample), stableStringify(q.cacheKey(sample)))
  }
  const bucketIds = new Map<string, number>()
  return [...uniqueParams.values()].map((keyText) => getOrAssignBucket(bucketIds, keyText))
}

/** Verify cache-key injectivity for a `Query.Service` or `InfiniteService` with parameter samples via Bayleaf. */
export const verifyEffectQueryCacheKeyWithBayleaf = async (q: EffectQuerySpec, opts: EffectComposeOptions = {}): Promise<EffectKernelObligation | undefined> => {
  const keyIds = indexCacheKeySamples(q)
  if (keyIds.length < 2) return undefined
  const mod = `EffectCacheKey_${safeIdent(q.id, "query")}`
  const ruleId = "screenproof/effect-kernel-query-cache-key"
  const result = await runKernel("effect/StreamAndQuery", mod, buildCacheKeySource(mod, keyIds), ruleId, opts)
  const property = `QueryService "${q.id}" cache-key injectivity (${keyIds.length} distinct inputs)`
  const diagnostic = result.ok
    ? undefined
    : buildDiagnostic(ruleId, q.id, `QueryService "${q.id}" maps distinct parameter inputs to the same cache key, causing cross-query cache collisions.`, mapProofLevel(result))
  return { subject: q.id, kind: "query-cache-key", kernelId: "effect/StreamAndQuery", property, result, ...(diagnostic !== undefined ? { diagnostic } : {}) }
}

const verifyQueryObligations = async (query: EffectQuerySpec, opts: EffectComposeOptions): Promise<readonly EffectKernelObligation[]> => {
  const out: EffectKernelObligation[] = []
  const keyCheck = await verifyEffectQueryCacheKeyWithBayleaf(query, opts)
  if (keyCheck !== undefined) out.push(keyCheck)
  if (query.kind === "infinite") out.push(await verifyEffectInfiniteWithBayleaf(query, opts))
  return out
}

const collectSequential = async <T, R>(items: readonly T[], fn: (item: T) => Promise<readonly R[]>): Promise<readonly R[]> => {
  const out: R[] = []
  for (const item of items) out.push(...(await fn(item)))
  return out
}

/** Verify all commands, streams, infinite feeds, and sampled query cache keys in an `EffectUiSpec` via Bayleaf. */
export const verifyEffectSpecWithBayleaf = async (spec: EffectUiSpec, opts: EffectComposeOptions = {}): Promise<EffectBayleafReport> => {
  const cmdObs = await collectSequential(spec.commands ?? [], async (c) => [await verifyEffectCommandWithBayleaf(c, opts)])
  const streamObs = await collectSequential(spec.streams ?? [], async (s) => [await verifyEffectStreamWithBayleaf(s, opts)])
  const queryObs = await collectSequential(spec.queries ?? [], (q) => verifyQueryObligations(q, opts))
  const obligations = [...cmdObs, ...streamObs, ...queryObs]
  const diagnostics = obligations.flatMap((o) => (o.diagnostic !== undefined ? [o.diagnostic] : []))
  return { ok: diagnostics.length === 0, name: spec.name, obligations, diagnostics }
}
