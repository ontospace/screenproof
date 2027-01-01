// Lowers Effect Command.Service, StreamService, InfiniteService, and QueryService specs into Dafny modules verified against verified Effect framework kernels via Bayleaf.
import type { EffectCommandConcurrency, EffectCommandSpec, EffectQuerySpec, EffectUiReport, EffectUiSpec } from "../../effect/ui-types"
import type { RuleDiagnostic } from "../../kernel/types"
import type { ComposeKernelResult, KernelId } from "../../verify/kernel-compose"
import { mapComposeProofLevel, runFrameworkKernel, type FrameworkComposeOptions } from "../compose-helpers"
import {
  buildEffectCacheKeySource,
  buildEffectDimCoverageSource,
  buildEffectInfiniteSource,
  buildEffectStreamSource,
  effectStreamFailureReason,
  indexEffectCacheKeySamples,
  safeEffectIdent,
  type EffectQueryInput,
  type EffectStreamInput,
} from "./lower"

export type { EffectQueryInput, EffectStreamInput }

export type EffectComposeOptions = FrameworkComposeOptions

export interface EffectCommandInput extends EffectCommandSpec {
  readonly actions?: readonly string[]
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

const buildDiagnostic = (ruleId: string, location: string, message: string, proofLevel: RuleDiagnostic["proofLevel"]): RuleDiagnostic => ({
  ruleId,
  severity: "error",
  location,
  message,
  proofLevel,
})

const lowerErrorTags = (cmd: EffectCommandInput): { decl: string; ensures: string } => {
  const tags = [...new Set(cmd.errorTags ?? [])].slice(0, 12)
  if (tags.length === 0) return { decl: "", ensures: "" }
  const handled = new Set(cmd.handledErrorTags ?? [])
  const syms = tags.map((t, i) => ({ raw: t, sym: `ET_${safeEffectIdent(t, `e${i}`)}` }))
  const cases = syms.map(({ raw, sym }) => `    case ${sym} => ${handled.has(raw)}`).join("\n")
  return {
    decl: `  datatype UserErrorTag = ${syms.map((s) => s.sym).join(" | ")}\n  predicate ErrorHandled(t: UserErrorTag)\n  {\n    match t {\n${cases}\n    }\n  }`,
    ensures: "\n    ensures forall t: UserErrorTag :: ErrorHandled(t)",
  }
}

const lowerCmdActions = (cmd: EffectCommandInput): string => {
  const actions = [...new Set(cmd.actions ?? ["execute"])].slice(0, 10)
  return `  datatype UserCmdAction = ${actions.map((a, i) => `CA_${safeEffectIdent(a, `a${i}`)}`).join(" | ")}`
}

const buildCommandSwitchBody = (cmd: EffectCommandInput): string => {
  const cancels = cmd.cancelsInFlight !== false
  const startFn = cancels
    ? `  function UserStart(s: CommandState, value: int): CommandState\n    requires ValidSwitchState(s)\n  { StartSwitch(s, value) }`
    : `  function UserStart(s: CommandState, value: int): CommandState\n    requires ValidSwitchState(s)\n  {\n    var f := Flight(s.nextSeq, s.nextSeq, value);\n    CommandState(Switch, s.nextSeq + 1, [f] + s.active, [], s.committed, s.canceledIds, s.lastCommittedSeq)\n  }`
  const err = lowerErrorTags(cmd)
  return `${lowerCmdActions(cmd)}
${err.decl}
${startFn}
  function UserComplete(s: CommandState, flightId: int): CommandState
    requires ValidSwitchState(s)
  { CompleteSwitch(s, flightId) }
  lemma UserSwitchPreservesSafety(events: seq<SwitchEvent>, v1: int, v2: int)
    ensures ValidSwitchState(RunSwitchTrace(InitCommand(Switch), events))
    ensures |RunSwitchTrace(InitCommand(Switch), events).active| <= 1
    ensures var s1 := UserStart(InitCommand(Switch), v1);
            var s2 := UserStart(s1, v2);
            |s2.active| <= 1 && s2.active[0].seqNum == 1 && 0 in s2.canceledIds && UserComplete(s2, 0).lastCommittedSeq == -1${err.ensures}
  {
    SwitchTracePreservesInvariant(events);
    var s0 := InitCommand(Switch);
    var s1 := UserStart(s0, v1);
    SwitchStartCancelsPriorFlights(s0, v1);
    assert s1.active == [Flight(0, 0, v1)];
    var s2 := UserStart(s1, v2);
    SwitchStartCancelsPriorFlights(s1, v2);
    assert s1.active[0].id in s2.canceledIds;
    SwitchNoStaleOverwrite(s2, 0);
  }`
}

const buildCommandQueueBody = (cmd: EffectCommandInput): string => {
  const fifo = cmd.preservesOrder !== false
  const enqueueFn = fifo
    ? `  function UserEnqueue(s: CommandState, value: int): CommandState\n    requires ValidQueueState(s)\n  { EnqueueCmd(s, value) }`
    : `  function UserEnqueue(s: CommandState, value: int): CommandState
    requires ValidQueueState(s)
  {
    var f := Flight(s.nextSeq, s.nextSeq, value);
    if |s.active| == 0 then CommandState(Queue, s.nextSeq + 1, [f], [], s.committed, s.canceledIds, s.lastCommittedSeq)
    else CommandState(Queue, s.nextSeq + 1, s.active, [f] + s.waitQueue, s.committed, s.canceledIds, s.lastCommittedSeq)
  }`
  const err = lowerErrorTags(cmd)
  return `${lowerCmdActions(cmd)}
${err.decl}
${enqueueFn}
  function UserCompleteHead(s: CommandState): CommandState
    requires ValidQueueState(s)
  { CompleteQueueHead(s) }
  lemma UserQueuePreservesFifo(events: seq<QueueEvent>)
    ensures ValidQueueState(RunQueueTrace(InitCommand(Queue), events))
    ensures StrictlyIncreasingSeq(RunQueueTrace(InitCommand(Queue), events).committed)
    ensures |RunQueueTrace(InitCommand(Queue), events).active| <= 1${err.ensures}
  { QueueTracePreservesInvariant(events); }
  lemma UserQueueThreeStepFifo(v1: int, v2: int, v3: int)
    ensures var s1 := UserEnqueue(InitCommand(Queue), v1);
            var s2 := UserEnqueue(s1, v2);
            var s3 := UserEnqueue(s2, v3);
            |s3.waitQueue| == 2 && StrictlyIncreasingSeq(s3.waitQueue)
  {
    var s1 := UserEnqueue(InitCommand(Queue), v1);
    var s2 := UserEnqueue(s1, v2);
    var s3 := UserEnqueue(s2, v3);
    assert s1.active == [Flight(0, 0, v1)] && s1.waitQueue == [];
    assert s2.active == [Flight(0, 0, v1)] && s2.waitQueue == [Flight(1, 1, v2)];
  }`
}

const buildCommandDropBody = (cmd: EffectCommandInput): string => {
  const tracks = cmd.tracksActiveFlight !== false
  const startFn = tracks
    ? `  function UserStart(s: CommandState, value: int): CommandState\n    requires ValidDropState(s)\n  { StartDrop(s, value) }`
    : `  function UserStart(s: CommandState, value: int): CommandState\n    requires ValidDropState(s)\n  {\n    var f := Flight(s.nextSeq, s.nextSeq, value);\n    CommandState(Drop, s.nextSeq + 1, s.active + [f], [], s.committed, s.canceledIds, s.lastCommittedSeq)\n  }`
  const err = lowerErrorTags(cmd)
  return `${lowerCmdActions(cmd)}
${err.decl}
${startFn}
  lemma UserDropBoundsConcurrency(events: seq<DropEvent>, v1: int, v2: int)
    ensures ValidDropState(RunDropTrace(InitCommand(Drop), events))
    ensures |RunDropTrace(InitCommand(Drop), events).active| <= 1
    ensures |UserStart(UserStart(InitCommand(Drop), v1), v2).active| <= 1
    ensures UserStart(UserStart(InitCommand(Drop), v1), v2) == UserStart(InitCommand(Drop), v1)${err.ensures}
  { DropTracePreservesInvariant(events); DropIgnoresWhileActive(StartDrop(InitCommand(Drop), v1), v2); }`
}

const buildCommandSource = (cmd: EffectCommandInput, mod: string): string => {
  const body = cmd.concurrency === "switch" ? buildCommandSwitchBody(cmd) : cmd.concurrency === "queue" ? buildCommandQueueBody(cmd) : buildCommandDropBody(cmd)
  return `module ${mod} {\n  import opened EffectCommandConcurrency\n${body}\n}`
}

const COMMAND_FAILURE_TEXT: Readonly<Record<EffectCommandConcurrency, string>> = {
  switch: "does not cancel an older in-flight request when a newer one starts, so stale results can overwrite the latest state.",
  queue: "does not preserve FIFO execution order, so a later command can commit before an earlier one.",
  drop: "does not track the active in-flight command, so overlapping executions can run concurrently.",
  exhaust: "does not track the active in-flight command, so overlapping executions can run concurrently.",
}

const commandFailureMessage = (cmd: EffectCommandInput): string => {
  const tags = cmd.errorTags ?? []
  const handled = new Set(cmd.handledErrorTags ?? [])
  const unhandled = tags.filter((t) => !handled.has(t))
  if (unhandled.length > 0 && cmd.cancelsInFlight !== false && cmd.preservesOrder !== false && cmd.tracksActiveFlight !== false) {
    return `Command.Service "${cmd.id}" (${cmd.concurrency}) leaves error tag(s) unhandled: ${unhandled.join(", ")}.`
  }
  return `Command.Service "${cmd.id}" (${cmd.concurrency}) ${COMMAND_FAILURE_TEXT[cmd.concurrency]}`
}

/** Verify one Effect `Command.Service` definition against `effect/CommandConcurrency` using Bayleaf. */
export const verifyEffectCommandWithBayleaf = async (cmd: EffectCommandInput, opts: EffectComposeOptions = {}): Promise<EffectKernelObligation> => {
  const mod = `EffectCmd_${safeEffectIdent(cmd.id, "cmd")}`
  const ruleId = `screenproof/effect-kernel-command-${cmd.concurrency}`
  const result = await runFrameworkKernel("effect/CommandConcurrency", mod, buildCommandSource(cmd, mod), ruleId, opts)
  const property = `Command.Service "${cmd.id}" (${cmd.concurrency}) concurrency invariant`
  const diagnostic = result.ok ? undefined : buildDiagnostic(ruleId, cmd.id, commandFailureMessage(cmd), mapComposeProofLevel(result))
  return { subject: cmd.id, kind: "command", kernelId: "effect/CommandConcurrency", property, result, ...(diagnostic !== undefined ? { diagnostic } : {}) }
}

/** Verify one Effect `StreamService` definition against `effect/StreamAndQuery` using Bayleaf. */
export const verifyEffectStreamWithBayleaf = async (s: EffectStreamInput, opts: EffectComposeOptions = {}): Promise<EffectKernelObligation> => {
  const mod = `EffectStream_${safeEffectIdent(s.id, "stream")}`
  const ruleId = "screenproof/effect-kernel-stream-lifecycle"
  const result = await runFrameworkKernel("effect/StreamAndQuery", mod, buildEffectStreamSource(s, mod), ruleId, opts)
  const property = `StreamService "${s.id}" lifecycle & terminal revocation`
  const diagnostic = result.ok ? undefined : buildDiagnostic(ruleId, s.id, `StreamService "${s.id}" ${effectStreamFailureReason(s)}`, mapComposeProofLevel(result))
  return { subject: s.id, kind: "stream", kernelId: "effect/StreamAndQuery", property, result, ...(diagnostic !== undefined ? { diagnostic } : {}) }
}

const infiniteFailureReason = (q: EffectQuerySpec): string =>
  q.resetsPageOnKeyChange !== true
    ? "does not advance the filter epoch and reset cached pages on filter change, so stale pages from a previous filter can leak."
    : "does not deduplicate overlapping page indices within the active filter epoch."

/** Verify one Effect `InfiniteService` definition against `effect/StreamAndQuery` using Bayleaf. */
export const verifyEffectInfiniteWithBayleaf = async (q: EffectQueryInput, opts: EffectComposeOptions = {}): Promise<EffectKernelObligation> => {
  const mod = `EffectInfinite_${safeEffectIdent(q.id, "inf")}`
  const ruleId = "screenproof/effect-kernel-infinite-epoch"
  const result = await runFrameworkKernel("effect/StreamAndQuery", mod, buildEffectInfiniteSource(q, mod), ruleId, opts)
  const property = `InfiniteService "${q.id}" filter-epoch monotonicity & page dedupe`
  const diagnostic = result.ok ? undefined : buildDiagnostic(ruleId, q.id, `InfiniteService "${q.id}" ${infiniteFailureReason(q)}`, mapComposeProofLevel(result))
  return { subject: q.id, kind: "infinite", kernelId: "effect/StreamAndQuery", property, result, ...(diagnostic !== undefined ? { diagnostic } : {}) }
}

/** Verify cache-key injectivity for a `Query.Service` or `InfiniteService` with parameter samples or key dimensions via Bayleaf. */
export const verifyEffectQueryCacheKeyWithBayleaf = async (q: EffectQueryInput, opts: EffectComposeOptions = {}): Promise<EffectKernelObligation | undefined> => {
  const indexed = indexEffectCacheKeySamples(q)
  const useDimCheck = indexed.keyIds.length < 2 && (q.paramDimensions?.length ?? 0) > 0 && q.keyDimensions !== undefined
  if (indexed.keyIds.length < 2 && !useDimCheck) return undefined
  const mod = `EffectCacheKey_${safeEffectIdent(q.id, "query")}`
  const ruleId = "screenproof/effect-kernel-query-cache-key"
  const source = useDimCheck ? buildEffectDimCoverageSource(mod, q) : buildEffectCacheKeySource(mod, indexed)
  const result = await runFrameworkKernel("effect/StreamAndQuery", mod, source, ruleId, opts)
  const property = useDimCheck
    ? `QueryService "${q.id}" cache-key dimension coverage (${q.paramDimensions?.length ?? 0} dims)`
    : `QueryService "${q.id}" cache-key injectivity (${indexed.keyIds.length} distinct inputs)`
  const diagnostic = result.ok
    ? undefined
    : buildDiagnostic(
        ruleId,
        q.id,
        `QueryService "${q.id}" maps distinct parameter inputs to the same cache key, causing cross-query or cross-tenant cache collisions.`,
        mapComposeProofLevel(result)
      )
  return { subject: q.id, kind: "query-cache-key", kernelId: "effect/StreamAndQuery", property, result, ...(diagnostic !== undefined ? { diagnostic } : {}) }
}

const verifyQueryObligations = async (query: EffectQueryInput, opts: EffectComposeOptions): Promise<readonly EffectKernelObligation[]> => {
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
