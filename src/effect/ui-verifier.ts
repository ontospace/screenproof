// Effect 4.2 (effect/ui) structural verifier using DPOR exploreRaces and Statechart verification.
import type { RuleDiagnostic } from "../kernel/types"
import { computeDigest, mintEngineReceipt } from "../receipt"
import { runLifecycleModel, streamLifecycleGraph } from "./lifecycle"
import type { Statechart } from "../statechart/types"
import { exploreRaces } from "../testing/race-explorer"
import type { RaceOperation, RaceReport } from "../testing/race-explorer"
import { makeEffectDiagnostic as diag, stableStringify } from "./ui-types"
import type {
  EffectCommandSpec,
  EffectQuerySpec,
  EffectRetrySpec,
  EffectSchemaSpec,
  EffectStreamSpec,
  EffectSubscriptionSpec,
  EffectUiReport,
  EffectUiSpec,
  RetrySchedule,
} from "./ui-types"

export type {
  EffectCommandConcurrency,
  EffectCommandSpec,
  EffectLayerSpec,
  EffectQuerySpec,
  EffectRetrySpec,
  EffectSchemaSpec,
  EffectStreamSpec,
  EffectStreamState,
  EffectSubscriptionSpec,
  EffectUiReport,
  EffectUiSpec,
  RetrySchedule,
} from "./ui-types"

const DEFAULT_BACKOFF_FACTOR = 2
const DEFAULT_MAX_RACE_INTERLEAVINGS = 200

const verifyQueries = (
  queries: readonly EffectQuerySpec[],
  diagnostics: RuleDiagnostic[],
  raceReports: Record<string, RaceReport<unknown>>,
  maxInterleavings: number,
  evidence: string[]
): number => {
  let assertions = 0
  for (const q of queries) {
    const seen = new Map<string, string>()
    for (const sample of q.paramSamples ?? []) {
      try {
        const paramKey = stableStringify(sample)
        const cacheKey = stableStringify(q.cacheKey(sample))
        if (stableStringify(q.cacheKey(sample)) !== cacheKey) {
          diagnostics.push({
            ...diag("screenproof/effect-query-cache-key-collision", q.id, "The same sample produced different cache keys.", "property-checked"),
            severity: "inconclusive",
          })
          continue
        }
        assertions += 1
        evidence.push(stableStringify([q.id, paramKey, cacheKey]))
        const prev = seen.get(cacheKey)
        if (prev !== undefined && prev !== paramKey) {
          diagnostics.push(
            diag("screenproof/effect-query-cache-key-collision", q.id, `Cache key "${cacheKey}" collides for distinct params ${prev} and ${paramKey}.`, "property-checked")
          )
        } else seen.set(cacheKey, paramKey)
      } catch {
        diagnostics.push({
          ...diag("screenproof/effect-query-cache-key-collision", q.id, "The key callback or sample could not be evaluated.", "property-checked"),
          severity: "inconclusive",
        })
      }
    }
    if (q.kind !== "infinite") continue
    assertions += 1
    if (q.dedupesPages === false) {
      diagnostics.push(diag("screenproof/effect-infinite-duplicate-page", q.id, `InfiniteService "${q.id}" does not deduplicate overlapping pages.`, "static-ir-proved"))
    }
    interface PageState {
      readonly activeFilter: string
      readonly pages: readonly string[]
    }
    const resets = q.resetsPageOnKeyChange === true
    const rejects = q.rejectsStalePages ?? resets
    const race = exploreRaces<PageState>({
      init: () => ({ activeFilter: "a", pages: ["a:1"] }),
      maxInterleavings,
      invariant: (s) => !(s.activeFilter === "b" && s.pages.some((p) => p.startsWith("a:"))),
      operations: [
        { id: "filter_change", channel: "http", writes: ["filter", "pages"], apply: () => ({ activeFilter: "b", pages: resets ? ["b:1"] : ["a:1"] }) },
        {
          id: "page2_stale_resolve",
          channel: "http",
          reads: ["filter"],
          writes: ["pages"],
          apply: (s) => ({ ...s, pages: rejects && s.activeFilter === "b" ? s.pages : [...s.pages, "a:2"] }),
        },
      ],
    })
    raceReports[`query:${q.id}`] = race as RaceReport<unknown>
    if (race.status === "violated") {
      diagnostics.push(
        diag(
          "screenproof/effect-infinite-page-reset-race",
          q.id,
          `InfiniteService "${q.id}" can display stale pages from a previous filter after the filter changes.`,
          "bounded-model-checked",
          race.replayToken
        )
      )
    }
  }
  return assertions
}

const verifyStreams = (streams: readonly EffectStreamSpec[], diagnostics: RuleDiagnostic[]): number => {
  let assertions = 0
  for (const s of streams) {
    const chart: Statechart = s.customStatechart ?? {
      id: `stream:${s.id}`,
      initial: "connecting",
      nodes: [
        { id: "connecting", kind: "atomic" },
        { id: "streaming", kind: "atomic", isRecoveryTarget: true },
        ...(s.handlesDisconnectPause ? [{ id: "paused", kind: "atomic" as const }] : []),
        { id: "revoked", kind: "atomic", isTerminal: s.handlesRevocationTerminal && s.reconnectAfterRevocation !== true },
      ],
      errorStates: s.handlesDisconnectPause ? ["paused"] : [],
      transitions: [
        { id: "open", from: "connecting", to: "streaming", event: "open", kind: "normal" },
        ...(s.handlesDisconnectPause ? [{ id: "disconnect", from: "streaming", to: "paused", event: "disconnect", kind: "normal" as const }] : []),
        ...(s.handlesDisconnectPause && s.handlesReconnect ? [{ id: "reconnect", from: "paused", to: "streaming", event: "reconnect", kind: "recovery" as const }] : []),
        { id: "revoke", from: "streaming", to: "revoked", event: "revoke", kind: "normal" },
        ...(s.reconnectAfterRevocation === true ? [{ id: "bad_retry", from: "revoked", to: "connecting", event: "retry", kind: "normal" as const }] : []),
      ],
    }
    const model = streamLifecycleGraph(chart)
    const report = model === undefined ? undefined : runLifecycleModel(model)
    if (report === undefined || report.incomplete) {
      diagnostics.push({
        ...diag("screenproof/effect-stream-statechart", s.id, "The descriptor does not establish a complete stream lifecycle graph.", "model-checked"),
        severity: "inconclusive",
      })
      continue
    }
    assertions += 4
    for (const item of report.issues) diagnostics.push(diag(item.ruleId, s.id, item.message, "model-checked", item.trace.length > 0 ? item.trace.join(" → ") : undefined))
  }
  return assertions
}

const verifyCommands = (
  commands: readonly EffectCommandSpec[],
  diagnostics: RuleDiagnostic[],
  raceReports: Record<string, RaceReport<unknown>>,
  maxInterleavings: number
): number => {
  let assertions = 0
  for (const cmd of commands) {
    assertions += 1
    const handled = new Set(cmd.handledErrorTags ?? [])
    for (const tag of cmd.errorTags ?? []) {
      assertions += 1
      if (!handled.has(tag)) {
        diagnostics.push(diag("screenproof/effect-command-unhandled-error", cmd.id, `Command.Service "${cmd.id}" error tag "${tag}" is not handled.`, "static-ir-proved"))
      }
    }
    interface CmdState {
      readonly active: readonly number[]
      readonly wait: readonly number[]
      readonly committed: readonly number[]
      readonly latest: number
      readonly stale: boolean
    }
    const issue = (state: CmdState, request: number): CmdState => {
      if (cmd.concurrency === "switch") return { ...state, latest: request, active: cmd.cancelsInFlight === true ? [request] : [...state.active, request] }
      if (cmd.concurrency === "queue" && cmd.preservesOrder === true && state.active.length > 0) return { ...state, wait: [...state.wait, request] }
      if ((cmd.concurrency === "drop" || cmd.concurrency === "exhaust") && cmd.tracksActiveFlight === true && state.active.length > 0) return state
      return { ...state, active: [...state.active, request] }
    }
    const settle = (state: CmdState, request: number): CmdState => {
      if (!state.active.includes(request)) return state
      const active = state.active.filter((id) => id !== request)
      const head = state.wait[0]
      return {
        active: active.length === 0 && head !== undefined ? [head] : active,
        wait: active.length === 0 ? state.wait.slice(1) : state.wait,
        committed: [...state.committed, request],
        latest: state.latest,
        stale: state.stale || (cmd.concurrency === "switch" && request !== state.latest),
      }
    }
    const ops: readonly RaceOperation<CmdState>[] = [
      { id: "first_submit", channel: "http", writes: ["dispatch"], apply: (s) => issue(s, 1) },
      { id: "second_submit", channel: "http", writes: ["dispatch"], dependsOn: ["first_submit"], apply: (s) => issue(s, 2) },
      { id: "first_complete", channel: "http", writes: ["dispatch"], dependsOn: ["first_submit"], apply: (s) => settle(s, 1) },
      { id: "second_complete", channel: "http", writes: ["dispatch"], dependsOn: ["second_submit"], apply: (s) => settle(s, 2) },
    ]
    const invariant = (s: CmdState): boolean =>
      cmd.concurrency === "switch" ? !s.stale : cmd.concurrency === "queue" ? !(s.committed.length === 2 && s.committed[0] === 2) : s.active.length <= 1
    const race = exploreRaces<CmdState>({ init: () => ({ active: [], wait: [], committed: [], latest: 0, stale: false }), operations: ops, maxInterleavings, invariant })
    raceReports[`command:${cmd.id}`] = race as RaceReport<unknown>
    if (race.status === "violated") {
      const detail =
        cmd.concurrency === "switch"
          ? "an older in-flight request can finish after a newer request and overwrite the latest state (cancel previous request on switch)."
          : cmd.concurrency === "queue"
            ? "a second command can commit before the first command finishes (serialize execution in queue mode)."
            : "two overlapping commands can run at the same time (track active flight state to drop duplicates)."
      diagnostics.push(
        diag(
          `screenproof/effect-command-${cmd.concurrency}-race`,
          cmd.id,
          `Command.Service "${cmd.id}" (${cmd.concurrency}) has a race condition: ${detail}`,
          "bounded-model-checked",
          race.replayToken
        )
      )
    }
  }
  return assertions
}

const verifySubscriptions = (subs: readonly EffectSubscriptionSpec[], diagnostics: RuleDiagnostic[]): number => {
  let assertions = 0
  for (const sub of subs) {
    assertions += 1
    if (sub.acquiresResource && !sub.hasCleanup) {
      diagnostics.push(
        diag("screenproof/effect-subscription-leak", sub.id, `Subscription "${sub.id}" acquires a resource without returning a teardown cleanup.`, "static-ir-proved")
      )
    }
    if (sub.teardownIdempotent === false) {
      diagnostics.push(
        diag("screenproof/effect-subscription-non-idempotent", sub.id, `Subscription "${sub.id}" teardown is not idempotent across StrictMode double unmount.`, "static-ir-proved")
      )
    }
    if (sub.unsubscribesOnUnmount === false) {
      diagnostics.push(diag("screenproof/effect-subscription-dangling", sub.id, `Subscription "${sub.id}" does not unsubscribe on unmount.`, "static-ir-proved"))
    }
    if (sub.leakProbe !== undefined) {
      assertions += 1
      const leaked = sub.leakProbe()
      if (leaked > 0) {
        diagnostics.push(
          diag("screenproof/effect-subscription-live-leak", sub.id, `Subscription "${sub.id}" leaked ${leaked} active handle(s) after teardown probe.`, "runtime-monitored")
        )
      }
    }
  }
  return assertions
}

const verifyRetries = (
  retries: readonly EffectRetrySpec[],
  diagnostics: RuleDiagnostic[],
  raceReports: Record<string, RaceReport<unknown>>,
  retrySchedules: RetrySchedule[],
  maxInterleavings: number
): number => {
  let assertions = 0
  for (const r of retries) {
    assertions += 1
    if (!r.usesTestClock) {
      diagnostics.push(
        diag(
          "screenproof/effect-retry-nondeterministic-clock",
          r.id,
          `Retry policy "${r.id}" does not use Effect TestClock for deterministic backoff verification.`,
          "static-ir-proved"
        )
      )
    }
    const factor = r.backoffFactor ?? DEFAULT_BACKOFF_FACTOR
    const maxDelay = r.maxDelayMs ?? Number.POSITIVE_INFINITY
    if (
      !Number.isSafeInteger(r.maxRetries) ||
      r.maxRetries < 0 ||
      r.maxRetries > 10_000 ||
      !Number.isFinite(r.baseDelayMs) ||
      r.baseDelayMs < 0 ||
      !Number.isFinite(factor) ||
      factor <= 0 ||
      Number.isNaN(maxDelay) ||
      maxDelay < 0
    ) {
      diagnostics.push({
        ...diag("screenproof/effect-retry-nondeterministic-clock", r.id, "Retry delays or retry count are outside the supported finite schedule model.", "bounded-model-checked"),
        severity: "inconclusive",
      })
      continue
    }
    const delays: number[] = []
    let total = 0
    for (let i = 0; i < r.maxRetries; i += 1) {
      const next = Math.min(maxDelay, r.baseDelayMs * Math.pow(factor, i))
      delays.push(next)
      total += next
    }
    if (!Number.isFinite(total)) {
      diagnostics.push({
        ...diag("screenproof/effect-retry-nondeterministic-clock", r.id, "The modeled retry delays do not have a finite total.", "bounded-model-checked"),
        severity: "inconclusive",
      })
      continue
    }
    retrySchedules.push({ id: r.id, delaysMs: delays, totalDelayMs: total })

    const layers = r.layers ?? []
    if (layers.length < 2) continue
    assertions += 1
    interface LayerState {
      readonly writes: Readonly<Record<string, string>>
      readonly conflicted: boolean
    }
    const race = exploreRaces<LayerState>({
      init: () => ({ writes: {}, conflicted: false }),
      maxInterleavings,
      invariant: (s) => !s.conflicted,
      operations: layers.map((layer) => ({
        id: `layer_${layer.name}`,
        channel: "timer" as const,
        reads: layer.reads ?? [],
        writes: layer.writes ?? [],
        apply: (state) => {
          if (layer.modifiesSharedState !== true) return state
          const writes = { ...state.writes }
          let conflicted = state.conflicted
          for (const key of layer.writes ?? []) {
            conflicted ||= Object.hasOwn(writes, key) && writes[key] !== layer.name
            Object.defineProperty(writes, key, { value: layer.name, enumerable: true, configurable: true })
          }
          return { writes, conflicted }
        },
      })),
    })
    raceReports[`layer:${r.id}`] = race as RaceReport<unknown>
    if (race.status === "violated") {
      diagnostics.push(
        diag(
          "screenproof/effect-layer-merge-interleaving",
          r.id,
          `Layer.mergeAll in "${r.id}" depends on initialization order because multiple layers mutate shared state.`,
          "bounded-model-checked",
          race.replayToken
        )
      )
    }
  }
  return assertions
}

const verifySchemas = (schemas: readonly EffectSchemaSpec[], diagnostics: RuleDiagnostic[]): number => {
  let assertions = 0
  for (const s of schemas) {
    const equals = s.equals ?? ((a: unknown, b: unknown): boolean => stableStringify(a) === stableStringify(b))
    for (let i = 0; i < s.samples.length; i += 1) {
      assertions += 1
      const sample = s.samples[i]
      const decoded = s.decode(s.encode(sample))
      if (!decoded.ok) {
        diagnostics.push(
          diag("screenproof/effect-schema-roundtrip", `${s.id}[${i}]`, `Schema "${s.id}" failed to decode encoded sample #${i}: ${decoded.error}.`, "property-checked")
        )
      } else if (!equals(sample, decoded.value)) {
        diagnostics.push(diag("screenproof/effect-schema-roundtrip", `${s.id}[${i}]`, `Schema "${s.id}" round-trip mismatch on sample #${i}.`, "property-checked"))
      }
    }
    const handled = new Set(s.handledErrorTags ?? [])
    for (const tag of s.taggedErrors ?? []) {
      assertions += 1
      if (!handled.has(tag)) {
        diagnostics.push(
          diag("screenproof/effect-tagged-error-non-exhaustive", s.id, `Schema.TaggedError "${tag}" in "${s.id}" is missing an exhaustive handler.`, "static-ir-proved")
        )
      }
    }
  }
  return assertions
}

/** Verify an Effect 4.2 (`effect/ui`) specification across queries, streams, commands, subscriptions, retries, and schemas. */
export const verifyEffectUi = (spec: EffectUiSpec): EffectUiReport => {
  const diagnostics: RuleDiagnostic[] = []
  const raceReports: Record<string, RaceReport<unknown>> = {}
  const retrySchedules: RetrySchedule[] = []
  const evidence: string[] = []
  const maxInterleavings = spec.maxRaceInterleavings ?? DEFAULT_MAX_RACE_INTERLEAVINGS
  const assertions =
    verifyQueries(spec.queries ?? [], diagnostics, raceReports, maxInterleavings, evidence) +
    verifyStreams(spec.streams ?? [], diagnostics) +
    verifyCommands(spec.commands ?? [], diagnostics, raceReports, maxInterleavings) +
    verifySubscriptions(spec.subscriptions ?? [], diagnostics) +
    verifyRetries(spec.retries ?? [], diagnostics, raceReports, retrySchedules, maxInterleavings) +
    verifySchemas(spec.schemas ?? [], diagnostics)
  const explored = Object.entries(raceReports)
  const complete = explored.every(([, report]) => report.status === "ok" || report.status === "violated")
  if (!complete)
    diagnostics.push({
      ...diag("screenproof/effect-ui", spec.name, "At least one descriptor race did not complete within the exploration budget.", "bounded-model-checked"),
      severity: "inconclusive",
    })
  const ok = diagnostics.length === 0
  const receipt =
    ok && assertions > 0 && (evidence.length > 0 || explored.length > 0 || (spec.streams ?? []).some((stream) => stream.customStatechart !== undefined))
      ? mintEngineReceipt({
          ruleId: "screenproof/effect-ui",
          engine: "model-checker",
          status: "verified",
          queryDigest: computeDigest(
            JSON.stringify({
              name: spec.name,
              evidence,
              maxInterleavings,
              queries: spec.queries?.map(({ cacheKey: _cacheKey, paramSamples: _samples, ...protocol }) => protocol),
              commands: spec.commands,
              streams: spec.streams,
              retrySchedules,
              explored: explored.map(([subject, race]) => ({ subject, status: race.status, explored: race.explored })),
            })
          ),
          assertionCount: assertions,
        })
      : undefined
  return { ok, name: spec.name, diagnostics, raceReports, retrySchedules, ...(receipt !== undefined ? { receipt } : {}) }
}
