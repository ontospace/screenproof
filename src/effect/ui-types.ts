// lemmascript-exempt(io-adapter): Structural Effect 4.2 (effect/ui) query/stream/command/subscription/retry/schema verifier types and helpers.
import type { RuleDiagnostic } from "../kernel/types"
import type { EngineReceipt } from "../receipt"
import type { Statechart } from "../statechart/types"
import type { RaceReport } from "../testing/race-explorer"

/** Structural specification for `Query.Service` or `Query.InfiniteService`. */
export interface EffectQuerySpec {
  readonly id: string
  readonly kind: "query" | "infinite"
  readonly cacheKey: (params: Readonly<Record<string, unknown>>) => readonly unknown[]
  readonly paramSamples?: readonly Readonly<Record<string, unknown>>[]
  readonly resetsPageOnKeyChange?: boolean
  readonly dedupesPages?: boolean
}

/** Structural lifecycle state for `Query.StreamService`. */
export type EffectStreamState = "connecting" | "streaming" | "paused" | "reconnecting" | "revoked" | "error"

/** Structural specification for `Query.StreamService`. */
export interface EffectStreamSpec {
  readonly id: string
  readonly handlesDisconnectPause: boolean
  readonly handlesReconnect: boolean
  readonly handlesRevocationTerminal: boolean
  readonly reconnectAfterRevocation?: boolean
  readonly customStatechart?: Statechart
}

/** Concurrency strategy supported by Effect 4.2 `Command.Service`. */
export type EffectCommandConcurrency = "queue" | "drop" | "exhaust" | "switch"

/** Structural specification for `Command.Service`. */
export interface EffectCommandSpec {
  readonly id: string
  readonly concurrency: EffectCommandConcurrency
  readonly preservesOrder?: boolean
  readonly tracksActiveFlight?: boolean
  readonly cancelsInFlight?: boolean
  readonly errorTags?: readonly string[]
  readonly handledErrorTags?: readonly string[]
}

/** Structural specification for `Subscription.make` teardown checks. */
export interface EffectSubscriptionSpec {
  readonly id: string
  readonly acquiresResource: boolean
  readonly hasCleanup: boolean
  readonly teardownIdempotent?: boolean
  readonly unsubscribesOnUnmount?: boolean
  readonly leakProbe?: () => number
}

/** Structural layer entry for `Layer.mergeAll` interleaving checks. */
export interface EffectLayerSpec {
  readonly name: string
  readonly reads?: readonly string[]
  readonly writes?: readonly string[]
  readonly modifiesSharedState?: boolean
}

/** Structural specification for `Clock`-deterministic retry/backoff recovery. */
export interface EffectRetrySpec {
  readonly id: string
  readonly maxRetries: number
  readonly baseDelayMs: number
  readonly backoffFactor?: number
  readonly maxDelayMs?: number
  readonly usesTestClock: boolean
  readonly layers?: readonly EffectLayerSpec[]
}

/** Structural `Schema` round-trip verification spec. */
export interface EffectSchemaSpec {
  readonly id: string
  readonly encode: (value: unknown) => unknown
  readonly decode: (encoded: unknown) => { readonly ok: true; readonly value: unknown } | { readonly ok: false; readonly error: string }
  readonly samples: readonly unknown[]
  readonly equals?: (a: unknown, b: unknown) => boolean
  readonly taggedErrors?: readonly string[]
  readonly handledErrorTags?: readonly string[]
}

/** Complete input spec for `verifyEffectUi`. */
export interface EffectUiSpec {
  readonly name: string
  readonly queries?: readonly EffectQuerySpec[]
  readonly streams?: readonly EffectStreamSpec[]
  readonly commands?: readonly EffectCommandSpec[]
  readonly subscriptions?: readonly EffectSubscriptionSpec[]
  readonly retries?: readonly EffectRetrySpec[]
  readonly schemas?: readonly EffectSchemaSpec[]
  readonly maxRaceInterleavings?: number
}

/** One deterministic retry delay schedule computed for an `EffectRetrySpec`. */
export interface RetrySchedule {
  readonly id: string
  readonly delaysMs: readonly number[]
  readonly totalDelayMs: number
}

/** Detailed verification report returned by `verifyEffectUi`. */
export interface EffectUiReport {
  readonly ok: boolean
  readonly name: string
  readonly diagnostics: readonly RuleDiagnostic[]
  readonly raceReports: Readonly<Record<string, RaceReport<unknown>>>
  readonly retrySchedules: readonly RetrySchedule[]
  readonly receipt?: EngineReceipt
}

export const makeEffectDiagnostic = (ruleId: string, location: string, message: string, proofLevel: RuleDiagnostic["proofLevel"], replayToken?: string): RuleDiagnostic => ({
  ruleId,
  severity: "error",
  location,
  message,
  proofLevel,
  ...(replayToken !== undefined ? { replayToken } : {}),
})

export const stableStringify = (value: unknown): string => {
  if (value === null || typeof value !== "object") return JSON.stringify(value)
  if (Array.isArray(value)) return `[${value.map(stableStringify).join(",")}]`
  const entries = Object.entries(value as Record<string, unknown>).sort(([a], [b]) => a.localeCompare(b))
  return `{${entries.map(([k, v]) => `${JSON.stringify(k)}:${stableStringify(v)}`).join(",")}}`
}
