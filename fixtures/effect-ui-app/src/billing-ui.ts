// Effect >= 4.2.0 / effect/ui structural service descriptors modeled on @ontoapp/effect.
// Self-contained: no external npm install required inside this fixture.

export interface InvoiceRecord {
  readonly id: string
  readonly orgId: string
  readonly totalCents: number
  readonly status: "draft" | "open" | "paid"
}

export class NetworkError {
  readonly _tag = "NetworkError"
  constructor(readonly message: string) {}
}

export class ValidationError {
  readonly _tag = "ValidationError"
  constructor(readonly field: string) {}
}

export class StreamRevokedError {
  readonly _tag = "StreamRevokedError"
  constructor(readonly reason: string) {}
}

export type InvoiceError = NetworkError | ValidationError | StreamRevokedError

/** Models Effect 4.2 `Schema` round-trip encoding/decoding for InvoiceRecord. */
export const InvoiceSchema = {
  id: "InvoiceRecord",
  encode: (value: unknown): string => JSON.stringify(value),
  decode: (encoded: unknown): { readonly ok: true; readonly value: unknown } | { readonly ok: false; readonly error: string } => {
    if (typeof encoded !== "string") return { ok: false, error: "Expected JSON string" }
    try {
      const parsed = JSON.parse(encoded) as Partial<InvoiceRecord>
      if (typeof parsed.id !== "string" || typeof parsed.orgId !== "string" || typeof parsed.totalCents !== "number") {
        return { ok: false, error: "Invalid InvoiceRecord fields" }
      }
      if (parsed.status !== "draft" && parsed.status !== "open" && parsed.status !== "paid") {
        return { ok: false, error: "Invalid InvoiceRecord status" }
      }
      return { ok: true, value: parsed }
    } catch {
      return { ok: false, error: "Malformed JSON" }
    }
  },
  samples: [
    { id: "inv_1", orgId: "org_a", totalCents: 12500, status: "open" as const },
    { id: "inv_2", orgId: "org_b", totalCents: 0, status: "draft" as const },
  ],
  taggedErrors: ["NetworkError", "ValidationError", "StreamRevokedError"] as const,
}

/** Models Effect 4.2 `Query.Service`, `Query.InfiniteService`, `Query.StreamService`,
 *  `Command.Service` (`queue`/`drop`/`exhaust`/`switch`), `Subscription.make`,
 *  `Clock` retry/backoff, `Layer.mergeAll`, and `Schema.TaggedError` for a clean app. */
export const cleanEffectUiSpec = {
  name: "onto-billing-effect-ui",
  queries: [
    {
      id: "Query.Service/InvoiceById",
      kind: "query" as const,
      cacheKey: (params: Readonly<Record<string, unknown>>) => ["invoice", params["orgId"], params["invoiceId"]],
      paramSamples: [
        { orgId: "org_a", invoiceId: "inv_1" },
        { orgId: "org_b", invoiceId: "inv_1" },
        { orgId: "org_a", invoiceId: "inv_2" },
      ],
    },
    {
      id: "Query.InfiniteService/InvoiceFeed",
      kind: "infinite" as const,
      cacheKey: (params: Readonly<Record<string, unknown>>) => ["invoiceFeed", params["orgId"], params["status"]],
      paramSamples: [
        { orgId: "org_a", status: "open" },
        { orgId: "org_a", status: "paid" },
      ],
      resetsPageOnKeyChange: true,
      dedupesPages: true,
    },
  ],
  streams: [
    {
      id: "Query.StreamService/InvoiceEvents",
      handlesDisconnectPause: true,
      handlesReconnect: true,
      handlesRevocationTerminal: true,
      reconnectAfterRevocation: false,
    },
  ],
  commands: [
    {
      id: "Command.Service/AppendLineItem",
      concurrency: "queue" as const,
      preservesOrder: true,
      errorTags: ["ValidationError", "NetworkError"],
      handledErrorTags: ["ValidationError", "NetworkError"],
    },
    {
      id: "Command.Service/SubmitPayment",
      concurrency: "drop" as const,
      tracksActiveFlight: true,
      errorTags: ["NetworkError"],
      handledErrorTags: ["NetworkError"],
    },
    {
      id: "Command.Service/SyncLedger",
      concurrency: "exhaust" as const,
      tracksActiveFlight: true,
    },
    {
      id: "Command.Service/SearchInvoices",
      concurrency: "switch" as const,
      cancelsInFlight: true,
    },
  ],
  subscriptions: [
    {
      id: "Subscription.make/WebSocketFeed",
      acquiresResource: true,
      hasCleanup: true,
      teardownIdempotent: true,
      unsubscribesOnUnmount: true,
      leakProbe: () => 0,
    },
  ],
  retries: [
    {
      id: "Clock/ExponentialRetry",
      maxRetries: 4,
      baseDelayMs: 100,
      backoffFactor: 2,
      maxDelayMs: 500,
      usesTestClock: true,
      layers: [
        { name: "AuthLayer", writes: ["session"], modifiesSharedState: false },
        { name: "QueryCacheLayer", reads: ["session"], writes: ["cache"], modifiesSharedState: false },
      ],
    },
  ],
  schemas: [
    {
      ...InvoiceSchema,
      handledErrorTags: ["NetworkError", "ValidationError", "StreamRevokedError"],
    },
  ],
}

/** Planted-bug Effect 4.2 `effect/ui` spec covering cache collision, infinite page reset race,
 *  revoked stream reconnect loop, all 4 command concurrency races, subscription leak,
 *  nondeterministic retry clock, layer merge conflict, and broken Schema / TaggedError. */
export const buggyEffectUiSpec = {
  name: "onto-billing-effect-ui-buggy",
  queries: [
    {
      id: "Query.InfiniteService/LeakyFeed",
      kind: "infinite" as const,
      cacheKey: () => ["invoices"],
      paramSamples: [
        { orgId: "org_a", status: "open" },
        { orgId: "org_b", status: "paid" },
      ],
      resetsPageOnKeyChange: false,
      dedupesPages: false,
    },
  ],
  streams: [
    {
      id: "Query.StreamService/ZombieStream",
      handlesDisconnectPause: false,
      handlesReconnect: false,
      handlesRevocationTerminal: true,
      reconnectAfterRevocation: true,
    },
  ],
  commands: [
    { id: "Command.Service/UnorderedQueue", concurrency: "queue" as const, preservesOrder: false },
    { id: "Command.Service/DoubleDrop", concurrency: "drop" as const, tracksActiveFlight: false },
    { id: "Command.Service/DoubleExhaust", concurrency: "exhaust" as const, tracksActiveFlight: false, errorTags: ["NetworkError"] },
    { id: "Command.Service/StaleSwitch", concurrency: "switch" as const, cancelsInFlight: false },
  ],
  subscriptions: [
    {
      id: "Subscription.make/LeakySocket",
      acquiresResource: true,
      hasCleanup: false,
      teardownIdempotent: false,
      unsubscribesOnUnmount: false,
      leakProbe: () => 3,
    },
  ],
  retries: [
    {
      id: "Clock/RealTimeRetry",
      maxRetries: 3,
      baseDelayMs: 100,
      usesTestClock: false,
      layers: [
        { name: "MutatingAuthLayer", writes: ["global"], modifiesSharedState: true },
        { name: "MutatingCacheLayer", writes: ["global"], modifiesSharedState: true },
      ],
    },
  ],
  schemas: [
    {
      id: "BrokenInvoiceSchema",
      encode: (v: unknown) => v,
      decode: () => ({ ok: true as const, value: { corrupted: true } }),
      samples: [{ id: "inv_1", totalCents: 100 }],
      taggedErrors: ["StreamRevokedError"],
      handledErrorTags: [],
    },
  ],
}

export const cleanEffectMachineSpec = {
  id: "InvoiceCheckout",
  effectMajor: "4" as const,
  initial: "Idle",
  stateVariants: [{ _tag: "Idle", isRecoveryTarget: true }, { _tag: "Submitting" }, { _tag: "Error", isError: true }, { _tag: "Paid", isTerminal: true }],
  messageVariants: ["Submit", "Succeeded", "Failed", "Retry"],
  handledMessages: ["Submit", "Succeeded", "Failed", "Retry"],
  transitions: [
    { from: "Idle", on: "Submit", to: "Submitting", actionKey: "submit" },
    { from: "Submitting", on: "Succeeded", to: "Paid" },
    { from: "Submitting", on: "Failed", to: "Error" },
    { from: "Error", on: "Retry", to: "Idle", isRecovery: true, actionKey: "retry" },
  ],
  commandErrorTags: ["NetworkError", "ValidationError"],
  handledCommandErrorTags: ["NetworkError", "ValidationError"],
  expectedActions: ["submit", "retry"],
}
