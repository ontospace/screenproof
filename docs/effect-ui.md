# Effect UI

Use `@ontoapp/screenproof/effect` to check Effect 3.x TEA state machines and Effect 4.2 (`effect/ui`) components. It does not import `effect` at runtime.

The package lists `"effect": ">=3.0.0"` as an optional peer. First-class `effect/ui` checks target Effect `>= 4.2.0`.

## Check a TEA state machine

`verifyEffectMachine` checks `Data.TaggedEnum` state and message exhaustiveness, `Command` error-channel handling, and statechart reachability and recovery:

```ts
import { verifyEffectMachine } from "@ontoapp/screenproof/effect"

const report = verifyEffectMachine({
  id: "checkout",
  effectMajor: "4",
  initial: "idle",
  stateVariants: [{ _tag: "idle" }, { _tag: "submitting" }, { _tag: "done", isTerminal: true }, { _tag: "failed", isError: true }],
  messageVariants: ["Submit", "Succeeded", "Failed", "Retry"],
  handledMessages: ["Submit", "Succeeded", "Failed", "Retry"],
  commandErrorTags: ["NetworkError", "CardDeclined"],
  handledCommandErrorTags: ["NetworkError", "CardDeclined"],
  transitions: [
    { from: "idle", on: "Submit", to: "submitting", actionKey: "submit" },
    { from: "submitting", on: "Succeeded", to: "done" },
    { from: "submitting", on: "Failed", to: "failed" },
    { from: "failed", on: "Retry", to: "idle", isRecovery: true },
  ],
})

if (!report.ok) throw new Error(report.diagnostics.map((d) => d.message).join("\n"))
```

Passing runs return a `model-checked` result covering the supplied machine descriptor.

## Check `effect/ui` specs

`verifyEffectUi` checks six surfaces using race exploration and statechart model checking:

```ts
import { verifyEffectUi } from "@ontoapp/screenproof/effect"

const report = verifyEffectUi({
  name: "billing-app",
  queries: [
    {
      id: "invoices",
      kind: "infinite",
      paramSamples: [{ status: "open" }, { status: "paid" }],
      cacheKey: (p) => JSON.stringify(p),
      dedupesPages: true,
      resetsPageOnKeyChange: true,
    },
  ],
  streams: [
    {
      id: "events",
      handlesDisconnectPause: true,
      handlesReconnect: true,
      handlesRevocationTerminal: true,
    },
  ],
  commands: [
    {
      id: "refund",
      concurrency: "switch",
      cancelsInFlight: true,
      errorTags: ["NotFound"],
      handledErrorTags: ["NotFound"],
    },
  ],
})
```

What each section checks:

1. **Queries and infinite lists (`queries`).** Cache key collisions across parameter samples, duplicate page merges, and stale page-reset races after filter changes.
2. **Streams (`streams`).** Pause on disconnect, reconnect recovery, and stopping reconnect after revocation.
3. **Commands (`commands`).** Unhandled error tags and concurrency races for `"queue"`, `"switch"`, and single-flight modes.
4. **Subscriptions (`subscriptions`).** Cleanup presence, StrictMode double-mount teardown, unmount unsubscribe, and optional live `leakProbe` counts.
5. **Retries and layers (`retries`).** `TestClock` usage, exponential backoff schedules, and `Layer.mergeAll` interleaving conflicts.
6. **Schemas (`schemas`).** Encode/decode round-trips across samples and exhaustive `Schema.TaggedError` handling.

## Headless `TestHostBridge`

Use `createTestHostBridge` to test actions and clock advances without launching a browser:

```ts
import { createTestHostBridge } from "@ontoapp/screenproof/effect"

const host = createTestHostBridge({
  initialState: { count: 0 },
  getControls: (s) => [{ id: "inc", label: `Count ${s.count}`, x: 16, y: 16, width: 120, height: 40 }],
  onAction: (s, action) => (action === "inc" ? { count: s.count + 1 } : s),
})

await host.invokeAction("inc")
await host.advanceClock?.(250)
```

To convert an `EffectUiComponentDescriptor` into a `UiFrameworkAdapter`, call `fromEffectUiComponent(component)`.

See [Proof levels](./proof-levels.md) and [Browser oracle](./browser-oracle.md).
