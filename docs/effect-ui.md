# Effect UI

`@ontoapp/screenproof/effect` verifies Effect 3.x TEA state machines and Effect 4.2 (`effect/ui`) applications without adding a hard runtime import from `effect`.

The package declares optional peer `"effect": ">=3.0.0"`. First-class `effect/ui` verification targets Effect `>= 4.2.0`.

## Verify TEA machines (`verifyEffectMachine`)

`verifyEffectMachine` audits `Data.TaggedEnum` state and message exhaustiveness, `Command` error-channel handling, and full Harel statechart properties. It emits a `model-checked` `EngineReceipt` when all checks pass.

```ts
import { verifyEffectMachine } from "@ontoapp/screenproof/effect"

const report = verifyEffectMachine({
  id: "checkout",
  effectMajor: "4",
  initial: "idle",
  stateVariants: [
    { _tag: "idle" },
    { _tag: "submitting" },
    { _tag: "done", isTerminal: true },
    { _tag: "failed", isError: true },
  ],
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

## Verify Effect 4.2 `effect/ui` (`verifyEffectUi`)

`verifyEffectUi` checks six `effect/ui` surfaces using DPOR `exploreRaces` and statechart model checking:

1. **Queries and infinite lists (`queries`).** Detects cache key collisions across parameter samples, duplicate page merges, and stale page-reset races after filter changes.
2. **Streams (`streams`).** Verifies pause on disconnect, reconnect recovery, and terminal revocation (no reconnect after revocation).
3. **Commands (`commands`).** Checks unhandled error tags and concurrency races for `"queue"`, `"switch"`, and single-flight modes.
4. **Subscriptions (`subscriptions`).** Checks cleanup presence, StrictMode idempotent teardown, unmount unsubscription, and optional live `leakProbe` counts.
5. **Retries and layers (`retries`).** Verifies `TestClock` usage, computes exact exponential backoff schedules, and checks `Layer.mergeAll` interleaving conflicts.
6. **Schemas (`schemas`).** Runs encode/decode round-trips across samples and checks exhaustive `Schema.TaggedError` handling.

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

## Convert descriptors (`fromEffectUiComponent`)

Convert an `EffectUiComponentDescriptor` into a universal `UiFrameworkAdapter` with `fromEffectUiComponent(component)`.

## Headless `TestHostBridge`

`createTestHostBridge` builds a deterministic headless `SurfaceDriver` for running statechart crawls and action tests without launching a browser:

```ts
import { createTestHostBridge } from "@ontoapp/screenproof/effect"

const host = createTestHostBridge({
  initialState: { count: 0 },
  getControls: (s) => [
    { id: "inc", label: `Count ${s.count}`, x: 16, y: 16, width: 120, height: 40 },
  ],
  onAction: (s, action) => (action === "inc" ? { count: s.count + 1 } : s),
})

await host.invokeAction("inc")
await host.advanceClock?.(250)
```

See [Proof levels](./proof-levels.md) and [Browser oracle](./browser-oracle.md).
