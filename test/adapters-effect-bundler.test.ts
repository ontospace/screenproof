// Integration tests for Effect 3/4.2 and bundler adapters.
import { describe, expect, test } from "bun:test"
import { nextScreenproof, viteScreenproof, withExpoScreenproof } from "../src/bundler/index"
import type { BundlerVerifyReport, VitePluginContextLike } from "../src/bundler/index"
import { createTestHostBridge, fromEffectUiComponent, verifyEffectMachine, verifyEffectUi } from "../src/effect/index"
import { verifyStatechart } from "../src/statechart/verify"
import { verifyEngineReceipt } from "../src/receipt"

describe("Effect 4.2 (effect/ui) and Effect 3 adapter", () => {
  test("verifies clean Query, Stream, Command concurrency, Subscription, Clock retry, and Schema specs", () => {
    const report = verifyEffectUi({
      name: "checkout-ui",
      queries: [
        {
          id: "items",
          kind: "query",
          cacheKey: (p) => ["items", p["orgId"]],
          paramSamples: [{ orgId: "a" }, { orgId: "b" }],
        },
        {
          id: "feed",
          kind: "infinite",
          cacheKey: (p) => ["feed", p["filter"]],
          paramSamples: [{ filter: "all" }, { filter: "open" }],
          resetsPageOnKeyChange: true,
          rejectsStalePages: true,
          dedupesPages: true,
        },
      ],
      streams: [
        {
          id: "events",
          handlesDisconnectPause: true,
          handlesReconnect: true,
          handlesRevocationTerminal: true,
          reconnectAfterRevocation: false,
        },
      ],
      commands: [
        { id: "save_queue", concurrency: "queue", preservesOrder: true, errorTags: ["NetworkError"], handledErrorTags: ["NetworkError"] },
        { id: "pay_drop", concurrency: "drop", tracksActiveFlight: true },
        { id: "sync_exhaust", concurrency: "exhaust", tracksActiveFlight: true },
        { id: "search_switch", concurrency: "switch", cancelsInFlight: true },
      ],
      subscriptions: [{ id: "ws", acquiresResource: true, hasCleanup: true, teardownIdempotent: true, leakProbe: () => 0 }],
      retries: [
        {
          id: "api_retry",
          maxRetries: 3,
          baseDelayMs: 100,
          backoffFactor: 2,
          maxDelayMs: 500,
          usesTestClock: true,
          layers: [
            { name: "auth", writes: ["token"], modifiesSharedState: false },
            { name: "cache", reads: ["token"], writes: ["cache"], modifiesSharedState: false },
          ],
        },
      ],
      schemas: [
        {
          id: "Cart",
          encode: (v) => JSON.stringify(v),
          decode: (raw) => {
            if (typeof raw !== "string") return { ok: false, error: "not string" }
            return { ok: true, value: JSON.parse(raw) as unknown }
          },
          samples: [{ id: "c1", items: [1, 2] }],
          taggedErrors: ["OutOfStock", "Expired"],
          handledErrorTags: ["OutOfStock", "Expired"],
        },
      ],
    })

    expect(report.ok).toBe(true)
    expect(report.retrySchedules).toEqual([{ id: "api_retry", delaysMs: [100, 200, 400], totalDelayMs: 700 }])
    expect(report.receipt).toBeDefined()
    expect(verifyEngineReceipt(report.receipt, "screenproof/effect-ui", ["model-checker"]).ok).toBe(true)
  })

  test("catches Command concurrency races, Stream revocation loop, cache collisions, leaks, and Schema errors", () => {
    const report = verifyEffectUi({
      name: "broken-ui",
      queries: [
        {
          id: "bad_cache",
          kind: "infinite",
          cacheKey: () => ["constant"],
          paramSamples: [{ id: 1 }, { id: 2 }],
          resetsPageOnKeyChange: false,
          dedupesPages: false,
        },
      ],
      streams: [
        {
          id: "bad_stream",
          handlesDisconnectPause: true,
          handlesReconnect: false,
          handlesRevocationTerminal: true,
          reconnectAfterRevocation: true,
        },
      ],
      commands: [
        { id: "bad_switch", concurrency: "switch", cancelsInFlight: false },
        { id: "bad_drop", concurrency: "drop", tracksActiveFlight: false },
        { id: "bad_queue", concurrency: "queue", preservesOrder: false },
        { id: "bad_exhaust", concurrency: "exhaust", tracksActiveFlight: false, errorTags: ["Timeout"] },
      ],
      subscriptions: [{ id: "leaky", acquiresResource: true, hasCleanup: false, leakProbe: () => 2 }],
      retries: [{ id: "bad_retry", maxRetries: 2, baseDelayMs: 50, usesTestClock: false }],
      schemas: [
        {
          id: "BrokenSchema",
          encode: (v) => v,
          decode: () => ({ ok: true, value: "wrong" }),
          samples: ["expected"],
          taggedErrors: ["NotFound"],
          handledErrorTags: [],
        },
      ],
    })

    expect(report.ok).toBe(false)
    const rules = new Set(report.diagnostics.map((d) => d.ruleId))
    expect(rules.has("screenproof/effect-query-cache-key-collision")).toBe(true)
    expect(rules.has("screenproof/effect-infinite-page-reset-race")).toBe(true)
    expect(rules.has("screenproof/effect-infinite-duplicate-page")).toBe(true)
    expect(rules.has("screenproof/effect-stream-revocation-not-terminal")).toBe(true)
    expect(rules.has("screenproof/effect-command-switch-race")).toBe(true)
    expect(rules.has("screenproof/effect-command-drop-race")).toBe(true)
    expect(rules.has("screenproof/effect-command-queue-race")).toBe(true)
    expect(rules.has("screenproof/effect-command-exhaust-race")).toBe(true)
    expect(rules.has("screenproof/effect-command-unhandled-error")).toBe(true)
    expect(rules.has("screenproof/effect-subscription-leak")).toBe(true)
    expect(rules.has("screenproof/effect-subscription-live-leak")).toBe(true)
    expect(rules.has("screenproof/effect-retry-nondeterministic-clock")).toBe(true)
    expect(rules.has("screenproof/effect-schema-roundtrip")).toBe(true)
    expect(rules.has("screenproof/effect-tagged-error-non-exhaustive")).toBe(true)
    expect(report.raceReports["command:bad_switch"]?.replayToken).toBeDefined()
  })

  test("clearing displayed pages does not prevent an earlier fetch from settling", () => {
    const report = verifyEffectUi({
      name: "feed",
      queries: [{ id: "clear-only", kind: "infinite", cacheKey: (p) => [p.filter], resetsPageOnKeyChange: true, rejectsStalePages: false }],
    })
    expect(report.ok).toBe(false)
    expect(report.diagnostics.find((d) => d.ruleId === "screenproof/effect-infinite-page-reset-race")?.replayToken).toBeDefined()
    expect(report.receipt).toBeUndefined()
  })

  test("verifies Effect 3/4 TaggedEnum machines, component adapter, and TestHostBridge", async () => {
    const machineReport = verifyEffectMachine({
      id: "payment",
      effectMajor: "3",
      initial: "Idle",
      stateVariants: [{ _tag: "Idle", isRecoveryTarget: true }, { _tag: "Submitting" }, { _tag: "Failed", isError: true }, { _tag: "Paid", isTerminal: true }],
      messageVariants: ["Submit", "Ok", "Fail", "Retry"],
      handledMessages: ["Submit", "Ok", "Fail", "Retry"],
      transitions: [
        { from: "Idle", on: "Submit", to: "Submitting", actionKey: "submit" },
        { from: "Submitting", on: "Ok", to: "Paid" },
        { from: "Submitting", on: "Fail", to: "Failed" },
        { from: "Failed", on: "Retry", to: "Idle", isRecovery: true, actionKey: "retry" },
      ],
      commandErrorTags: ["Declined"],
      handledCommandErrorTags: ["Declined"],
      expectedActions: ["submit", "retry"],
    })
    expect(machineReport.ok).toBe(true)

    const bridge = createTestHostBridge({
      initialState: { phase: "idle", email: "" },
      getControls: (s) => [{ id: "submit", label: s.phase, x: 0, y: 0, width: 100, height: 44, occluded: false, disabled: false }],
      onAction: (s, action) => (action === "submit" ? { ...s, phase: "submitted" } : s),
      onText: (s, _id, val) => ({ ...s, email: val }),
      onClock: (s, elapsed) => (elapsed >= 500 ? { ...s, phase: "expired" } : s),
    })
    await bridge.enterText?.("email", "a@b.com")
    await bridge.invokeAction("submit")
    expect(bridge.getState()).toEqual({ phase: "submitted", email: "a@b.com" })
    await bridge.advanceClock?.(500)
    expect(bridge.getState().phase).toBe("expired")

    const adapter = fromEffectUiComponent({
      id: "demo",
      initial: "Ready",
      states: [{ _tag: "Ready", isTerminal: true }],
      transitions: [],
      createDriver: async () => bridge,
    })
    expect(adapter.framework).toBe("effect-ui")
    expect(verifyStatechart(await adapter.extractStatechart()).ok).toBe(true)
    expect(await adapter.createDriver?.()).toBe(bridge)
  })
})

describe("Bundler build-time plugins (zero runtime overlays)", () => {
  const passReport: BundlerVerifyReport = {
    ok: true,
    checkedFiles: 2,
    errorCount: 0,
    warningCount: 0,
    messages: [],
    receipt: {
      schemaVersion: 1,
      target: "/app",
      passed: true,
      inconclusive: false,
      digest: "sp1-00000000",
      proved: [],
      trustBoundary: [],
      findings: [],
    },
  }

  test("viteScreenproof transforms no runtime code and enforces build-time verification", async () => {
    let errorCalled = ""
    const plugin = viteScreenproof({
      verify: async (files) => ({ ...passReport, checkedFiles: files.length }),
    })
    expect(plugin.apply).toBe("build")
    expect(plugin.injectsRuntimeOverlay).toBe(false)
    plugin.configResolved({ root: "/app" })
    plugin.buildStart()
    expect(plugin.transform("export const x = 1", "/app/src/App.tsx")).toBeNull()
    expect(plugin.transform("export const y = 2", "/app/node_modules/pkg/index.js")).toBeNull()
    const ctx: VitePluginContextLike = {
      error: (msg) => {
        errorCalled = msg
        throw new Error(msg)
      },
    }
    await plugin.buildEnd.call(ctx)
    expect(errorCalled).toBe("")

    const failPlugin = viteScreenproof({
      verify: () => ({ ...passReport, ok: false, errorCount: 1, messages: ["boom"] }),
    })
    await expect(failPlugin.buildEnd.call(ctx)).rejects.toThrow("boom")
    expect(errorCalled).toBe("boom")
  })

  test("nextScreenproof wraps webpack only for production builds with zero overlays", async () => {
    let registered: ((compilation: unknown) => Promise<void>) | undefined
    const wrapped = nextScreenproof({
      verify: () => passReport,
    })({ reactStrictMode: true })

    expect(wrapped.reactStrictMode).toBe(true)
    const devCfg = wrapped.webpack({ plugins: [] }, { dev: true })
    expect(devCfg.plugins?.length).toBe(0)

    const prodCfg = wrapped.webpack({ plugins: [] }, { dev: false })
    expect(prodCfg.plugins?.length).toBe(1)
    const plugin = prodCfg.plugins?.[0] as { injectsRuntimeOverlay: boolean; apply: (c: unknown) => void }
    expect(plugin.injectsRuntimeOverlay).toBe(false)
    plugin.apply({
      context: "/app",
      hooks: {
        afterCompile: {
          tapPromise: (_name: string, fn: (compilation: unknown) => Promise<void>) => {
            registered = fn
          },
        },
      },
    })
    expect(registered).toBeDefined()
    await registered?.({})
  })

  test("withExpoScreenproof preserves Expo config and runs build-time hook without overlays", async () => {
    const out = withExpoScreenproof({ name: "MyApp", extra: { env: "prod" } }, { verify: async (files) => ({ ...passReport, checkedFiles: files.length }) })
    expect(out.name).toBe("MyApp")
    expect(out.extra).toEqual({ env: "prod" })
    expect(out.screenproofBuildHook.injectsRuntimeOverlay).toBe(false)
    const report = await out.screenproofBuildHook.run(["App.tsx"])
    expect(report.ok).toBe(true)
    expect(report.checkedFiles).toBe(1)
  })
})
