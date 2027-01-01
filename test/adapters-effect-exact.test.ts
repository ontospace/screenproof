// Integration tests for Effect 3/4.2, Exact 0.x, and bundler adapters.
import { describe, expect, test } from "bun:test"
import { nextScreenproof, viteScreenproof, withExpoScreenproof } from "../src/bundler/index"
import type { BundlerVerifyReport, VitePluginContextLike } from "../src/bundler/index"
import { createTestHostBridge, fromEffectUiComponent, verifyEffectMachine, verifyEffectUi } from "../src/effect/index"
import { compileExactContract, createExactAdapter, createExactDriver } from "../src/exact/index"
import { verifyExactProductWithBayleaf } from "../src/frameworks/exact/compose"
import { parseGuardAnalysis } from "../src/frameworks/exact/guards"
import { verifyStatechart } from "../src/statechart/verify"
import { verifyEngineReceipt } from "../src/receipt"
import { findBayleafBinary } from "../src/verify/bayleaf"
import { createVcCache } from "../src/verify/cache"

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

describe("Exact 0.x adapter", () => {
  test("parses versioned 0.x .contract, compiles to Statechart/LinearSpec/ViewNode, and reports unmodeled directives", () => {
    const source = [
      "contract Checkout 0.2",
      "initial idle",
      "state idle [recovery]",
      "state loading",
      "state error [error]",
      "state done [terminal]",
      "transition pay: idle -> loading on click_pay [action: pay]",
      "transition ok: loading -> done on resolved",
      "transition fail: loading -> error on rejected",
      "transition retry: error -> idle on click_retry [recovery]",
      "expect action pay",
      "layout viewport 320..1440",
      "layout box cta x=16 y=120 w=200 h=48",
      "layout constraint fits: 200 <= W",
      'view idle <div id="root"><button id="pay-btn" action="pay">Pay</button></div>',
      "animate hero fade 300ms",
    ].join("\n")

    const compiled = compileExactContract(source)
    expect(compiled.ok).toBe(true)
    expect(compiled.contractVersion).toBe("0.x")
    expect(compiled.parsedVersion).toBe("0.2")
    expect(compiled.unmodeled.length).toBe(1)
    expect(compiled.unmodeled[0]?.code).toBe("unmodeled")
    expect(compiled.unmodeled[0]?.directive).toBe("animate")
    expect(verifyStatechart(compiled.statechart).ok).toBe(true)
    expect(compiled.linearSpec.logic).toBe("QF_LRA")
    expect(compiled.linearSpec.constraints.length).toBe(4)
    expect(compiled.views["idle"]?.tag).toBe("div")
    expect(compiled.views["idle"]?.children?.[0]?.actionId).toBe("pay")
  })

  test("rejects unsupported major contract versions", () => {
    const compiled = compileExactContract("contract Future 2.0\nstate a [terminal]\n")
    expect(compiled.ok).toBe(false)
    expect(compiled.diagnostics.some((d) => d.code === "unsupported-version")).toBe(true)
  })

  test("executes ExactTransport commands (tree, screenshot, tap, type, state, clock +ms, clock settle)", async () => {
    const commands: string[] = []
    const driver = createExactDriver({
      execute: async (cmd) => {
        commands.push(cmd)
        if (cmd === "tree") {
          return JSON.stringify({
            platform: "desktop",
            viewportWidth: 800,
            viewportHeight: 600,
            scrollWidth: 800,
            clientWidth: 800,
            controls: [{ id: "btn", label: "Go", x: 10, y: 10, width: 80, height: 32, occluded: false, disabled: false }],
          })
        }
        if (cmd === "state") return JSON.stringify({ step: "idle" })
        if (cmd === "screenshot") return "png:base64"
        return "ok"
      },
    })

    expect(await driver.listControls()).toEqual(["btn"])
    expect(await driver.screenshot()).toBe("png:base64")
    await driver.tap("btn")
    await driver.type("email", "user@example.com")
    expect(await driver.state()).toEqual({ step: "idle" })
    await driver.clockAdvance(250)
    await driver.clockSettle()

    expect(commands).toEqual(["tree", "screenshot", "tap btn", 'type email "user@example.com"', "state", "clock +250", "clock settle"])

    const adapter = createExactAdapter("contract Mini 0.1\nstate ok [terminal]\n", {
      execute: async () => "ok",
    })
    expect(adapter.framework).toBe("exact")
    expect(await adapter.createDriver?.()).toBeDefined()
  })

  test("keeps guard inspection tied to the declared authorization input", () => {
    expect(parseGuardAnalysis("authorized").hasAuthGuard).toBe(true)
    expect(parseGuardAnalysis("feature && authorized").hasAuthGuard).toBe(true)
    expect(parseGuardAnalysis("feature || authorized").hasAuthGuard).toBe(false)
    expect(parseGuardAnalysis("msg.isAuthorized").hasAuthGuard).toBe(false)
    expect(parseGuardAnalysis("user.hasPermission('write')").parseError).toBeDefined()
  })

  const hasNativeBayleaf = findBayleafBinary() !== undefined
  ;(hasNativeBayleaf ? test : test.skip)(
    "product composition checks authorization and the actual pending request update",
    async () => {
      const cache = createVcCache()
      const left = { name: "editor", states: ["Idle", "Loading", "Ready"], initial: "Idle", transitions: [] }
      const id = { kind: "scalar", value: "request-1" } as const
      const empty = { kind: "scalar", value: null } as const
      const command = {
        id: "fetch",
        from: "Idle",
        to: "Loading",
        event: "FETCH",
        emitsCmd: true,
        cmdKind: "SendRequest" as const,
        authorized: true,
        request: { requested: id, previous: empty, next: id },
      }
      const rightValidCmd = { name: "sidebar", states: ["Idle", "Loading", "Ready"], initial: "Idle", transitions: [command] }
      const rightUnauthCmd = { ...rightValidCmd, name: "sidebarBad", transitions: [{ ...command, authorized: false }] }
      const rightBadPhaseCmd = { ...rightValidCmd, name: "sidebarBadPhase", transitions: [{ ...command, to: "Ready", request: { ...command.request, next: empty } }] }
      const okRes = await verifyExactProductWithBayleaf(left, rightValidCmd, { backend: "native", cache })
      const unauthRes = await verifyExactProductWithBayleaf(left, rightUnauthCmd, { backend: "native", cache })
      const badPhaseRes = await verifyExactProductWithBayleaf(left, rightBadPhaseCmd, { backend: "native", cache })
      expect(okRes.result.status).toBe("proved")
      expect(okRes.result.level).toBe("smt-proved")
      expect(unauthRes.result.status).toBe("refuted")
      expect(badPhaseRes.result.status).toBe("refuted")
    },
    60_000
  )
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
