// lemmascript-exempt(test-harness): Integration tests for React, Expo, Effect 3/4.2, Exact 0.x, and bundler adapters.
import { describe, expect, test } from "bun:test"
import { nextScreenproof, viteScreenproof, withExpoScreenproof } from "../src/bundler/index"
import type { BundlerVerifyReport, VitePluginContextLike } from "../src/bundler/index"
import { createTestHostBridge, fromEffectUiComponent, verifyEffectMachine, verifyEffectUi } from "../src/effect/index"
import { EXPO_MIN_TOUCH_TARGET, createExpoAppStateAdapter, createMobileSurfaceDriver, useExpoScreenproofMachine, verifyExpoSurfaceGeometry } from "../src/expo/index"
import type { ExpoAppStateLike, ExpoAppStateStatus } from "../src/expo/index"
import { compileExactContract, createExactAdapter, createExactDriver } from "../src/exact/index"
import { bindUiMachine } from "../src/machine"
import type { UiMachineModule } from "../src/machine"
import { createReactProjectionAdapter, createReactSnapshotSource, createScreenproofProvider, tryLoadReactHooks, useScreenproofMachine } from "../src/react/index"
import type { ReactHooksLike } from "../src/react/index"
import { verifyStatechart } from "../src/statechart/verify"
import type { SurfaceGeometrySnapshot } from "../src/surface"
import { verifyEngineReceipt } from "../src/receipt"

const createCounterMachine = (): UiMachineModule<
  { readonly count: number; readonly status: string },
  { readonly type: "inc" } | { readonly type: "bg" } | { readonly type: "fg" }
> => ({
  init: () => ({ count: 0, status: "ready" }),
  update: (state, msg) => {
    if (msg.type === "inc") return { state: { ...state, count: state.count + 1 } }
    if (msg.type === "bg") return { state: { ...state, status: "paused" } }
    return { state: { ...state, status: "ready" } }
  },
  invariant: (s) => s.count >= 0,
})

const createFakeReactHooks = (): {
  readonly hooks: ReactHooksLike
  readonly runEffects: () => void
  readonly cleanupEffects: () => void
  readonly getServerCalls: () => number
} => {
  const refs: { current: unknown }[] = []
  let refIdx = 0
  const cleanups: (() => void)[] = []
  const effects: (() => void | (() => void))[] = []
  let serverCalls = 0

  const hooks: ReactHooksLike = {
    useRef: <T>(initial: T) => {
      if (refIdx >= refs.length) refs.push({ current: initial })
      const slot = refs[refIdx] as { current: T }
      refIdx += 1
      return slot
    },
    useEffect: (effect) => {
      effects.push(effect)
    },
    useSyncExternalStore: (subscribe, getSnapshot, getServerSnapshot) => {
      // Simulate React 19 StrictMode subscribe -> unsubscribe -> resubscribe cycle.
      const unsub1 = subscribe(() => undefined)
      unsub1()
      const unsub2 = subscribe(() => undefined)
      cleanups.push(unsub2)
      if (getServerSnapshot !== undefined) {
        serverCalls += 1
        void getServerSnapshot()
      }
      return getSnapshot()
    },
    createContext: <T>(defaultValue: T) => ({ Provider: Symbol("Ctx"), _currentValue: defaultValue }),
    useContext: (ctx) => ctx._currentValue as never,
    createElement: (type, props, ...children) => ({ type, props: { ...(props ?? {}), children } }),
  }

  return {
    hooks,
    runEffects: () => {
      for (const eff of effects.splice(0)) {
        const c = eff()
        if (typeof c === "function") cleanups.push(c)
      }
    },
    cleanupEffects: () => {
      for (const c of cleanups.splice(0)) c()
    },
    getServerCalls: () => serverCalls,
  }
}

describe("React adapter", () => {
  test("caches getSnapshot and getServerSnapshot across StrictMode double subscriptions", () => {
    const bound = bindUiMachine(createCounterMachine())
    const source = createReactSnapshotSource(bound, {
      selector: (s) => ({ doubled: s.count * 2 }),
      isEqual: (a, b) => a.doubled === b.doubled,
      serverState: { count: 5, status: "ssr" },
    })

    const server1 = source.getServerSnapshot()
    const server2 = source.getServerSnapshot()
    expect(server1).toBe(server2)
    expect(server1).toEqual({ doubled: 10 })

    const client1 = source.getSnapshot()
    const client2 = source.getSnapshot()
    expect(client1).toBe(client2)
    expect(client1).toEqual({ doubled: 0 })

    let notifications = 0
    const unsub1 = source.subscribe(() => {
      notifications += 1
    })
    unsub1()
    unsub1() // idempotent dispose
    expect(source.getActiveSubscriptionCount()).toBe(0)

    const unsub2 = source.subscribe(() => {
      notifications += 1
    })
    expect(source.getActiveSubscriptionCount()).toBe(1)
    source.dispatch({ type: "inc" })
    expect(notifications).toBe(1)
    expect(source.getSnapshot()).toEqual({ doubled: 2 })
    // Server snapshot stays immutable and reference-stable after client mutation.
    expect(source.getServerSnapshot()).toBe(server1)
    unsub2()
    expect(source.getActiveSubscriptionCount()).toBe(0)
  })

  test("useScreenproofMachine works with structural hooks and StrictMode without react import", async () => {
    const mod = createCounterMachine()
    const fake = createFakeReactHooks()
    const res = useScreenproofMachine(mod, { hooks: fake.hooks })
    expect(res.state).toEqual({ count: 0, status: "ready" })
    expect(res.getServerSnapshot()).toBe(res.getServerSnapshot())
    res.dispatch({ type: "inc" })
    expect(res.machine.getState().count).toBe(1)
    expect(fake.getServerCalls()).toBe(1)
    fake.cleanupEffects()

    const missing = await tryLoadReactHooks(async () => undefined)
    expect(missing).toBeUndefined()
  })

  test("ScreenproofProvider contract and React projection oracle work without react", async () => {
    const provider = createScreenproofProvider()
    expect(provider.useConfig().monitor).toBe(true)
    const rendered = provider.Provider({ value: { strictMode: true, throwOnViolation: true }, children: "child" }) as {
      props: { value: { throwOnViolation: boolean } }
    }
    expect(rendered.props.value.throwOnViolation).toBe(true)

    const adapter = createReactProjectionAdapter({
      states: {
        ready: "ready",
        empty: "empty",
        refused: "refused",
      },
      render: (state) => {
        if (state === "ready") return { type: "div", props: { children: "Items loaded" } }
        if (state === "empty") return { type: "div", props: { children: "No items found" } }
        return {
          type: "div",
          props: {
            role: "alert",
            children: ["Access denied", { type: "button", props: { children: "Request access" } }],
          },
        }
      },
    })
    expect(adapter.framework).toBe("react")
    const report = adapter.verifyProjections()
    expect(report.ok).toBe(true)
    expect((await adapter.extractStatechart()).nodes.length).toBe(3)
  })
})

describe("Expo adapter", () => {
  const createFakeAppState = (
    initial: ExpoAppStateStatus = "active"
  ): {
    readonly appState: ExpoAppStateLike
    readonly emit: (next: ExpoAppStateStatus) => void
    readonly getRemovedCount: () => number
  } => {
    let current = initial
    let removed = 0
    const listeners = new Set<(next: ExpoAppStateStatus) => void>()
    return {
      appState: {
        get currentState() {
          return current
        },
        addEventListener: (_type, listener) => {
          listeners.add(listener)
          return {
            remove: () => {
              removed += 1
              listeners.delete(listener)
            },
          }
        },
      },
      emit: (next) => {
        current = next
        for (const l of listeners) l(next)
      },
      getRemovedCount: () => removed,
    }
  }

  test("tracks AppState lifecycle and wires useExpoScreenproofMachine cleanup", () => {
    const fakeApp = createFakeAppState("active")
    const adapter = createExpoAppStateAdapter(fakeApp.appState, { now: () => 1000 })
    expect(adapter.isForeground()).toBe(true)
    fakeApp.emit("background")
    expect(adapter.isBackground()).toBe(true)
    expect(adapter.getHistory()).toEqual([{ from: "active", to: "background", timestampMs: 1000 }])
    adapter.dispose()
    expect(fakeApp.getRemovedCount()).toBe(1)

    const fakeHooks = createFakeReactHooks()
    const fakeApp2 = createFakeAppState("active")
    const hookRes = useExpoScreenproofMachine(createCounterMachine(), {
      hooks: fakeHooks.hooks,
      appState: fakeApp2.appState,
      onBackgroundMessage: { type: "bg" },
      onForegroundMessage: { type: "fg" },
    })
    fakeHooks.runEffects()
    expect(hookRes.isForeground).toBe(true)
    fakeApp2.emit("background")
    expect(hookRes.machine.getState().status).toBe("paused")
    fakeApp2.emit("active")
    expect(hookRes.machine.getState().status).toBe("ready")
    fakeHooks.cleanupEffects()
    expect(fakeApp2.getRemovedCount()).toBe(1)
  })

  test("enforces iOS 44pt, Android 48dp, SafeArea, and keyboard occlusion", () => {
    expect(EXPO_MIN_TOUCH_TARGET.ios).toBe(44)
    expect(EXPO_MIN_TOUCH_TARGET.android).toBe(48)

    const iosGood: SurfaceGeometrySnapshot = {
      platform: "ios",
      viewportWidth: 390,
      viewportHeight: 844,
      scrollWidth: 390,
      clientWidth: 390,
      safeAreaTop: 47,
      safeAreaBottom: 34,
      controls: [{ id: "ok", label: "Continue", x: 16, y: 120, width: 44, height: 44, occluded: false, disabled: false }],
    }
    const okReport = verifyExpoSurfaceGeometry(iosGood)
    expect(okReport.ok).toBe(true)
    expect(okReport.receipt).toBeDefined()
    expect(verifyEngineReceipt(okReport.receipt, "screenproof/expo-surface-geometry", ["interval"]).ok).toBe(true)

    const androidBad: SurfaceGeometrySnapshot = {
      platform: "android",
      viewportWidth: 360,
      viewportHeight: 800,
      scrollWidth: 360,
      clientWidth: 360,
      safeAreaTop: 24,
      safeAreaBottom: 24,
      keyboardHeight: 300,
      controls: [
        { id: "small", label: "Tiny", x: 8, y: 10, width: 44, height: 44, occluded: false, disabled: false },
        { id: "kbd", label: "Submit", x: 8, y: 500, width: 120, height: 48, occluded: false, disabled: false },
      ],
    }
    const badReport = verifyExpoSurfaceGeometry(androidBad)
    expect(badReport.ok).toBe(false)
    const codes = new Set(badReport.diagnostics.map((d) => d.ruleId))
    expect(codes.has("screenproof/expo-touch-target")).toBe(true)
    expect(codes.has("screenproof/expo-safe-area-top")).toBe(true)
    expect(codes.has("screenproof/expo-keyboard-occlusion")).toBe(true)
  })

  test("adapts injectable idb/Maestro MobileSurfaceDriver", async () => {
    const tapped: string[] = []
    const driver = createMobileSurfaceDriver({
      backend: "maestro",
      describeHierarchy: async () => ({
        platform: "ios",
        viewportWidth: 390,
        viewportHeight: 844,
        scrollWidth: 390,
        clientWidth: 390,
        controls: [{ id: "login_btn", label: "Login", x: 20, y: 200, width: 120, height: 48, occluded: false, disabled: false }],
      }),
      tap: async (id) => {
        tapped.push(id)
      },
    })
    expect(driver.backend).toBe("maestro")
    expect(driver.engine).toBe("native")
    expect(await driver.listControls()).toEqual(["login_btn"])
    await driver.invokeAction("login_btn")
    expect(tapped).toEqual(["login_btn"])
    expect((await driver.verifyGeometry()).ok).toBe(true)
  })
})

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
