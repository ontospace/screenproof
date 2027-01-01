// Integration tests for React and Expo adapters.
import { describe, expect, test } from "bun:test"
import { EXPO_MIN_TOUCH_TARGET, createExpoAppStateAdapter, createMobileSurfaceDriver, useExpoScreenproofMachine, verifyExpoSurfaceGeometry } from "../src/expo/index"
import type { ExpoAppStateLike, ExpoAppStateStatus } from "../src/expo/index"
import { bindUiMachine } from "../src/machine"
import type { UiMachineModule } from "../src/machine"
import { createReactProjectionAdapter, createReactSnapshotSource, createScreenproofProvider, tryLoadReactHooks, useScreenproofMachine } from "../src/react/index"
import type { SurfaceGeometrySnapshot } from "../src/surface"
import { verifyEngineReceipt } from "../src/receipt"
import { createFakeReactHooks } from "./helpers/react-hooks-fake"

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
