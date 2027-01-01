// Structural Expo/React Native adapter with zero top-level react-native imports, AppState lifecycle checks, 44pt/48dp geometry checks, and idb/Maestro drivers.
import { boxesOverlap, hasHorizontalOverflow } from "../browser/geometry-rules"
import type { RuleDiagnostic } from "../kernel/types"
import type { BoundUiMachine, UiMachineModule } from "../machine"
import { computeDigest, mintEngineReceipt } from "../receipt"
import type { EngineReceipt } from "../receipt"
import { useScreenproofMachine } from "../react/index"
import type { ReactHooksLike, UseScreenproofMachineOptions, UseScreenproofMachineResult } from "../react/index"
import type { SurfaceDriver, SurfaceGeometrySnapshot } from "../surface"

/** Structural React Native / Expo AppState status values. */
export type ExpoAppStateStatus = "active" | "background" | "inactive" | "unknown" | "extension"

/** Structural subscription handle returned by `AppState.addEventListener`. */
export interface ExpoAppStateSubscription {
  readonly remove: () => void
}

/** Structural contract for `react-native`'s `AppState` (zero top-level import required). */
export interface ExpoAppStateLike {
  readonly currentState: ExpoAppStateStatus
  readonly addEventListener: (type: "change", listener: (nextAppState: ExpoAppStateStatus) => void) => ExpoAppStateSubscription
}

/** Recorded transition entry emitted by `createExpoAppStateAdapter`. */
export interface ExpoAppStateTransition {
  readonly from: ExpoAppStateStatus
  readonly to: ExpoAppStateStatus
  readonly timestampMs: number
}

/** Adapter wrapping a structural `ExpoAppStateLike` source. */
export interface ExpoAppStateAdapter {
  readonly getState: () => ExpoAppStateStatus
  readonly isForeground: () => boolean
  readonly isBackground: () => boolean
  readonly getHistory: () => readonly ExpoAppStateTransition[]
  readonly subscribe: (listener: (next: ExpoAppStateStatus, prev: ExpoAppStateStatus) => void) => () => void
  readonly dispose: () => void
}

/** Options configuring `createExpoAppStateAdapter`. */
export interface ExpoAppStateAdapterOptions {
  readonly maxHistory?: number
  readonly now?: () => number
  readonly onChange?: (next: ExpoAppStateStatus, prev: ExpoAppStateStatus) => void
}

const DEFAULT_APP_STATE_MAX_HISTORY = 50

/** Create a disposable AppState lifecycle adapter over a structural `ExpoAppStateLike`. */
export const createExpoAppStateAdapter = (appState: ExpoAppStateLike, options: ExpoAppStateAdapterOptions = {}): ExpoAppStateAdapter => {
  const maxHistory = options.maxHistory ?? DEFAULT_APP_STATE_MAX_HISTORY
  const now = options.now ?? (() => Date.now())
  let current: ExpoAppStateStatus = appState.currentState
  let disposed = false
  const history: ExpoAppStateTransition[] = []
  const listeners = new Set<(next: ExpoAppStateStatus, prev: ExpoAppStateStatus) => void>()

  const subscription = appState.addEventListener("change", (next) => {
    if (disposed || next === current) return
    const prev = current
    current = next
    if (maxHistory > 0) {
      if (history.length >= maxHistory) history.shift()
      history.push({ from: prev, to: next, timestampMs: now() })
    }
    options.onChange?.(next, prev)
    for (const listener of listeners) listener(next, prev)
  })

  return {
    getState: () => current,
    isForeground: () => current === "active",
    isBackground: () => current === "background" || current === "inactive",
    getHistory: () => [...history],
    subscribe: (listener) => {
      listeners.add(listener)
      return () => {
        listeners.delete(listener)
      }
    },
    dispose: () => {
      if (disposed) return
      disposed = true
      listeners.clear()
      subscription.remove()
    },
  }
}

/** Options for `useExpoScreenproofMachine`. */
export interface UseExpoScreenproofMachineOptions<S, M, E = never, Selected = S> extends UseScreenproofMachineOptions<S, M, E, Selected> {
  readonly appState?: ExpoAppStateLike
  readonly onAppStateChange?: (next: ExpoAppStateStatus, prev: ExpoAppStateStatus) => M | undefined
  readonly onForegroundMessage?: M
  readonly onBackgroundMessage?: M
  readonly onInactiveMessage?: M
}

/** Result returned by `useExpoScreenproofMachine`. */
export interface UseExpoScreenproofMachineResult<S, M, E = never, Selected = S> extends UseScreenproofMachineResult<S, M, E, Selected> {
  readonly appStateStatus: ExpoAppStateStatus
  readonly isForeground: boolean
}

const pickLifecycleMessage = <M>(
  next: ExpoAppStateStatus,
  prev: ExpoAppStateStatus,
  options: Pick<UseExpoScreenproofMachineOptions<unknown, M>, "onAppStateChange" | "onForegroundMessage" | "onBackgroundMessage" | "onInactiveMessage">
): M | undefined => {
  if (options.onAppStateChange !== undefined) return options.onAppStateChange(next, prev)
  if (next === "active") return options.onForegroundMessage
  if (next === "background") return options.onBackgroundMessage
  if (next === "inactive") return options.onInactiveMessage
  return undefined
}

/**
 * Expo / React Native hook wrapping `useScreenproofMachine` with structural `AppState` lifecycle dispatch.
 * Compatible with React 19 StrictMode and requires zero top-level `react-native` imports.
 */
export const useExpoScreenproofMachine = <S, M, E = never, Selected = S>(
  input: BoundUiMachine<S, M, E> | UiMachineModule<S, M, E>,
  options: UseExpoScreenproofMachineOptions<S, M, E, Selected>
): UseExpoScreenproofMachineResult<S, M, E, Selected> => {
  const base = useScreenproofMachine(input, options)
  const hooks: ReactHooksLike = options.hooks
  const appState = options.appState

  const optionsRef = hooks.useRef?.(options)
  if (optionsRef !== undefined) optionsRef.current = options
  const dispatchRef = hooks.useRef?.(base.dispatch)
  if (dispatchRef !== undefined) dispatchRef.current = base.dispatch
  const statusRef = hooks.useRef?.<ExpoAppStateStatus>(appState?.currentState ?? "active")
  const listenersRef = hooks.useRef?.<Set<() => void>>(new Set())

  const appStateStatus: ExpoAppStateStatus = hooks.useSyncExternalStore(
    (onStoreChange) => {
      const listeners = listenersRef?.current
      if (listeners === undefined) return () => {}
      listeners.add(onStoreChange)
      return () => {
        listeners.delete(onStoreChange)
      }
    },
    () => statusRef?.current ?? appState?.currentState ?? "active",
    () => appState?.currentState ?? "active"
  )

  hooks.useEffect?.(() => {
    const nextInitial: ExpoAppStateStatus = appState?.currentState ?? "active"
    if (statusRef !== undefined && statusRef.current !== nextInitial) {
      statusRef.current = nextInitial
      for (const listener of listenersRef?.current ?? []) listener()
    }
    if (appState === undefined) return undefined
    const adapter = createExpoAppStateAdapter(appState, {
      onChange: (next, prev) => {
        if (statusRef !== undefined) statusRef.current = next
        for (const listener of listenersRef?.current ?? []) listener()
        const latestOpts = optionsRef?.current ?? options
        const msg = pickLifecycleMessage(next, prev, latestOpts)
        if (msg !== undefined) (dispatchRef?.current ?? base.dispatch)(msg)
      },
    })
    return () => {
      adapter.dispose()
    }
  }, [appState, base.machine])

  return {
    ...base,
    appStateStatus,
    isForeground: appStateStatus === "active",
  }
}

/** Platform touch-target minimums in platform units (iOS points, Android dp). */
export const EXPO_MIN_TOUCH_TARGET = Object.freeze({
  ios: 44,
  android: 48,
  web: 24,
  desktop: 24,
})

/** Options customizing `verifyExpoSurfaceGeometry`. */
export interface ExpoGeometryOptions {
  readonly minTouchTarget?: number
  readonly checkOverlap?: boolean
  readonly checkSafeArea?: boolean
  readonly checkKeyboard?: boolean
  readonly checkOverflow?: boolean
  readonly ruleId?: string
}

/** Result returned by `verifyExpoSurfaceGeometry`. */
export interface ExpoGeometryReport {
  readonly ok: boolean
  readonly platform: SurfaceGeometrySnapshot["platform"]
  readonly minTouchTarget: number
  readonly diagnostics: readonly RuleDiagnostic[]
  readonly receipt?: EngineReceipt
}

const pushDiagnostic = (diagnostics: RuleDiagnostic[], ruleId: string, location: string, message: string): void => {
  diagnostics.push({
    ruleId,
    severity: "error",
    location,
    message,
    proofLevel: "interval-proved",
  })
}

/**
 * Verify mobile surface geometry against iOS `44pt`, Android `48dp`, SafeArea insets,
 * keyboard occlusion, viewport overflow, and pairwise control overlap.
 */
export const verifyExpoSurfaceGeometry = (snapshot: SurfaceGeometrySnapshot, options: ExpoGeometryOptions = {}): ExpoGeometryReport => {
  const minTouchTarget = options.minTouchTarget ?? EXPO_MIN_TOUCH_TARGET[snapshot.platform]
  const unit = snapshot.platform === "ios" ? "pt" : snapshot.platform === "android" ? "dp" : "px"
  const checkOverlap = options.checkOverlap ?? true
  const checkSafeArea = options.checkSafeArea ?? true
  const checkKeyboard = options.checkKeyboard ?? true
  const checkOverflow = options.checkOverflow ?? true
  const diagnostics: RuleDiagnostic[] = []
  let assertionCount = 0

  if (checkOverflow) {
    assertionCount += 1
    if (hasHorizontalOverflow(snapshot.scrollWidth, snapshot.clientWidth)) {
      pushDiagnostic(
        diagnostics,
        "screenproof/expo-viewport-overflow",
        snapshot.platform,
        `Scroll width ${snapshot.scrollWidth}${unit} exceeds client width ${snapshot.clientWidth}${unit}.`
      )
    }
  }

  const safeTop = snapshot.safeAreaTop ?? 0
  const safeBottom = snapshot.safeAreaBottom ?? 0
  const keyboardHeight = snapshot.keyboardHeight ?? 0
  const keyboardTop = snapshot.viewportHeight - keyboardHeight
  const safeBottomEdge = snapshot.viewportHeight - safeBottom

  for (const ctrl of snapshot.controls) {
    if (ctrl.disabled) continue
    const right = ctrl.x + ctrl.width
    const bottom = ctrl.y + ctrl.height

    assertionCount += 1
    if (ctrl.width < minTouchTarget || ctrl.height < minTouchTarget) {
      pushDiagnostic(
        diagnostics,
        "screenproof/expo-touch-target",
        ctrl.id,
        `Control "${ctrl.label}" (${ctrl.width}x${ctrl.height}${unit}) is below ${snapshot.platform} minimum ${minTouchTarget}${unit}.`
      )
    }

    assertionCount += 1
    if (ctrl.occluded) {
      pushDiagnostic(diagnostics, "screenproof/expo-control-occluded", ctrl.id, `Control "${ctrl.label}" is occluded by another layer.`)
    }

    if (checkSafeArea) {
      if (safeTop > 0) {
        assertionCount += 1
        if (ctrl.y < safeTop) {
          pushDiagnostic(diagnostics, "screenproof/expo-safe-area-top", ctrl.id, `Control "${ctrl.label}" starts at y=${ctrl.y}${unit} inside top SafeArea (${safeTop}${unit}).`)
        }
      }
      if (safeBottom > 0) {
        assertionCount += 1
        if (bottom > safeBottomEdge) {
          pushDiagnostic(
            diagnostics,
            "screenproof/expo-safe-area-bottom",
            ctrl.id,
            `Control "${ctrl.label}" extends to y=${bottom}${unit} past bottom SafeArea (${safeBottomEdge}${unit}).`
          )
        }
      }
    }

    if (checkKeyboard && keyboardHeight > 0) {
      assertionCount += 1
      if (bottom > keyboardTop) {
        pushDiagnostic(
          diagnostics,
          "screenproof/expo-keyboard-occlusion",
          ctrl.id,
          `Control "${ctrl.label}" (bottom=${bottom}${unit}) is occluded by soft keyboard (top=${keyboardTop}${unit}).`
        )
      }
    }

    if (checkOverflow) {
      assertionCount += 1
      if (ctrl.x < 0 || right > snapshot.viewportWidth) {
        pushDiagnostic(
          diagnostics,
          "screenproof/expo-control-overflow",
          ctrl.id,
          `Control "${ctrl.label}" ([${ctrl.x}, ${right}]${unit}) overflows viewport width ${snapshot.viewportWidth}${unit}.`
        )
      }
    }
  }

  if (checkOverlap) {
    const active = snapshot.controls.filter((c) => !c.disabled)
    for (let i = 0; i < active.length; i += 1) {
      const a = active[i]
      if (a === undefined) continue
      for (let j = i + 1; j < active.length; j += 1) {
        const b = active[j]
        if (b === undefined) continue
        assertionCount += 1
        if (boxesOverlap(a.x, a.y, a.x + a.width, a.y + a.height, b.x, b.y, b.x + b.width, b.y + b.height)) {
          pushDiagnostic(diagnostics, "screenproof/expo-control-overlap", `${a.id}<>${b.id}`, `Controls "${a.label}" and "${b.label}" overlap on ${snapshot.platform}.`)
        }
      }
    }
  }

  const ok = diagnostics.length === 0
  const ruleId = options.ruleId ?? "screenproof/expo-surface-geometry"
  const receipt =
    ok && assertionCount > 0
      ? mintEngineReceipt({
          ruleId,
          engine: "interval",
          status: "proved",
          queryDigest: computeDigest(`${ruleId}:${snapshot.platform}:${snapshot.controls.length}:${assertionCount}`),
          assertionCount,
        })
      : undefined

  return { ok, platform: snapshot.platform, minTouchTarget, diagnostics, ...(receipt !== undefined ? { receipt } : {}) }
}

/** Supported mobile automation backends for `MobileSurfaceDriver`. */
export type MobileDriverBackend = "idb" | "maestro" | "custom"

/** Injectable transport implementing native `idb` or Maestro commands. */
export interface MobileDriverTransport {
  readonly backend: MobileDriverBackend
  readonly describeHierarchy: () => Promise<SurfaceGeometrySnapshot>
  readonly tap: (targetId: string) => Promise<void>
  readonly inputText?: (targetId: string, value: string) => Promise<void>
  readonly advanceClock?: (ms: number) => Promise<void>
  readonly reset?: () => Promise<void>
  readonly launch?: () => Promise<void>
  readonly terminate?: () => Promise<void>
}

/** Native mobile `SurfaceDriver` adapter exposing geometry verification and lifecycle controls. */
export interface MobileSurfaceDriver extends SurfaceDriver {
  readonly backend: MobileDriverBackend
  readonly verifyGeometry: (options?: ExpoGeometryOptions) => Promise<ExpoGeometryReport>
  readonly tap: (targetId: string) => Promise<void>
  readonly launch?: () => Promise<void>
  readonly terminate?: () => Promise<void>
}

/** Adapt an injectable `idb` or Maestro transport into a universal `MobileSurfaceDriver`. */
export const createMobileSurfaceDriver = (transport: MobileDriverTransport, name?: string): MobileSurfaceDriver => {
  const driverName = name ?? `expo-${transport.backend}`
  const snapshotGeometry = async (): Promise<SurfaceGeometrySnapshot> => transport.describeHierarchy()

  return {
    name: driverName,
    engine: "native",
    backend: transport.backend,
    snapshotGeometry,
    listControls: async () => {
      const snap = await snapshotGeometry()
      return snap.controls.filter((c) => !c.disabled).map((c) => c.id)
    },
    invokeAction: async (actionKey) => transport.tap(actionKey),
    tap: async (targetId) => transport.tap(targetId),
    verifyGeometry: async (options) => verifyExpoSurfaceGeometry(await snapshotGeometry(), options),
    ...(transport.inputText !== undefined ? { enterText: transport.inputText } : {}),
    ...(transport.advanceClock !== undefined ? { advanceClock: transport.advanceClock } : {}),
    ...(transport.reset !== undefined ? { reset: transport.reset } : {}),
    ...(transport.launch !== undefined ? { launch: transport.launch } : {}),
    ...(transport.terminate !== undefined ? { terminate: transport.terminate } : {}),
  }
}
