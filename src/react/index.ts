// lemmascript-exempt(io-adapter): Zero-dep React 18/19 structural adapter with StrictMode-safe cached useSyncExternalStore snapshots and projection oracle integration.
import { bindUiMachine } from "../machine"
import type { BindUiMachineOptions, BoundUiMachine, TransitionResult, UiMachineModule } from "../machine"
import type { Statechart } from "../statechart/types"
import type { SurfaceDriver, UiFrameworkAdapter } from "../surface"
import { checkStateProjections } from "../testing/projection-oracle"
import type { ProjectedView, ProjectionOracleOptions, ProjectionReport } from "../testing/projection-oracle"

/** Structural React context object compatible with React 18 and 19 without importing `react`. */
export interface ReactContextLike<T> {
  readonly Provider: unknown
  readonly _currentValue?: T
}

/** Structural subset of React hooks required by `useScreenproofMachine` and `ScreenproofProvider`. */
export interface ReactHooksLike {
  readonly useSyncExternalStore: <Snapshot>(subscribe: (onStoreChange: () => void) => () => void, getSnapshot: () => Snapshot, getServerSnapshot?: () => Snapshot) => Snapshot
  readonly useRef?: <T>(initialValue: T) => { current: T }
  readonly useEffect?: (effect: () => void | (() => void), deps?: readonly unknown[]) => void
  readonly useContext?: <T>(context: ReactContextLike<T>) => T
  readonly createContext?: <T>(defaultValue: T) => ReactContextLike<T>
  readonly createElement?: (type: unknown, props: Readonly<Record<string, unknown>> | null, ...children: unknown[]) => unknown
}

/** Runtime configuration provided through `ScreenproofProvider`. */
export interface ScreenproofProviderValue {
  readonly monitor: boolean
  readonly strictMode: boolean
  readonly throwOnViolation: boolean
  readonly onInvariantViolation?: (state: unknown, msg: unknown) => void
  readonly registerMachine?: (id: string, machine: BoundUiMachine<unknown, unknown, unknown>) => () => void
}

/** Props accepted by the structural `ScreenproofProvider` contract. */
export interface ScreenproofProviderProps {
  readonly value?: Partial<ScreenproofProviderValue>
  readonly children?: unknown
}

/** Contract exposed by `createScreenproofProvider`. */
export interface ScreenproofProviderContract {
  readonly context: ReactContextLike<ScreenproofProviderValue>
  readonly defaultValue: ScreenproofProviderValue
  readonly Provider: (props: ScreenproofProviderProps) => unknown
  readonly useConfig: () => ScreenproofProviderValue
}

/** Default configuration used when no `ScreenproofProvider` ancestor is mounted. */
export const DEFAULT_SCREENPROOF_PROVIDER_VALUE: ScreenproofProviderValue = Object.freeze({
  monitor: true,
  strictMode: true,
  throwOnViolation: false,
})

/** Normalize partial provider settings into a frozen `ScreenproofProviderValue`. */
export const createScreenproofProviderValue = (partial: Partial<ScreenproofProviderValue> = {}): ScreenproofProviderValue =>
  Object.freeze({
    monitor: partial.monitor ?? DEFAULT_SCREENPROOF_PROVIDER_VALUE.monitor,
    strictMode: partial.strictMode ?? DEFAULT_SCREENPROOF_PROVIDER_VALUE.strictMode,
    throwOnViolation: partial.throwOnViolation ?? DEFAULT_SCREENPROOF_PROVIDER_VALUE.throwOnViolation,
    ...(partial.onInvariantViolation !== undefined ? { onInvariantViolation: partial.onInvariantViolation } : {}),
    ...(partial.registerMachine !== undefined ? { registerMachine: partial.registerMachine } : {}),
  })

/**
 * Create a `ScreenproofProvider` contract using structural React hooks.
 * Falls back to a lightweight in-memory context container when `react` is not supplied.
 */
export const createScreenproofProvider = (hooks?: Pick<ReactHooksLike, "createContext" | "createElement" | "useContext">): ScreenproofProviderContract => {
  const defaultValue = DEFAULT_SCREENPROOF_PROVIDER_VALUE
  const context: ReactContextLike<ScreenproofProviderValue> =
    hooks?.createContext !== undefined ? hooks.createContext(defaultValue) : { Provider: Symbol("ScreenproofProvider"), _currentValue: defaultValue }

  const Provider = (props: ScreenproofProviderProps): unknown => {
    const merged = createScreenproofProviderValue(props.value)
    if (hooks?.createElement !== undefined) {
      return hooks.createElement(context.Provider, { value: merged }, props.children)
    }
    return { type: context.Provider, props: { value: merged, children: props.children } }
  }

  const useConfig = (): ScreenproofProviderValue => {
    if (hooks?.useContext !== undefined) return hooks.useContext(context)
    return context._currentValue ?? defaultValue
  }

  return { context, defaultValue, Provider, useConfig }
}

/** Attempt an optional dynamic import of `react` without creating a hard runtime dependency. */
export const tryLoadReactHooks = async (loader?: () => Promise<ReactHooksLike | undefined>): Promise<ReactHooksLike | undefined> => {
  try {
    if (loader !== undefined) return await loader()
    const specifier = "react"
    const mod = (await import(specifier)) as Partial<ReactHooksLike>
    if (typeof mod.useSyncExternalStore !== "function") return undefined
    return mod as ReactHooksLike
  } catch {
    return undefined
  }
}

/** Cached `useSyncExternalStore` snapshot source guaranteeing SSR stability and StrictMode safety. */
export interface ReactSnapshotSource<S, M, E = never, Selected = S> {
  readonly machine: BoundUiMachine<S, M, E>
  readonly subscribe: (onStoreChange: () => void) => () => void
  readonly getSnapshot: () => Selected
  readonly getServerSnapshot: () => Selected
  readonly dispatch: (msg: M) => TransitionResult<S, E>
  readonly reset: () => S
  readonly getActiveSubscriptionCount: () => number
}

/** Options controlling `createReactSnapshotSource` and `useScreenproofMachine`. */
export interface ReactSnapshotOptions<S, Selected = S> {
  readonly selector?: (state: S) => Selected
  readonly isEqual?: (a: Selected, b: Selected) => boolean
  readonly serverState?: S
}

/** Check whether a value is already a `BoundUiMachine` instance. */
export const isBoundUiMachine = <S, M, E>(input: BoundUiMachine<S, M, E> | UiMachineModule<S, M, E>): input is BoundUiMachine<S, M, E> =>
  "getState" in input && typeof input.getState === "function" && "dispatch" in input && typeof input.dispatch === "function"

const defaultIsEqual = <T>(a: T, b: T): boolean => Object.is(a, b)
const defaultSelect = <S, Selected>(state: S): Selected => state as unknown as Selected

const buildReactSnapshotSource = <S, M, E = never, Selected = S>(
  machine: BoundUiMachine<S, M, E>,
  optionsRef: { readonly current: ReactSnapshotOptions<S, Selected> }
): ReactSnapshotSource<S, M, E, Selected> => {
  const initialOptions = optionsRef.current
  const initialSelect = initialOptions.selector ?? defaultSelect<S, Selected>
  const initialServerState = initialOptions.serverState !== undefined ? initialOptions.serverState : machine.getState()
  const cachedServerSnapshot: Selected = initialSelect(initialServerState)

  let hasClientCache = false
  let lastState: S | undefined
  let lastSelector: ((state: S) => Selected) | undefined
  let lastIsEqual: ((a: Selected, b: Selected) => boolean) | undefined
  let cachedSnapshot: Selected = cachedServerSnapshot
  let activeSubscriptions = 0

  const getSnapshot = (): Selected => {
    const active = optionsRef.current
    const select = active.selector ?? defaultSelect<S, Selected>
    const isEqual = active.isEqual ?? defaultIsEqual
    const current = machine.getState()
    if (hasClientCache && Object.is(current, lastState) && Object.is(select, lastSelector) && Object.is(isEqual, lastIsEqual)) {
      return cachedSnapshot
    }
    const next = select(current)
    if (hasClientCache && isEqual(cachedSnapshot, next)) {
      lastState = current
      lastSelector = select
      lastIsEqual = isEqual
      return cachedSnapshot
    }
    hasClientCache = true
    lastState = current
    lastSelector = select
    lastIsEqual = isEqual
    cachedSnapshot = next
    return cachedSnapshot
  }

  const getServerSnapshot = (): Selected => cachedServerSnapshot

  const subscribe = (onStoreChange: () => void): (() => void) => {
    activeSubscriptions += 1
    let disposed = false
    const innerUnsub = machine.subscribe(() => {
      if (!disposed) onStoreChange()
    })
    return () => {
      if (disposed) return
      disposed = true
      activeSubscriptions = Math.max(0, activeSubscriptions - 1)
      innerUnsub()
    }
  }

  return {
    machine,
    subscribe,
    getSnapshot,
    getServerSnapshot,
    dispatch: machine.dispatch,
    reset: machine.reset,
    getActiveSubscriptionCount: () => activeSubscriptions,
  }
}

/**
 * Create a cached snapshot source compatible with `React.useSyncExternalStore`.
 * `getServerSnapshot` always returns the exact same cached initial value to prevent hydration tearing or loops.
 */
export const createReactSnapshotSource = <S, M, E = never, Selected = S>(
  machine: BoundUiMachine<S, M, E>,
  options: ReactSnapshotOptions<S, Selected> = {}
): ReactSnapshotSource<S, M, E, Selected> => buildReactSnapshotSource(machine, { current: options })

const MODULE_CACHE = new WeakMap<object, BoundUiMachine<unknown, unknown, unknown>>()

const resolveBoundMachine = <S, M, E>(
  input: BoundUiMachine<S, M, E> | UiMachineModule<S, M, E>,
  bindOptions: BindUiMachineOptions<S, M, E> | undefined,
  useRef: ReactHooksLike["useRef"]
): BoundUiMachine<S, M, E> => {
  const holder = useRef !== undefined ? useRef<BoundUiMachine<S, M, E> | null>(null) : undefined
  if (isBoundUiMachine(input)) return input
  if (holder !== undefined) {
    if (holder.current === null) {
      holder.current = bindUiMachine(input, bindOptions)
    }
    return holder.current
  }
  const existing = MODULE_CACHE.get(input)
  if (existing !== undefined) return existing as BoundUiMachine<S, M, E>
  const created = bindUiMachine(input, bindOptions)
  MODULE_CACHE.set(input, created as unknown as BoundUiMachine<unknown, unknown, unknown>)
  return created
}

/** Options accepted by `useScreenproofMachine`. */
export interface UseScreenproofMachineOptions<S, M, E = never, Selected = S> extends ReactSnapshotOptions<S, Selected> {
  readonly hooks: ReactHooksLike
  readonly bindOptions?: BindUiMachineOptions<S, M, E>
  readonly id?: string
}

/** Value returned by `useScreenproofMachine`. */
export interface UseScreenproofMachineResult<S, M, E = never, Selected = S> {
  readonly state: Selected
  readonly dispatch: (msg: M) => TransitionResult<S, E>
  readonly reset: () => S
  readonly machine: BoundUiMachine<S, M, E>
  readonly getServerSnapshot: () => Selected
}

/**
 * Subscribe a React 18/19 component to a Screenproof machine via `useSyncExternalStore`
 * with a cached `getServerSnapshot` and React 19 StrictMode-safe subscription lifecycle.
 */
export const useScreenproofMachine = <S, M, E = never, Selected = S>(
  input: BoundUiMachine<S, M, E> | UiMachineModule<S, M, E>,
  options: UseScreenproofMachineOptions<S, M, E, Selected>
): UseScreenproofMachineResult<S, M, E, Selected> => {
  const { hooks } = options
  const machine = resolveBoundMachine(input, options.bindOptions, hooks.useRef)

  let source: ReactSnapshotSource<S, M, E, Selected>
  if (hooks.useRef !== undefined) {
    const optionsRef = hooks.useRef<ReactSnapshotOptions<S, Selected>>(options)
    optionsRef.current = options
    const ref = hooks.useRef<ReactSnapshotSource<S, M, E, Selected> | null>(null)
    if (ref.current === null || ref.current.machine !== machine) {
      ref.current = buildReactSnapshotSource(machine, optionsRef)
    }
    source = ref.current
  } else {
    source = buildReactSnapshotSource(machine, { current: options })
  }

  const state = hooks.useSyncExternalStore(source.subscribe, source.getSnapshot, source.getServerSnapshot)

  return {
    state,
    dispatch: source.dispatch,
    reset: source.reset,
    machine,
    getServerSnapshot: source.getServerSnapshot,
  }
}

/** Minimal structural shape of a React element for zero-dependency projection extraction. */
export interface ReactElementLike {
  readonly type: unknown
  readonly props?: Readonly<Record<string, unknown>>
}

const isReactElementLike = (value: unknown): value is ReactElementLike => typeof value === "object" && value !== null && "type" in value

/** Extract a `ProjectedView` (`text`, `controls`, `roles`) from a structural React element tree or string. */
export const extractProjectedViewFromReact = (node: unknown): ProjectedView => {
  const texts: string[] = []
  const controls: string[] = []
  const roles: string[] = []

  const visit = (cur: unknown): void => {
    if (cur === null || cur === undefined || typeof cur === "boolean") return
    if (typeof cur === "string" || typeof cur === "number") {
      const s = String(cur).trim()
      if (s.length > 0) texts.push(s)
      return
    }
    if (Array.isArray(cur)) {
      for (const item of cur) visit(item)
      return
    }
    if (!isReactElementLike(cur)) return
    const props = cur.props ?? {}
    const role = props["role"]
    if (typeof role === "string" && role.length > 0) roles.push(role)
    const tag = typeof cur.type === "string" ? cur.type.toLowerCase() : ""
    const isInteractiveTag = tag === "button" || tag === "a" || tag === "input" || tag === "select" || tag === "textarea"
    const isInteractiveRole = role === "button" || role === "link" || role === "textbox" || role === "switch" || role === "checkbox"
    if (isInteractiveTag || isInteractiveRole) {
      const label =
        typeof props["aria-label"] === "string"
          ? props["aria-label"]
          : typeof props["id"] === "string"
            ? props["id"]
            : typeof props["children"] === "string"
              ? props["children"]
              : tag || String(role)
      controls.push(label)
    }
    if (typeof props["aria-label"] === "string" && !isInteractiveTag && !isInteractiveRole) {
      texts.push(props["aria-label"])
    }
    visit(props["children"])
  }

  visit(node)
  return { text: texts.join(" "), controls, roles }
}

/** Adapter returned by `createReactProjectionAdapter`. */
export interface ReactProjectionAdapter<S> extends UiFrameworkAdapter {
  readonly framework: "react"
  readonly projectState: (state: S) => ProjectedView
  readonly verifyProjections: (options?: ProjectionOracleOptions) => ProjectionReport
}

/** Options configuring `createReactProjectionAdapter`. */
export interface ReactProjectionAdapterOptions<S> {
  readonly render: (state: S) => ProjectedView | ReactElementLike | string | null | undefined
  readonly states: Readonly<Record<string, S>>
  readonly statechart?: Statechart
  readonly createDriver?: () => Promise<SurfaceDriver>
}

const isProjectedView = (value: unknown): value is ProjectedView =>
  typeof value === "object" &&
  value !== null &&
  "text" in value &&
  "controls" in value &&
  "roles" in value &&
  Array.isArray((value as ProjectedView).controls) &&
  Array.isArray((value as ProjectedView).roles)

/** Create a React projection adapter wired into `checkStateProjections` and `UiFrameworkAdapter`. */
export const createReactProjectionAdapter = <S>(options: ReactProjectionAdapterOptions<S>): ReactProjectionAdapter<S> => {
  const projectState = (state: S): ProjectedView => {
    const out = options.render(state)
    return isProjectedView(out) ? out : extractProjectedViewFromReact(out)
  }

  const defaultStatechart: Statechart = options.statechart ?? {
    id: "react-projection",
    initial: Object.keys(options.states)[0] ?? "initial",
    nodes: Object.keys(options.states).map((id) => ({ id, kind: "atomic" as const })),
    transitions: [],
  }

  return {
    framework: "react",
    projectState,
    verifyProjections: (oracleOptions) => checkStateProjections(projectState, options.states, oracleOptions),
    extractStatechart: async () => defaultStatechart,
    ...(options.createDriver !== undefined ? { createDriver: options.createDriver } : {}),
  }
}

export {
  verifyReactExternalStoreContract,
  verifyReactReducerContract,
  verifyReactTransitionScheduleContract,
  type ReactExternalStoreAction,
  type ReactExternalStoreContractSpec,
  type ReactExternalStoreLike,
  type ReactReducerContractSpec,
  type ReactTransitionScheduleAction,
  type ReactTransitionScheduleContractSpec,
} from "./conformance"
