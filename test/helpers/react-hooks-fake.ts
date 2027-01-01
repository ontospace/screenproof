// Shared fake React hooks simulator for adapter and fixture tests (models StrictMode double subscriptions).
import type { ReactHooksLike } from "../../src/react/index"

export interface FakeReactHooksHandle {
  readonly hooks: ReactHooksLike
  readonly runEffects: () => void
  readonly cleanupEffects: () => void
  readonly getServerCalls: () => number
}

export const createFakeReactHooks = (): FakeReactHooksHandle => {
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
        const cleanup = eff()
        if (typeof cleanup === "function") cleanups.push(cleanup)
      }
    },
    cleanupEffects: () => {
      for (const cleanup of cleanups.splice(0)) cleanup()
    },
    getServerCalls: () => serverCalls,
  }
}
