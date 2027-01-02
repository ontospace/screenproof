import { reduceAsync } from "../../lang/ts/async"
import type { TsNode } from "../ast-utils"
import { arrayValue, heapAlloc, HOOKS, knownArray, readMember } from "./bindings"
import { invoke } from "./calls"
import { resultReads } from "./result-reads"
import { atom, chain, done, fork, gap, literal, loc, opaque, UNDEFINED, type Frame, type Outcome, type RunState, type Runtime, type Value } from "./model"
import { calc, choose, concrete, valueKey } from "./values"

const EFFECTS = new Set(["useEffect", "useLayoutEffect", "useInsertionEffect"])
const SIMPLE = new Set(["useDebugValue", "useDeferredValue", "useId", "useTransition", "use"])

export const hookSite = (rt: Runtime, frame: Frame, n: TsNode): { readonly site: string; readonly helper?: string } => {
  const span = [loc(n)]
  let helper: string | undefined
  for (let f: Frame | undefined = frame; f !== undefined && f.fn !== rt.component.fn; f = f.outer) {
    if (f.site !== undefined) {
      span.push(loc(f.site))
      const name = f.fn?.name?.getText()
      helper ??= name ?? f.site.getText().split("(")[0]
    }
  }
  return { site: span.reverse().join("/"), ...(helper !== undefined ? { helper } : {}) }
}

const depsMatch = async (s: RunState, before: readonly Value[], current: readonly Value[]): Promise<readonly Outcome<boolean>[]> => {
  if (before.length !== current.length) return done(s, false)
  return await reduceAsync(current, async (out, v, i) => await chain(out, async (a, equal) => (equal ? choose(a, calc("same", before[i]!, v)) : done(a, false))), done(s, true))
}
export { depsMatch }

const readDeps = (s: RunState, n: TsNode, name: string, raw: Value | undefined): readonly Value[] | undefined => {
  if (raw === undefined || (raw.kind === "literal" && raw.value === undefined)) return undefined
  const deps = knownArray(s, raw)
  if (deps === undefined) gap(s, n, `${name} dependencies are not a fixed array`, "react/effect-termination")
  return deps
}

export const executeHook = async (rt: Runtime, s: RunState, frame: Frame, n: TsNode, name: string, args: readonly Value[]): Promise<readonly Outcome<Value>[]> => {
  const [arg, second, third] = args
  const { site, helper } = hookSite(rt, frame, n)
  if (s.phase !== "render") {
    gap(s, n, `hook ${name} ran during ${s.phase}`, "react/hook-order")
  }
  const slot = `${rt.instanceKey === undefined ? "" : `${rt.instanceKey}/`}${s.hooks.length}:${site}`
  // React's use API does not consume a conventional hook slot.
  if (name !== "use" && (HOOKS.has(name) || rt.options.hookSummaries?.[name]?.mustCallUnconditionally !== false))
    s.hooks.push({ node: n, slot, name, ...(helper !== undefined ? { helper } : {}) })
  if (name === "useState" || name === "useReducer") {
    s.effectsUsed.add("reactState")
    const isReducer = name === "useReducer"
    const writeSlot = async (a: RunState, value: Value) => {
      a.stateSlots.set(slot, value)
      if (isReducer && arg !== undefined) a.stateReducers.set(slot, arg)
      return done(
        a,
        arrayValue(a, [
          { kind: "state-read", slot, current: value },
          { kind: "setter", slot },
        ])
      )
    }
    const present = s.stateSlots.get(slot)
    if (present !== undefined) return await writeSlot(s, present)
    if (isReducer && third !== undefined) return await chain(await invoke(rt, s, frame, n, third, [second ?? UNDEFINED]), writeSlot)
    if (!isReducer && (arg?.kind === "function" || arg?.kind === "api")) return await chain(await invoke(rt, s, frame, n, arg, []), writeSlot)
    return await writeSlot(s, (isReducer ? second : arg) ?? UNDEFINED)
  }
  if (name === "useRef") {
    s.effectsUsed.add("refSlots")
    const ref = s.refSlots.get(slot) ?? heapAlloc(s, "ref", [["current", arg ?? UNDEFINED]])
    s.refSlots.set(slot, ref)
    if (!s.refs.some((r) => r.ref === ref)) s.refs.push({ node: n, ref })
    return done(s, ref)
  }
  const value = concrete(arg ?? UNDEFINED)
  if (name === "useContext" || (name === "use" && value.kind === "heap" && value.type === "context")) {
    const context = arg ?? opaque(s, n, "unresolved context")
    s.contexts.push({ node: n, context })
    if (s.contextValues !== undefined) {
      const identity = valueKey(value)
      const supplied = s.contextValues.get(identity)
      if (supplied !== undefined) return done(s, { kind: "context-read", context: identity, current: supplied })
      if (value.kind === "heap" && value.type === "context") {
        return done(s, { kind: "context-read", context: identity, current: await readMember(rt, s, value, "defaultValue", n) })
      }
    }
    return done(s, atom(`context:${valueKey(context)}:${s.inputRevision ?? 0}`, n.getText(), "reactive"))
  }
  if (EFFECTS.has(name) || name === "useMemo" || name === "useCallback") {
    const deps = readDeps(s, n, name, second)
    const callback = arg ?? UNDEFINED
    const role = EFFECTS.has(name) ? "effect" : name === "useMemo" ? "memo" : "callback"
    const timing = name === "useInsertionEffect" ? "insertion" : name === "useLayoutEffect" ? "layout" : "passive"
    const index = s.effects.length
    s.effects.push({ node: n, slot, callback, deps, frame, role, timing })
    if (role === "effect") return done(s, UNDEFINED)
    const computeValue = async (a: RunState): Promise<readonly Outcome<Value>[]> => {
      const phase = a.phase
      const start = a.observed.length
      if (role === "memo") a.phase = "memo"
      return await chain(role === "memo" ? await invoke(rt, a, frame, n, callback, []) : done(a, callback), async (b, value) => {
        b.phase = phase
        if (deps !== undefined) {
          if (rt.captureDependencies && role === "memo") {
            const returned = resultReads(b, value, (reason) => gap(b, n, reason, "react/effect-termination"))
            b.memoSlots.set(slot, { deps, value, captured: [...b.observed.slice(start), ...returned] })
          } else b.memoSlots.set(slot, { deps, value })
        }
        return done(b, value)
      })
    }
    const before = s.memoSlots.get(slot)
    if (before === undefined || deps === undefined) return await computeValue(s)
    return await chain(await depsMatch(s, before.deps, deps), async (a, matches) => {
      if (!matches) return await computeValue(a)
      if (rt.captureDependencies) {
        // A memo factory runs at the hook, before subsequent writes in the
        // component. A saved callback instead observes the invocation heap.
        const h = a.effects[index]!
        if (role === "memo") {
          const { env, heap } = fork(a)
          a.effects[index] = { ...h, reused: before, atMemo: { env, heap } }
        } else a.effects[index] = { ...h, reused: before }
      }
      return done(a, before.value)
    })
  }
  if (name === "useSyncExternalStore") {
    s.stores.push({ node: n, read: second ?? UNDEFINED, server: false })
    if (third !== undefined) s.stores.push({ node: n, read: third, server: true })
    return done(s, atom(`store:${site}:${s.inputRevision ?? 0}`, n.getText(), "reactive"))
  }
  if (SIMPLE.has(name)) {
    if (name === "useTransition") return done(s, arrayValue(s, [literal(false), { kind: "api", name: "react:startTransition", owner: rt.instanceKey ?? "" }]))
    if (name === "useDeferredValue") return done(s, arg ?? UNDEFINED)
    if (name === "useId") return done(s, literal(`react-id:${slot}`))
    if (name === "use") {
      const input = concrete(arg ?? UNDEFINED)
      return done(s, input.kind === "promise" ? input.result : atom(`use:${site}`, n.getText(), "reactive"))
    }
    return done(s, UNDEFINED)
  }
  const summary = rt.options.hookSummaries?.[name]
  if (summary !== undefined) {
    for (const effect of summary.effects) s.effectsUsed.add(effect)
    if (!summary.pureRender || summary.requiresCleanup === true) {
      for (const rule of ["react/ref-purity", "react/strict-mode-idempotency", "react/async-unmount-race", "react/effect-termination"] as const)
        gap(s, n, `summary of ${name} supplies no render/cleanup transitions`, rule)
    }
  } else {
    gap(s, n, `opaque hook ${name} has no modeled body or summary`, "react/hook-order")
    for (const rule of ["react/effect-termination", "react/ref-purity", "react/strict-mode-idempotency", "react/async-unmount-race"] as const) {
      gap(s, n, `opaque hook ${name} may change this component's effects`, rule)
    }
  }
  return done(s, atom(`hook:${site}`, n.getText(), summary === undefined ? "opaque" : "reactive"))
}
