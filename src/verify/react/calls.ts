import {
  observe,
  api,
  atom,
  chain,
  done,
  fork,
  fresh,
  gap,
  literal,
  loc,
  opaque,
  sequence,
  UNDEFINED,
  type Frame,
  type Outcome,
  type RunState,
  type Runtime,
  type Unary,
  type Value,
} from "./model"
import type { TsNode } from "../ast-utils"
import { stringMember } from "./strings"
import { executeArrayCall } from "./arrays"
import { arrayValue, heapAlloc, HOOKS, isHookName, knownArray, readMember, writeMember } from "./bindings"
import { executeFunction, scheduleAwait } from "./execute"
import { propertyEntries } from "./expressions"
import { executeHook } from "./hooks"
import { eventMethod } from "./host-events"
import { compilerCache } from "./compiler-cache"
import { settle } from "./promises"
import { executeResourceCall, executeResourceCleanup } from "./resources"
import { calc, concrete, choose } from "./values"

const PURE_MATH: Readonly<Record<string, Unary>> = {
  "global:Math.trunc": "trunc",
  "global:Math.floor": "floor",
  "global:Math.ceil": "ceil",
  "global:Math.abs": "abs",
  "global:Number.isFinite": "finite",
  "global:Number.isInteger": "integer",
  "global:Number.isSafeInteger": "safe",
  "global:Boolean": "truth",
  "global:Number": "+",
  "global:String": "string",
}

export const invoke = async (rt: Runtime, s: RunState, f: Frame, n: TsNode, target: Value, args: readonly Value[], scheduled = false): Promise<readonly Outcome<Value>[]> => {
  const actual = concrete(target)
  s.events?.push({
    kind: "call",
    target: actual,
    args,
    frame: f,
    node: n,
    phase: s.phase,
    // Abandonment at use() preserves the module/heap prefix, never stores
    // that would have executed after an untracked thenable suspended.
    ...(actual.kind === "api" && actual.name === "react:use" && s.phase === "render" ? { suspension: fork({ ...s, events: [] }) } : {}),
    ...(s.transitionOrigin === undefined ? {} : { transitionOrigin: s.transitionOrigin }),
    ...(s.transitionScope === undefined ? {} : { transitionScope: s.transitionScope }),
  })
  const adapted = await rt.adapter?.call?.(rt, s, f, n, actual, args)
  if (adapted !== undefined) return adapted
  if (actual.kind === "function" || actual.kind === "component") {
    const fn = actual.kind === "component" ? actual.fn : actual
    const { ts } = rt.program
    const async = ts.canHaveModifiers(fn.node) && ts.getModifiers(fn.node)?.some((m) => m.kind === ts.SyntaxKind.AsyncKeyword) === true
    const outs = await executeFunction(rt, s, fn, args, n, (f.depth ?? 0) + 1)
    if (!async) return outs
    return outs.flatMap((out) => {
      const id = fresh(out.state, "async promise")
      if (out.kind === "await") scheduleAwait(out.state, out, id)
      else settle(out.state, id, { kind: out.kind === "done" ? "fulfilled" : "rejected", value: out.value })
      if (out.kind === "throw" && !scheduled) out.state.trace.push("async call rejected")
      return done(out.state, { kind: "promise", id, result: out.kind === "done" ? out.value : UNDEFINED, pending: true })
    })
  }
  if (actual.kind === "setter") {
    if (s.phase === "updater") gap(s, n, "a React updater invokes another state update")
    const value = args[0] ?? UNDEFINED
    s.updates.push({
      node: n,
      ...(f.site === undefined ? {} : { caller: f.site }),
      slot: actual.slot,
      value,
      phase: s.phase,
      ...(s.effectOwner !== undefined ? { owner: s.effectOwner } : {}),
    })
    observe(s, n, "update", [value])
    s.effectsUsed.add("reactState")
    return done(s, UNDEFINED)
  }
  if (actual.kind === "resource") return executeResourceCleanup(s, actual)
  if (actual.kind === "api") return await executeApi(rt, s, f, n, actual, args)
  if (actual.kind === "literal") return [{ kind: "throw", state: s, value: literal("Called a non-function") }]
  return opaqueCall(s, n, actual, args)
}

const opaqueCall = (s: RunState, n: TsNode, target: Value, args: readonly Value[]): readonly Outcome<Value>[] => {
  observe(s, n, "call", [target, ...args])
  if (s.events !== undefined) gap(s, n, "callable implementation is unresolved", undefined, true)
  const hasCapability = args.some(
    (a) =>
      a.kind === "function" ||
      a.kind === "setter" ||
      a.kind === "resource" ||
      (a.kind === "heap" && (a.type === "controller" || a.type === "ref")) ||
      (a.kind === "api" && a.name.startsWith("react:"))
  )
  if (hasCapability) {
    for (const rule of [
      "react/hook-order",
      "react/effect-termination",
      "react/ref-purity",
      "react/strict-mode-idempotency",
      "react/async-unmount-race",
      "react/lost-updates",
    ] as const)
      gap(s, n, "opaque call can invoke or mutate an escaped React capability", rule)
  }
  const description = target.kind === "atom" ? target.label : n.getText()
  return done(s, atom(fresh(s, loc(n)), description, "opaque"))
}

const reactElement = async (rt: Runtime, s: RunState, n: TsNode, args: readonly Value[], automatic = false): Promise<readonly Outcome<Value>[]> => {
  const type = args[0] ?? UNDEFINED
  const opts = args[1]
  const props = opts === undefined ? [] : propertyEntries(s, opts)
  if (props === undefined) {
    gap(s, n, "React element props have unresolved keys")
    return done(s, opaque(s, n))
  }
  const { ts } = rt.program
  const target = ts.isCallExpression(n) ? n.arguments[0] : undefined
  const tag =
    type.kind === "literal" && typeof type.value === "string"
      ? type.value
      : type.kind === "atom"
        ? type.label
        : type.kind === "api"
          ? type.name
          : target && (ts.isIdentifier(target) || ts.isPropertyAccessExpression(target))
            ? target.getText()
            : "component"
  const mapped = new Map(props)
  const children = automatic ? [] : args.slice(2)
  const create = (state: RunState, fields: ReadonlyMap<string, Value>): readonly Outcome<Value>[] =>
    done(state, {
      kind: "jsx",
      id: fresh(state, "jsx"),
      node: n,
      tag,
      type,
      props: fields,
      children: children.length === 0 && mapped.has("children") ? [mapped.get("children")!] : children,
    })
  if (!automatic) return create(s, mapped)
  // jsx/jsxs/jsxDEV use config.children and a distinct positional key.
  // A defined key from the props object wins over the positional argument.
  const positional = args[2] ?? UNDEFINED
  const property = mapped.get("key") ?? UNDEFINED
  return await chain(choose(s, calc("===", property, UNDEFINED)), async (next, absent) => {
    const key = absent ? positional : property
    const raw = concrete(key)
    const fields = new Map(mapped)
    if (raw.kind === "literal" && raw.value === undefined) fields.delete("key")
    else fields.set("key", key)
    return create(next, fields)
  })
}

const executeApi = async (rt: Runtime, s: RunState, f: Frame, n: TsNode, fn: Extract<Value, { kind: "api" }>, args: readonly Value[]): Promise<readonly Outcome<Value>[]> => {
  const { name } = fn
  const first = args[0] ?? UNDEFINED
  if (name.startsWith("event:")) {
    const event = eventMethod(s, fn)
    if (event) return event
  }
  if (name.startsWith("jsx:")) return await reactElement(rt, s, n, args, true)
  if (name === "compiler:c") return done(s, compilerCache(s, n, first))
  if (name === "global:Symbol.for") {
    const key = concrete(first)
    if (key.kind === "literal") return done(s, api("symbol:registered:" + String(key.value)))
  }
  if (name.startsWith("react:")) {
    const react = name.slice("react:".length)
    if (HOOKS.has(react) || isHookName(react)) return await executeHook(rt, s, f, n, react, args)
    if (react === "createContext") return done(s, heapAlloc(s, "context", [["defaultValue", first]]))
    if (react === "memo" || react === "forwardRef") return done(s, first)
    if (react === "lazy") return done(s, api("React.lazy", first))
    if (react === "createElement") return await reactElement(rt, s, n, args)
    if (react === "startTransition") return await invoke(rt, s, f, n, first, [])
  }
  if (name === "global:Object.is") return done(s, calc("same", first, args[1] ?? UNDEFINED))
  if (name === "global:Object.assign") {
    for (const from of args.slice(1)) {
      const entries = propertyEntries(s, from)
      if (entries === undefined) gap(s, n, "Object.assign source properties are unresolved")
      else for (const [key, value] of entries) writeMember(s, first, key, value, n)
    }
    return done(s, first)
  }
  // Evaluate exactly on lowered numeric inputs. Coercion of a reference
  // can call user code and must stay on the ordinary call path.
  if (name === "global:Math.min" || name === "global:Math.max" || name === "global:Math.round") {
    const values = args.map(concrete)
    const numbers = values.flatMap((v) => (v.kind === "literal" && typeof v.value === "number" ? [v.value] : []))
    if (numbers.length === args.length) {
      const result = name === "global:Math.min" ? Math.min(...numbers) : name === "global:Math.max" ? Math.max(...numbers) : Math.round(numbers[0] ?? NaN)
      return done(s, literal(result))
    }
  }
  if (name === "global:Math.random") return done(s, atom(fresh(s, "random"), "Math.random()", "input", "number"))
  if (name === "global:Date.now") return done(s, atom(fresh(s, "clock"), "Date.now()", "input", "number"))
  const unary = PURE_MATH[name]
  if (unary !== undefined) return done(s, calc(unary, first))
  if (name === "global:Number.isNaN") return done(s, calc("same", first, literal(NaN)))
  if (name === "global:Array" || name === "global:Array.of") {
    const size = concrete(first)
    if (name === "global:Array" && args.length === 1 && size.kind === "literal" && typeof size.value === "number") {
      gap(s, n, "sparse array construction is outside the dense list model", "react/unstable-list-key")
      return done(s, opaque(s, n))
    }
    return done(s, arrayValue(s, args))
  }
  if (name === "global:Array.from") {
    const values = knownArray(s, first)
    const length = concrete(await readMember(rt, s, first, "length", n))
    if (values === undefined && (length.kind !== "literal" || typeof length.value !== "number" || !Number.isSafeInteger(length.value) || length.value < 0 || length.value > 32))
      return done(s, opaque(s, n, "Array.from source"))
    const elements = values ?? Array.from({ length: (length as { readonly value: number }).value }, () => UNDEFINED)
    const cb = args[1]
    if (cb === undefined) return done(s, arrayValue(s, elements))
    return await chain(await sequence(s, elements, async (a, value, i) => await invoke(rt, a, f, n, cb, [value, literal(i)])), async (a, out) => done(a, arrayValue(a, out)))
  }
  if (name === "global:Promise.resolve" || name === "global:Promise.reject") {
    if (first.kind === "promise" && name === "global:Promise.resolve") return done(s, first)
    return done(s, { kind: "promise", id: fresh(s, "promise"), result: first, rejected: name === "global:Promise.reject" })
  }
  if (name.startsWith("global:console.")) {
    observe(s, n, "log", args)
    return done(s, UNDEFINED)
  }
  if (name.startsWith("member:") && fn.receiver !== undefined) {
    const text = stringMember(s, fn.receiver, name.slice("member:".length), args)
    if (text) return done(s, text)
    const out = await executeArrayCall(rt, s, f, n, name.slice("member:".length), fn.receiver, args)
    if (out !== undefined) return out
  }
  const modeled = await executeResourceCall(rt, s, f, n, fn, args)
  if (modeled !== undefined) return modeled
  return opaqueCall(s, n, fn, args)
}

export const constructValue = async (rt: Runtime, s: RunState, n: TsNode, fn: Value, args: readonly Value[]): Promise<readonly Outcome<Value>[]> => {
  const adapted = rt.adapter?.construct?.(rt, s, n, fn, args)
  if (adapted !== undefined) return adapted
  if (fn.kind === "api") {
    if (fn.name === "global:AbortController") return done(s, heapAlloc(s, "controller", [["aborted", literal(false)]]))
    if (fn.name === "global:Array") return await executeApi(rt, s, rt.global, n, fn, args)
    if (["global:Map", "global:Set", "global:Object", "global:Date"].includes(fn.name)) return done(s, heapAlloc(s, "object"))
  }
  gap(s, n, "constructor body is unresolved")
  return done(s, opaque(s, n))
}
