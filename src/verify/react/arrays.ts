import {
  observe,
  atom,
  chain,
  done,
  fresh,
  gap,
  literal,
  loc,
  opaque,
  sequence,
  UNDEFINED,
  type Frame,
  type ListTrial,
  type Outcome,
  type RunState,
  type Runtime,
  type Value,
} from "./model"
import type { TsNode } from "../ast-utils"
import { arrayValue, knownArray, writeMember, typedInput, heapKey } from "./bindings"
import { invoke } from "./calls"
import { calc, choose, concrete, knownSame, valueKey } from "./values"

const ARRAY_METHODS = new Set(["map", "flatMap", "filter", "forEach", "push", "pop", "reverse", "sort", "slice", "concat", "at", "includes", "join", "some", "every", "find"])

export const executeArrayCall = async (
  rt: Runtime,
  s: RunState,
  f: Frame,
  n: TsNode,
  name: string,
  raw: Value,
  args: readonly Value[]
): Promise<readonly Outcome<Value>[] | undefined> => {
  if (!ARRAY_METHODS.has(name)) return undefined
  const array = knownArray(s, raw)
  const receiver = concrete(raw)
  const cb = args[0] ?? UNDEFINED
  if (array === undefined) {
    if ((receiver.kind !== "atom" && receiver.kind !== "list") || !["map", "flatMap", "filter", "forEach", "find", "some", "every"].includes(name)) return undefined
    if (cb.kind !== "function" && cb.kind !== "api" && cb.kind !== "setter") {
      gap(s, n, `callback for ${name} is unresolved`, "react/unstable-list-key")
      return done(s, opaque(s, n))
    }
    // A typed array is modeled with an arbitrary element and an arbitrary position.
    // A separate empty trace exposes conditional callbacks and zero cardinality.
    const id = valueKey(receiver)
    const domain = receiver.kind === "atom" && receiver.origin === "opaque" ? "opaque" : "element"
    const param = cb.kind === "function" ? cb.node.parameters[0] : undefined
    const item = param ? await typedInput(rt, param.name, id + "::element", "list element", domain) : atom(id + "::element", "list element", domain)
    const index = atom(`${id}::index`, "array position", "index", "number")
    // All consumers of length see this same value, including guards that
    // occur before the mapper. No two distinct positions fit a singleton.
    const { ts, checker } = rt.program
    const type = ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression) ? await checker.getTypeAtLocation(n.expression.expression) : undefined
    const tuple = type?.tuple
    const fixed = tuple && !tuple.hasRestElement && tuple.minLength === tuple.fixedLength ? tuple.fixedLength : undefined
    const address = heapKey(receiver.id, "length")
    const length = s.heap.get(address) ?? (fixed === undefined ? atom(receiver.id + ".length", "array length", domain === "opaque" ? "opaque" : "input", "number") : literal(fixed))
    if (receiver.kind === "atom") s.heap.set(address, length)
    const assume = (current: RunState, test: Value) => {
      const key = valueKey(test)
      current.choices.set(current.choices.get(key)?.positive === false ? "array:" + key : key, { test, positive: true })
    }
    assume(s, calc("safe", length))
    assume(s, calc(">=", length, literal(tuple?.minLength ?? 0)))
    assume(s, calc("<=", length, literal(tuple && !tuple.hasRestElement ? tuple.fixedLength : 0xffff_ffff)))
    assume(s, calc("!", calc("same", length, literal(-0))))
    return await chain(choose(s, calc(">", length, literal(0))), async (state, present) => {
      if (!present)
        return done(
          state,
          name === "map" || name === "flatMap" || name === "filter"
            ? { kind: "list", id: fresh(state, "list"), site: loc(n), trials: [], materialized: [] }
            : name === "some"
              ? literal(false)
              : name === "every"
                ? literal(true)
                : UNDEFINED
        )
      assume(state, calc("<", index, length))
      const before = [state.hooks.length, state.updates.length, state.resources.size, state.deferred.length]
      return await chain(await invoke(rt, state, f, n, cb, [item, index, receiver]), async (out, value): Promise<readonly Outcome<Value>[]> => {
        if (out.hooks.length !== before[0]) gap(out, n, "unbounded callback hook count", "react/hook-order")
        if (out.updates.length !== before[1]) {
          gap(out, n, "updates in an unbounded array traversal", "react/lost-updates")
          gap(out, n, "updates in an unbounded array traversal", "react/effect-termination")
        }
        if (out.resources.size !== before[2] || out.deferred.length !== before[3]) gap(out, n, "resources or tasks in an unbounded array traversal")
        if (name === "map" || name === "flatMap")
          return done(out, { kind: "list", id: fresh(out, "list"), site: loc(n), trials: [{ item, index, length, output: value, choices: [...out.choices.values()] }] })
        if (name === "filter") {
          observe(out, n, "filter", [receiver, value])
          return done(out, atom(`${id}::filter:${loc(n)}`, "filtered list", receiver.kind === "atom" && receiver.origin === "opaque" ? "opaque" : "input"))
        }
        if (name === "forEach") return done(out, UNDEFINED)
        return done(out, opaque(out, n))
      })
    })
  }
  if (name === "map" || name === "flatMap" || name === "forEach" || name === "filter" || name === "find" || name === "some" || name === "every") {
    if (name === "some" || name === "every" || name === "find") {
      const step = async (a: RunState, i: number): Promise<readonly Outcome<Value>[]> => {
        const item = array[i]
        if (item === undefined) return done(a, name === "some" ? literal(false) : name === "every" ? literal(true) : UNDEFINED)
        return await chain(
          await invoke(rt, a, f, n, cb, [item, literal(i), receiver]),
          async (b, pred) =>
            await chain(choose(b, pred), async (c, use) => {
              if (use && name === "some") return done(c, literal(true))
              if (!use && name === "every") return done(c, literal(false))
              if (use && name === "find") return done(c, item)
              return await step(c, i + 1)
            })
        )
      }
      return await step(s, 0)
    }
    return await chain(
      await sequence(s, array, async (a, item, i): Promise<readonly Outcome<ListTrial>[]> => {
        const index = literal(i)
        return await chain(await invoke(rt, a, f, n, cb, [item, index, receiver]), async (b, value) =>
          name === "filter"
            ? await chain(choose(b, value), async (c, include) => done(c, { item, index, output: include ? item : UNDEFINED, choices: [...c.choices.values()] }))
            : done(b, { item, index, output: value, choices: [...b.choices.values()] })
        )
      }),
      async (a, trials) => {
        if (name === "map" || name === "flatMap") {
          const flat = name === "map" ? trials : trials.flatMap((trial) => (knownArray(a, trial.output) ?? [trial.output]).map((output) => ({ ...trial, output })))
          return done(a, { kind: "list", id: fresh(a, "list"), site: loc(n), trials: flat, materialized: flat.map((x) => x.output) })
        }
        if (name === "filter")
          return done(
            a,
            arrayValue(
              a,
              trials.filter((t) => t.output !== UNDEFINED).map((t) => t.output)
            )
          )
        return done(a, UNDEFINED)
      }
    )
  }
  if (name === "at" || name === "slice") {
    const [a, b] = args.map(concrete)
    if (a !== undefined && (a.kind !== "literal" || typeof a.value !== "number")) return done(s, opaque(s, n))
    if (b !== undefined && (b.kind !== "literal" || typeof b.value !== "number")) return done(s, opaque(s, n))
    const lo = a?.kind === "literal" && typeof a.value === "number" ? a.value : undefined
    const hi = b?.kind === "literal" && typeof b.value === "number" ? b.value : undefined
    return done(s, name === "at" ? (array.at(lo ?? 0) ?? UNDEFINED) : arrayValue(s, array.slice(lo, hi)))
  }
  if (name === "includes") {
    if (array.some((v) => knownSame(v, cb) === true)) return done(s, literal(true))
    if (array.every((v) => knownSame(v, cb) === false)) return done(s, literal(false))
    return done(s, opaque(s, n))
  }
  if (name === "join") {
    const values = array.map(concrete)
    const separator = concrete(cb)
    if (separator.kind === "literal" && values.every((v) => v.kind === "literal"))
      return done(s, literal(values.map((v) => v.value).join(separator.value === undefined ? undefined : String(separator.value))))
    return done(s, opaque(s, n))
  }
  if (name === "concat") return done(s, arrayValue(s, [...array, ...args.flatMap((v) => knownArray(s, v) ?? [v])]))
  if (name === "push" || name === "pop" || name === "reverse" || name === "sort") {
    const updated = [...array]
    const removed = name === "pop" ? updated.pop() : undefined
    if (name === "push") updated.push(...args)
    if (name === "reverse") updated.reverse()
    if (name === "sort") {
      if (args.length !== 0 || !updated.every((v) => v.kind === "literal")) {
        gap(s, n, "array sort uses an unresolved comparator")
        return done(s, opaque(s, n))
      }
      const sorted = updated.map((v) => ({ value: v, key: String(concrete(calc("string", v)).kind === "literal" && v.kind === "literal" ? v.value : "") }))
      sorted.sort((a, b) => (a.key < b.key ? -1 : a.key > b.key ? 1 : 0))
      updated.splice(0, updated.length, ...sorted.map((x) => x.value))
    }
    for (const [i, v] of updated.entries()) writeMember(s, receiver, String(i), v, n)
    for (let i = updated.length; i < array.length; i++) writeMember(s, receiver, String(i), UNDEFINED, n)
    writeMember(s, receiver, "length", literal(updated.length), n)
    return done(s, name === "push" ? literal(updated.length) : name === "pop" ? (removed ?? UNDEFINED) : receiver)
  }
  return undefined
}
