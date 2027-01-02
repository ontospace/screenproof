import { flatMapAsync } from "../../../lang/ts/async"
import type { Node } from "../../../lang/ts"
import { concrete, fork, isKind, JSON_RULE, noProperties, scalar, step, unknown, type Engine, type Frame, type Ref, type State, type Steps, type Value } from "./model"
import { all, and, not, predicate, type Bool, type Num } from "./numeric"
import { jsnum, sequence } from "./obligations"

interface Tree {
  readonly shape: string
  readonly value?: unknown
  readonly checks?: readonly string[]
  readonly dynamicOutput?: boolean
  readonly hookReplay?: () => Readonly<Record<string, unknown>> | undefined
  readonly losses: readonly { readonly path: string; readonly kind: string }[]
  readonly symbolic: readonly { readonly path: string; readonly number: Num }[]
  readonly failed?: string
  readonly issue?: string
}
const tree = (shape: string, value?: unknown): Tree => ({ shape, value, losses: [], symbolic: [] })
const loss = (shape: string, path: string, kind: string, value?: unknown, failed?: string): Tree => ({
  shape,
  value,
  losses: [{ path, kind }],
  symbolic: [],
  ...(failed === undefined ? {} : { failed }),
})

const ownKeys = (fields: ReadonlyMap<unknown, Value>): string[] => {
  const numeric: number[] = [],
    other: string[] = []
  for (const key of fields.keys()) {
    if (typeof key !== "string") continue
    const n = Number(key)
    if (Number.isInteger(n) && 0 <= n && n < 0xffffffff && String(n) === key) numeric.push(n)
    else other.push(key)
  }
  return [...numeric.sort((a, b) => a - b).map(String), ...other]
}
const displayPath = (path: string, key: string, array: boolean): string => (array ? `${path}[${key}]` : `${path}[${JSON.stringify(key)}]`)
const own = (value: Value, state: State, key: string): Value => (isKind(value, "ref") ? state.heap.get(value.id)?.properties.get(key) : undefined)

class Projection {
  #visited = 0
  constructor(
    readonly engine: Engine,
    readonly frame: Frame,
    readonly site: Node,
    readonly replacer: Value,
    readonly keys?: readonly string[]
  ) {}

  async authored(value: Value, state: State, key: string, holder: Ref): Promise<Steps> {
    const hook = own(value, state, "toJSON")
    const before = isKind(hook, "function") || isKind(hook, "intrinsic") ? await this.engine.invoke(hook, [key], value, state, this.frame, this.site) : step(state, value)
    return await flatMapAsync(before, async ({ state: next, value: result }) =>
      isKind(result, "exception") || (!isKind(this.replacer, "function") && !isKind(this.replacer, "intrinsic"))
        ? step(next, result)
        : await this.engine.invoke(this.replacer, [key, result], holder, next, this.frame, this.site)
    )
  }

  async json(value: Value, state: State, path: string, parents: readonly number[], holder: Ref, key: string): Promise<Steps<Tree>> {
    if (++this.#visited > 240 || parents.length > 24) return step(state, { ...tree("Missing"), issue: "The JSON walk exceeded the 240-visit / 24-depth bound." })
    const hook = own(value, state, "toJSON")
    const authored = isKind(hook, "function") || isKind(hook, "intrinsic") || isKind(this.replacer, "function") || isKind(this.replacer, "intrinsic")
    return await flatMapAsync(await this.authored(value, state, key, holder), async ({ state: next, value: transformed }) => {
      if (key !== "" && transformed === undefined && (isKind(this.replacer, "function") || isKind(this.replacer, "intrinsic"))) return step(next, tree("Primitive"))
      return (await this.project(transformed, next, path, parents)).map(({ state: after, value: projected }) => {
        const snapshot = authored && projected.losses.length > 0 ? fork(after) : undefined
        const hookReplay =
          projected.hookReplay ??
          (snapshot === undefined
            ? undefined
            : () => {
                try {
                  const output = JSON.stringify(materialize(snapshot, transformed, new Map()))
                  return projected.failed === undefined && output === JSON.stringify(projected.value) ? { path, output: output ?? "undefined" } : undefined
                } catch (error) {
                  return projected.failed === "TypeError" && error instanceof TypeError ? { path, error: "TypeError" } : undefined
                }
              })
        return { state: after, value: { ...projected, hookReplay, checks: projected.checks ?? [`JsonPreserves(${projected.shape}, {${parents.join(", ")}})`] } }
      })
    })
  }

  async project(value: Value, state: State, path: string, parents: readonly number[]): Promise<Steps<Tree>> {
    if (isKind(value, "exception")) return step(state, { ...tree("Missing"), issue: "An authored JSON serialization hook throws before the built-in projection is complete." })
    if (typeof value === "bigint" || isKind(value, "integer")) return step(state, loss("BigInteger", path, "BigInt throws", undefined, "TypeError"))
    if (value === undefined || typeof value === "symbol" || isKind(value, "weak-missing") || isKind(value, "function") || isKind(value, "intrinsic")) {
      return step(state, loss("Missing", path, "value is omitted or converted to null"))
    }
    if (isKind(value, "number")) {
      const n = value.term.literal
      if (n === undefined) return step(state, { ...tree("Primitive"), symbolic: [{ path, number: value.term }] })
      const shape = `JsNumeric(${jsnum(n)})`
      if (!Number.isFinite(n)) return step(state, loss(shape, path, "nonfinite Number becomes null", null))
      if (Object.is(n, -0)) return step(state, loss(shape, path, "negative zero becomes positive zero", 0))
      return step(state, tree(shape, n))
    }
    if (isKind(value, "text")) return step(state, { ...tree("Primitive", ""), dynamicOutput: true })
    if (isKind(value, "bool")) return step(state, { ...tree("Primitive", value.term.literal ?? false), dynamicOutput: value.term.literal === undefined })
    if (concrete(value)) return step(state, tree("Primitive", scalar(value)))
    if (!isKind(value, "ref")) return step(state, { ...tree("Missing"), issue: "An unresolved JSON value may have unmodeled object identity, accessors, or contents." })
    if (parents.includes(value.id)) return step(state, loss(`Revisit(${value.id})`, path, "cyclic object throws", undefined, "TypeError"))
    const object = state.heap.get(value.id)
    if (object === undefined) return step(state, { ...tree("Missing"), issue: "An object visited by JSON.stringify has no projected allocation." })
    return await this.children(value, state, path, parents)
  }

  async children(ref: Ref, state: State, path: string, parents: readonly number[]): Promise<Steps<Tree>> {
    const object = state.heap.get(ref.id)!
    const array = object.kind === "array"
    const props = object.kind === "error" || object.kind === "suppressed" ? noProperties : object.properties
    const elements = object.elements ?? []
    const keys = array ? elements.map((_, i) => String(i)) : (this.keys ?? ownKeys(props))
    const ancestors = [...parents, ref.id]
    let results: Steps<readonly Tree[]> = step(state, [])
    for (const key of keys)
      results = await flatMapAsync(results, async ({ state: next, value }) => {
        if (value.some((child) => child.failed !== undefined || child.issue !== undefined)) return step(next, value)
        const liveObject = next.heap.get(ref.id) ?? object
        const selected = array ? liveObject.elements?.[Number(key)] : props.has(key) || this.keys !== undefined ? liveObject.properties.get(key) : undefined
        // A replacer whitelist drives Get, but missing whitelisted fields are
        // intentional exclusions, not values lost by serialization.
        if (!array && this.keys !== undefined && !liveObject.properties.has(key)) return step(next, [...value, tree("Primitive")])
        return (await this.json(selected, next, displayPath(path, key, array), ancestors, ref, key)).map((result) => ({ state: result.state, value: [...value, result.value] }))
      })
    return results.map(({ state: next, value: children }) => {
      const projected = sequence(children, (child) => child.shape)
      const droppedSlots = object.kind !== "array" && object.kind !== "record"
      const shape = array ? `ArrayValue(${ref.id}, ${projected})` : `ObjectValue(${ref.id}, ${droppedSlots ? `[UnsupportedObject([])] + ${projected}` : projected})`
      const base = array ? `ArrayValue(${ref.id}, [])` : droppedSlots ? "UnsupportedObject([])" : `ObjectValue(${ref.id}, [])`
      const checks = [`JsonPreserves(${base}, {${parents.join(", ")}})`, ...children.flatMap((child) => child.checks ?? [])]
      const output = array
        ? children.map((child) => child.value ?? null)
        : Object.fromEntries(children.flatMap((child, i) => (child.value === undefined ? [] : [[keys[i]!, child.value]])))
      const dropped = droppedSlots ? [{ path, kind: `${object.kind} internal slots do not serialize` }] : []
      const failed = children.find((child) => child.failed !== undefined)?.failed
      const issue = children.find((child) => child.issue !== undefined)?.issue
      return {
        state: next,
        value: {
          shape,
          checks,
          dynamicOutput: children.some((child) => child.dynamicOutput),
          hookReplay: children.find((child) => child.hookReplay !== undefined)?.hookReplay,
          value: output,
          losses: [...dropped, ...children.flatMap((child) => child.losses)],
          symbolic: children.flatMap((child) => child.symbolic),
          ...(failed === undefined ? {} : { failed }),
          ...(issue === undefined ? {} : { issue }),
        },
      }
    })
  }
}

const materialize = (state: State, value: Value, seen: Map<number, unknown>): unknown => {
  if (concrete(value)) return scalar(value)
  if (isKind(value, "integer")) return value.term.literal ?? 0n
  if (!isKind(value, "ref")) return undefined
  if (seen.has(value.id)) return seen.get(value.id)
  const o = state.heap.get(value.id)
  if (o === undefined) return undefined
  if (o.kind === "array") {
    const a: unknown[] = []
    seen.set(value.id, a)
    for (const item of o.elements ?? []) a.push(materialize(state, item, seen))
    return a
  }
  const obj = o.kind === "map" ? new Map() : o.kind === "set" ? new Set() : (Object.create(null) as Record<string, unknown>)
  seen.set(value.id, obj)
  for (const [key, item] of o.properties)
    if (typeof key === "string") Object.defineProperty(obj, key, { value: materialize(state, item, seen), enumerable: o.kind !== "error" && o.kind !== "suppressed" })
  return obj
}
const lowerStringifier = async (engine: Engine, s: State, f: Frame, node: Node, input: Value, replace: Value): Promise<Steps<Tree>> => {
  const object = isKind(replace, "ref") ? s.heap.get(replace.id) : undefined
  const keys =
    object?.kind === "array"
      ? [
          ...new Set(
            (object.elements ?? []).flatMap((key) => {
              const v = scalar(key)
              return typeof v === "string" || typeof v === "number" ? [String(v)] : []
            })
          ),
        ]
      : undefined
  if (isKind(replace, "unknown")) return step(s, { ...tree("Missing"), issue: "The JSON replacer may run unmodeled serialization code." })
  const walker = new Projection(engine, f, node, replace, keys)
  const root = engine.model.alloc(s, { kind: "record", properties: new Map([["", input]]) })
  return await walker.json(input, s, "$", [], root, "")
}

const finiteAndPreserved = (number: Num): Bool => {
  const finite = predicate("IsFinite", number)!
  return and(finite, not({ ...finite, smt: `(and (fp.isZero ${number.smt}) (fp.isNegative ${number.smt}))`, eval: (w) => Object.is(number.eval(w), -0) }))
}

export const stringify = async (engine: Engine, s: State, f: Frame, site: Node, args: readonly Value[]): Promise<Steps> => {
  const model = engine.model
  const input = args[0],
    replacer = args[1],
    space = scalar(args[2])
  return (await lowerStringifier(engine, s, f, site, input, replacer)).map(({ state, value: result }) => {
    if (result.issue !== undefined) {
      model.issue(JSON_RULE, site, result.issue)
      return { state, value: unknown(result.issue) }
    }
    const meta = {
      rule: JSON_RULE as typeof JSON_RULE,
      site: model.location(site),
      subject: "JSON.stringify serialization",
      property: "The visited data survives the JSON projection without loss or an exception.",
      violation: "JSON.stringify can omit, replace, or reject part of the supplied value.",
      evidence: { model: "JSON serialization walk with live object identity and authored hooks", losses: result.losses, trace: [...state.trace] },
    }
    const replayState = fork(state)
    const replay = async (): Promise<Readonly<Record<string, unknown>> | undefined> => {
      if (result.losses.length === 0) return undefined
      const hook = result.hookReplay?.()
      if (hook !== undefined) return { losses: result.losses, ...hook, projectedDesign: "post-hook native serialization" }
      try {
        const nativeInput = materialize(replayState, input, new Map())
        const nativeReplace = materialize(replayState, replacer, new Map())
        // The tree projection ignores indentation. Compare parsed values after
        // calling the native serializer with the same data and key whitelist.
        const output = Array.isArray(nativeReplace) ? JSON.stringify(nativeInput, nativeReplace) : JSON.stringify(nativeInput)
        if (result.failed !== undefined || output !== JSON.stringify(result.value)) return undefined
        return { losses: result.losses, output: output ?? "undefined" }
      } catch (error) {
        return result.failed === "TypeError" && error instanceof TypeError ? { losses: result.losses, error: "TypeError" } : undefined
      }
    }
    model.emit(state, { ...meta, kind: "ground", proposition: result.checks?.join(" && ") ?? `JsonPreserves(${result.shape}, {})`, replay })
    if (result.symbolic.length > 0)
      model.emit(state, {
        ...meta,
        kind: "symbolic",
        condition: all(result.symbolic.map((obs) => finiteAndPreserved(obs.number))),
        replay: async (witness) => {
          const values = result.symbolic.flatMap((entry) => {
            const n = entry.number.eval(witness)
            return Number.isFinite(n) && !Object.is(n, -0) ? [] : [{ path: entry.path, number: Object.is(n, -0) ? "-0" : String(n), output: JSON.stringify(n) }]
          })
          return values.length === 0 ? undefined : { values }
        },
      })
    if (result.failed !== undefined) return { state, value: { kind: "exception", value: "TypeError: JSON serialization failed" } }
    if (result.symbolic.length > 0 || result.dynamicOutput) return { state, value: unknown("Output text still depends on a symbolic JSON value.") }
    return { state, value: JSON.stringify(result.value, undefined, typeof space === "string" || typeof space === "number" ? space : undefined) }
  })
}
