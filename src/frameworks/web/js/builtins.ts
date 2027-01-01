import type { Node } from "../../../lang/ts"
import { writeMember } from "./expressions"
import { stringify } from "./json"
import { dateParse, weakDeref } from "./lifecycle"
import {
  bool,
  concrete,
  fromScalar,
  isKind,
  NAN,
  noProperties,
  num,
  scalar,
  step,
  unknown,
  widen,
  type Engine,
  type Frame,
  type Intrinsic,
  type State,
  type Steps,
  type Value,
} from "./model"
import { constant, converted64BitInteger, precise64BitInteger, predicate, unary, within64BitInteger } from "./numeric"
import { observeNumber } from "./obligations"
import { toNumber, toText, truth } from "./operators"
import { enqueue, newPromise, settlePromise } from "./scheduler"
import { sortCall } from "./sort"
import { regexCall, stringCall } from "./text"

const numericPredicates: Readonly<Record<string, string>> = {
  "Number.isNaN": "IsNaN",
  "Number.isFinite": "IsFinite",
  "Number.isInteger": "IsInteger",
  "Number.isSafeInteger": "IsSafeInt",
  isNaN: "IsNaN",
  isFinite: "IsFinite",
}
const mathUnary: Readonly<Record<string, string>> = {
  "Math.abs": "MathAbs",
  "Math.floor": "MathFloor",
  "Math.ceil": "MathCeil",
  "Math.trunc": "MathTrunc",
  "Math.sqrt": "MathSqrt",
  "Math.sign": "MathSign",
  "Math.round": "MathRound",
}

const fromJson = (engine: Engine, s: State, raw: unknown, depth = 0): Value => {
  if (depth > 24) return unknown("The parsed JSON value exceeded the model's nesting bound.")
  if (Array.isArray(raw)) return engine.model.alloc(s, { kind: "array", properties: noProperties, elements: raw.map((item) => fromJson(engine, s, item, depth + 1)) })
  if (typeof raw === "object" && raw !== null)
    return engine.model.alloc(s, { kind: "record", properties: new Map(Object.entries(raw).map(([key, value]) => [key, fromJson(engine, s, value, depth + 1)])) })
  return fromScalar(raw)
}

const arrayCall = async (e: Engine, s: State, f: Frame, node: Node, name: string, receiver: Value, args: readonly Value[]): Promise<Steps> => {
  if (name === "sort" || name === "toSorted") return await sortCall(e, s, f, node, receiver, args[0], name === "toSorted")
  const object = isKind(receiver, "ref") ? s.heap.get(receiver.id) : undefined
  if (!isKind(receiver, "ref") || object?.elements === undefined) return step(s, unknown("The array allocation is unresolved."))
  const items = [...object.elements]
  const index = toNumber(e.model, s, args[0])?.literal
  const end = args[1] === undefined ? undefined : toNumber(e.model, s, args[1])?.literal
  if (name === "at") return step(s, index === undefined ? unknown("Array.at index is symbolic.") : items.at(index))
  if (name === "slice" && index !== undefined && (args[1] === undefined || end !== undefined))
    return step(s, e.model.alloc(s, { kind: "array", properties: noProperties, elements: items.slice(index, end) }))
  if (name === "join" && items.every(concrete) && concrete(args[0])) return step(s, items.map(scalar).join(args[0] === undefined ? "," : String(scalar(args[0]))))
  if (name === "concat") {
    const elements = [...items, ...args.flatMap((v) => (isKind(v, "ref") && s.heap.get(v.id)?.kind === "array" ? (s.heap.get(v.id)?.elements ?? []) : [v]))]
    return step(s, e.model.alloc(s, { kind: "array", properties: noProperties, elements }))
  }
  let result: Value
  if (name === "push") {
    result = num(items.push(...args))
  } else if (name === "pop") result = items.pop()
  else if (name === "shift") result = items.shift()
  else if (name === "unshift") result = num(items.unshift(...args))
  else if (name === "reverse") {
    items.reverse()
    result = receiver
  } else return step(widen(s, `Array.${name} needs additional evaluation semantics.`), unknown("Unsupported array method."))
  s.heap.set(receiver.id, { ...object, elements: items })
  return step(s, result)
}

const sameKey = (a: Value, b: Value): boolean | undefined => {
  if (isKind(a, "ref") || isKind(b, "ref")) return isKind(a, "ref") && isKind(b, "ref") && a.id === b.id
  if (!concrete(a) || !concrete(b)) return undefined
  const x = scalar(a),
    y = scalar(b)
  return x === y || (typeof x === "number" && typeof y === "number" && Number.isNaN(x) && Number.isNaN(y))
}
const collections = (e: Engine, s: State, name: string, receiver: Value, args: readonly Value[]): Steps => {
  if (!isKind(receiver, "ref")) return step(s, unknown("Map or Set allocation is unresolved."))
  const o = s.heap.get(receiver.id)
  if (o === undefined || (o.kind !== "map" && o.kind !== "set")) return step(s, unknown("Map or Set allocation is unresolved."))
  const entries = [...(o.elements ?? [])]
  const map = o.kind === "map"
  const equality = entries.map((entry) => sameKey(map && isKind(entry, "ref") ? s.heap.get(entry.id)?.elements?.[0] : entry, args[0]))
  if (equality.includes(undefined)) return step(widen(s, "Collection key equality depends on an unresolved value."), unknown("Unknown collection key."))
  const index = equality.indexOf(true)
  if (name === "has") return step(s, bool(index >= 0))
  if (name === "get") {
    const entry = entries[index]
    return step(s, isKind(entry, "ref") ? s.heap.get(entry.id)?.elements?.[1] : undefined)
  }
  if (name === "add" && index < 0) entries.push(args[0])
  if (name === "set") {
    const entry = e.model.alloc(s, { kind: "array", properties: noProperties, elements: args.slice(0, 2) })
    if (index < 0) entries.push(entry)
    else entries[index] = entry
  }
  if (name === "clear") entries.length = 0
  if (name === "delete" && index >= 0) entries.splice(index, 1)
  s.heap.set(receiver.id, { ...o, elements: entries })
  return step(s, name === "delete" ? bool(index >= 0) : name === "clear" ? undefined : receiver)
}

export const invokeIntrinsic = async (e: Engine, callee: Intrinsic, args: readonly Value[], receiver: Value, s: State, f: Frame, node: Node): Promise<Steps> => {
  const { model } = e
  const { name } = callee
  const base = name.startsWith("settle.") ? callee.receiver : receiver
  const first = args[0]
  if (name === "JSON.stringify") return await stringify(e, s, f, node, args)
  if (name === "JSON.parse" && typeof first === "string" && args[1] === undefined && first.length < 12000) {
    try {
      return step(s, fromJson(e, s, JSON.parse(first)))
    } catch {
      return step(s, { kind: "exception", value: "SyntaxError: invalid JSON" })
    }
  }
  if (name === "Date.parse" || (name === "new Date" && args.length === 1 && (typeof first === "string" || isKind(first, "text"))))
    return step(s, dateParse(model, s, node, toText(first)))
  if (name === "Number" && isKind(first, "integer")) {
    const [inRange, outside] = model.split(s, within64BitInteger(first.term), node)
    if (inRange !== undefined)
      model.emit(inRange, {
        kind: "symbolic",
        rule: NAN,
        site: model.location(node),
        subject: "64-bit integer conversion",
        property: "Every reached 64-bit integer remains exact after conversion to binary64.",
        violation: "The binary64 conversion can round a reached 64-bit integer.",
        condition: precise64BitInteger(first.term),
        evidence: { model: "exact 64-bit integer lanes and binary64 significand spacing", source: first.term.smt },
        replay: async (witness) => {
          const integer = first.term.eval(witness),
            rounded = Number(integer)
          return BigInt(rounded) === integer ? undefined : { integer: String(integer), rounded, represented: String(BigInt(rounded)) }
        },
      })
    return [
      ...(inRange === undefined ? [] : step(inRange, num(converted64BitInteger(first.term)))),
      ...(outside === undefined ? [] : step(outside, unknown("An integer outside the signed and unsigned 64-bit input domains was not projected."))),
    ]
  }
  if (name === "parseInt" || name === "Number.parseInt" || name === "parseFloat" || name === "Number.parseFloat" || name === "Number") {
    const radix = args[1] === undefined ? undefined : toNumber(model, s, args[1])?.literal
    if (args[1] !== undefined && radix === undefined && name.endsWith("parseInt")) return step(s, unknown("parseInt radix is unresolved."))
    const mode = name.endsWith("parseInt") ? "parseInt" : name.endsWith("parseFloat") ? "parseFloat" : "Number"
    const result = name === "Number" && args.length === 0 ? constant<number>(0) : toNumber(model, s, first, mode, radix)
    return step(s, result === undefined ? unknown(`${name} depends on unresolved coercion or a differently parsed symbolic string.`) : num(result))
  }
  if (Object.hasOwn(numericPredicates, name)) {
    const test = isKind(first, "number") ? first.term : name.startsWith("Number.") ? undefined : toNumber(model, s, first)
    if (test === undefined) return step(s, isKind(first, "unknown") || !name.startsWith("Number.") ? unknown(`The input to ${name} is unresolved.`) : bool(false))
    return step(s, bool(predicate(numericPredicates[name]!, test)!))
  }
  if (Object.hasOwn(mathUnary, name)) {
    const n = toNumber(model, s, first)
    const result = n === undefined ? undefined : unary(mathUnary[name]!, n)
    return step(s, result === undefined ? unknown(`${name} requires a numeric argument.`) : num(result))
  }
  if (name === "BigInt" && concrete(first)) {
    const n = scalar(first)
    if (typeof n !== "string" && typeof n !== "number" && typeof n !== "boolean" && typeof n !== "bigint")
      return step(s, { kind: "exception", value: "TypeError: invalid BigInt conversion" })
    try {
      return step(s, BigInt(n))
    } catch {
      return step(s, { kind: "exception", value: "Error: invalid BigInt conversion" })
    }
  }
  if (name === "Boolean") {
    const result = truth(model, s, first)
    return step(s, result === undefined ? unknown("Boolean coercion has unresolved input.") : bool(result))
  }
  if (name === "String") return step(s, args.length === 0 ? "" : toText(first))
  if ((name === "bigint.toString" || name === "number.toString") && concrete(base)) {
    const value = scalar(base)
    const radix = args[0] === undefined ? 10 : toNumber(model, s, args[0])?.literal
    if ((typeof value === "number" || typeof value === "bigint") && radix !== undefined && radix >= 2 && radix <= 36) return step(s, value.toString(radix))
  }
  if (name === "new RegExp" || name === "RegExp") {
    const original = isKind(first, "ref") ? s.heap.get(first.id)?.regex : undefined
    const pattern = original?.source ?? (first === undefined ? "" : toText(first))
    const flags = args[1] === undefined ? (original?.flags ?? "") : toText(args[1])
    if (typeof pattern !== "string" || typeof flags !== "string") return step(s, unknown("The RegExp pattern or flags are unresolved."))
    if (name === "RegExp" && original !== undefined && args[1] === undefined) return step(s, first)
    try {
      void new RegExp(pattern, flags)
    } catch {
      return step(s, { kind: "exception", value: "SyntaxError: invalid RegExp" })
    }
    return step(s, model.alloc(s, { kind: "regexp", properties: noProperties, regex: { source: pattern, flags, lastIndex: num(0), uses: 0 } }))
  }
  if (name === "regexp.test" || name === "regexp.exec") {
    const override = name === "regexp.test" && isKind(base, "ref") ? s.heap.get(base.id)?.properties.get("exec") : undefined
    if (isKind(override, "function") || isKind(override, "intrinsic"))
      return (await e.invoke(override, [toText(first)], base, s, f, node)).map(({ state, value }) => ({
        state,
        value: isKind(value, "exception")
          ? value
          : value === null
            ? bool(false)
            : isKind(value, "ref")
              ? bool(true)
              : { kind: "exception", value: "TypeError: RegExpExec result is not an object" },
      }))
    return regexCall(model, s, node, base, first, name === "regexp.exec")
  }

  if (name === "weak.deref") return weakDeref(e, s, f, base)
  if (name === "new WeakRef") {
    if (!isKind(first, "ref")) return step(s, isKind(first, "unknown") ? first : { kind: "exception", value: "TypeError: invalid WeakRef target" })
    s.pins.set(first.id, s.turn)
    return step(s, model.alloc(s, { kind: "weak", properties: noProperties, target: first.id }))
  }
  if (name === "new Promise") return await newPromise(e, s, f, first, node)
  if (name === "settle.resolve" || name === "settle.reject") return settlePromise(e, s, base, first, name === "settle.reject")
  if (name === "setTimeout" || name === "clearTimeout" || name === "queueMicrotask") return enqueue(e, s, name, args, node)
  if (name === "Promise.resolve" || name === "Promise.reject") {
    if (name === "Promise.resolve" && isKind(first, "ref") && s.heap.get(first.id)?.kind === "promise") return step(s, first)
    const result = name === "Promise.resolve" ? first : ({ kind: "exception", value: first } as const)
    return step(s, model.alloc(s, { kind: "promise", properties: noProperties, promise: result }))
  }
  if (name === "new Map" || name === "new Set") {
    const elements = isKind(first, "ref") ? s.heap.get(first.id)?.elements : first === undefined || first === null ? [] : undefined
    return step(
      s,
      elements === undefined
        ? unknown("The collection initializer iterator is unresolved.")
        : model.alloc(s, { kind: name === "new Map" ? "map" : "set", properties: noProperties, elements })
    )
  }
  if (name.startsWith("map.") || name.startsWith("set.")) return collections(e, s, name.slice(4), base, args)
  if (name.startsWith("array.")) return await arrayCall(e, s, f, node, name.slice(6), base, args)
  if (name.startsWith("string.")) return step(s, stringCall(model, s, node, name.slice(7), base, args))
  if (name === "Array.isArray") return step(s, bool(isKind(first, "number-array") || (isKind(first, "ref") && s.heap.get(first.id)?.kind === "array")))
  if (name === "Array.of") return step(s, model.alloc(s, { kind: "array", properties: noProperties, elements: args }))
  if (name === "Array.from" && args[1] === undefined && (typeof first === "string" || isKind(first, "ref"))) {
    const elements = typeof first === "string" ? [...first] : s.heap.get(first.id)?.elements
    return step(s, elements === undefined ? unknown("Array.from iterator is unresolved.") : model.alloc(s, { kind: "array", properties: noProperties, elements }))
  }
  if (name === "Object.assign" && isKind(first, "ref")) {
    let next = s
    for (const source of args.slice(1)) {
      const object = isKind(source, "ref") ? next.heap.get(source.id) : undefined
      if (object?.kind !== "record") {
        next = widen(next, "Object.assign can invoke unmodeled property accessors.")
        continue
      }
      for (const [key, value] of object.properties) next = writeMember(model, next, first, key, value)
    }
    return step(next, first)
  }
  if (name === "Object.is" && args.every(concrete)) return step(s, bool(Object.is(scalar(first), scalar(args[1]))))
  if (name === "Object.hasOwn" && isKind(first, "ref") && typeof args[1] === "string") return step(s, bool(s.heap.get(first.id)?.properties.has(args[1]) ?? false))
  if (["new Error", "new TypeError", "new RangeError", "Error", "TypeError", "RangeError"].includes(name)) {
    return step(
      s,
      model.alloc(s, {
        kind: "error",
        properties: new Map([
          ["name", name.replace("new ", "")],
          ["message", args[0]],
        ]),
      })
    )
  }
  if (name === "new SuppressedError")
    return step(
      s,
      model.alloc(s, {
        kind: "suppressed",
        properties: new Map([
          ["name", "SuppressedError"],
          ["error", first],
          ["suppressed", args[1]],
          ["message", args[2]],
        ]),
      })
    )
  if (name === "function.call") return await e.invoke(base, args.slice(1), first, s, f, node)
  if (name.startsWith("console.")) {
    if (!f.pure) for (const arg of args) observeNumber(model, s, node, arg)
    return step(s, undefined)
  }
  return step(widen(s, `Call to ${name} can have effects outside the modeled runtime.`), unknown(`No native model is available for ${name}.`))
}
