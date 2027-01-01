// Lower the standard RegExp match result shape, including captures that an alternative can omit.
import { bool, nullish, NULL, UNDEF, num, textValue, value, type FloatModel, type FlowState, type Value } from "./float-model"
import { all, constOf, FALSE, literal, not, term, ZERO } from "./float-terms"

import { concreteMatch } from "./float-regexp-match"

import { captureShape, type CaptureShape } from "./float-regexp-shape"
import type { Match } from "./float-regexp-match"
const abstractString = (m: FloatModel, s: FlowState, label: string): Value => {
  const length = m.fresh(`${label}.length`, "Float64", false)
  s.domains.push(all([term("integer", length), term("ge", length, ZERO), term("le", length, literal(Number.MAX_SAFE_INTEGER))]))
  return value({ kind: "string", length, key: label })
}

const numericOffset = (m: FloatModel, s: FlowState, label: string) => {
  const offset = m.fresh(label, "Float64", false)
  s.domains.push(all([term("integer", offset), term("ge", offset, ZERO), term("le", offset, literal(Number.MAX_SAFE_INTEGER))]))
  return num(offset)
}
const captureNames = (m: FloatModel, s: FlowState, label: string, shape: CaptureShape, fields: Map<string, Value>) => {
  if (!shape.names.size) return UNDEF
  const names = new Map<string, Value>()
  for (const [key, ids] of shape.names) {
    const slots = ids.map((id) => fields.get(String(id))!)
    const selected = slots.find((slot) => constOf(slot.undef) === false)
    if (selected) names.set(key, selected)
    else if (slots.length === 1) names.set(key, slots[0]!)
    else if (slots.every((slot) => constOf(slot.undef) === true)) names.set(key, UNDEF)
    else names.set(key, m.unknown("disjoint named capture alternatives"))
  }
  return m.allocate(s, "record", label + ".groups", { fields: names })
}

const matchShape = (m: FloatModel, s: FlowState, source: string, flags: string, label: string, input?: Value, match?: Match): Value | undefined => {
  const shape = captureShape(source, flags)
  if (shape === undefined) return
  const fields = new Map<string, Value>()
  const pairs = new Map<string, Value>()
  for (let i = 0; i <= shape.groups; i++) {
    const slot = String(i),
      name = `${label}[${i}]`
    const text = match?.fields[i]
    const omitted = i !== 0 && !shape.possible.has(i)
    const captured = match
      ? text === undefined
        ? UNDEF
        : textValue(text)
      : omitted
        ? UNDEF
        : value(abstractString(m, s, name), FALSE, i === 0 || shape.required.has(i) ? FALSE : m.fresh(name + " did not capture", "Bool", false))
    fields.set(slot, captured)
    if (shape.indices) {
      if (constOf(captured.undef) === true) pairs.set(slot, UNDEF)
      else {
        const offsets = match?.indices?.[i]
        const start = offsets ? num(offsets[0]) : numericOffset(m, s, name + " start")
        const end = offsets ? num(offsets[1]) : numericOffset(m, s, name + " end")
        const pair = m.allocate(s, "array", name + " indices", {
          length: literal(2),
          fields: new Map([
            ["0", start],
            ["1", end],
          ]),
        })
        pairs.set(slot, value(pair, FALSE, captured.undef))
      }
    }
  }
  fields.set("groups", captureNames(m, s, label, shape, fields))
  fields.set("index", match ? num(match.index) : numericOffset(m, s, label + " index"))
  fields.set("input", input?.kind === "string" ? value(input) : abstractString(m, s, label + " input"))
  const length = literal(shape.groups + 1)
  if (shape.indices) {
    pairs.set("groups", captureNames(m, s, label + ".indices", shape, pairs))
    fields.set("indices", m.allocate(s, "array", label + ".indices", { length, fields: pairs }))
  }
  return m.allocate(s, "array", label, { length, fields })
}

const foldMatch = (m: FloatModel, s: FlowState, text: string, source: string, flags: string, label: string): Value | undefined => {
  const matched = concreteMatch(text, source, flags)
  if (matched === undefined) return
  if (!matched) return NULL
  return matchShape(m, s, source, flags, label, textValue(text), matched)
}

export const regexMethod = (m: FloatModel, s: FlowState, recv: Value, name: string, args: readonly Value[], label: string): Value | undefined => {
  const regex = recv.kind === "regex" ? recv : args[0]?.kind === "regex" ? args[0] : undefined
  if (regex === undefined) return undefined
  if (recv.kind === "regex" && name === "test" && args[0]?.kind === "string" && args[0].text !== undefined && constOf(nullish(args[0])) === false) {
    const matched = concreteMatch(args[0].text, regex.source, regex.flags)
    if (matched !== undefined) return bool(literal(matched !== null))
  }
  if (recv.kind === "string" && name === "match" && !regex.flags.includes("g")) {
    if (recv.text !== undefined) {
      const folded = foldMatch(m, s, recv.text, regex.source, regex.flags, label)
      if (folded) return folded
    }
    const result = matchShape(m, s, regex.source, regex.flags, label, recv)
    return result === undefined ? m.unknown("regular expression capture structure") : value(result, not(m.fresh(label + " matches", "Bool", false)), FALSE)
  }
  if (recv.kind === "regex" && name === "exec") {
    const arg = args[0]
    if (arg?.kind === "string" && arg.text !== undefined && constOf(nullish(arg)) === false) {
      const folded = foldMatch(m, s, arg.text, regex.source, regex.flags, label)
      if (folded) return folded
    }
    const result = matchShape(m, s, regex.source, regex.flags, label, arg && constOf(nullish(arg)) === false ? arg : undefined)
    return result === undefined ? m.unknown("regular expression capture structure") : value(result, not(m.fresh(`${label} matches`, "Bool", false)), FALSE)
  }
  if (recv.kind === "string" && name === "matchAll") {
    const sample = matchShape(m, s, regex.source, regex.flags, label, recv)
    if (sample === undefined || !regex.flags.includes("g")) return m.unknown("matchAll pattern or flags")
    const length = m.fresh(`${label} iterator length`, "Float64", false)
    s.domains.push(all([term("integer", length), term("ge", length, ZERO), term("le", length, term("plus", recv.length, literal(1)))]))
    return value({ kind: "iterator", length, sample })
  }
  return undefined
}
