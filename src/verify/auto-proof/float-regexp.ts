// Lower the standard RegExp match result shape, including captures that an alternative can omit.
import { bool, nullish, NULL, num, textValue, value, type FloatModel, type FlowState, type Value } from "./float-model"
import { all, constOf, FALSE, literal, not, term, ZERO } from "./float-terms"

interface CaptureShape {
  readonly groups: number
  readonly required: ReadonlySet<number>
}
const shapeOf = (source: string, flags: string): CaptureShape | undefined => {
  if (flags.includes("v")) return undefined
  let offset = 0
  let groups = 0
  let depth = 0
  const captures = (): Set<number> => {
    const choices: Set<number>[] = []
    let sequence = new Set<number>()
    while (offset < source.length && source[offset] !== ")") {
      const next = source[offset++]!
      if (next === "|") {
        choices.push(sequence)
        sequence = new Set()
        continue
      }
      let mandatory = new Set<number>()
      if (next === "\\") offset++
      else if (next === "[") {
        while (offset < source.length && source[offset] !== "]") {
          if (source[offset] === "\\") offset++
          offset++
        }
        offset++
      } else if (next === "(") {
        if (++depth > 100) throw Error("regex nesting depth")
        const kind = source.slice(offset, offset + 3)
        const named = kind.startsWith("?<") && kind !== "?<=" && kind !== "?<!"
        const capturing = source[offset] !== "?" || named
        const group = capturing ? ++groups : undefined
        const negative = kind.startsWith("?!") || kind === "?<!"
        if (named) {
          const end = source.indexOf(">", offset + 2)
          if (end < 0) throw Error("regex capture name")
          offset = end + 1
        } else if (kind.startsWith("?")) {
          if (kind.startsWith("?<")) offset += 3
          else if (kind.startsWith("?:") || kind.startsWith("?=") || kind.startsWith("?!")) offset += 2
          else throw Error("unsupported regex group prefix")
        }
        mandatory = captures()
        if (source[offset] !== ")") throw Error("regex group was not closed")
        offset++
        depth--
        if (negative) mandatory.clear()
        if (group !== undefined) mandatory.add(group)
      }
      const quantifier = source[offset]
      if (quantifier === "?" || quantifier === "*" || quantifier === "+") {
        if (quantifier !== "+") mandatory.clear()
        offset++
        if (source[offset] === "?") offset++
      } else if (quantifier === "{") {
        const q = /^\{(\d+)(?:,\d*)?\}\??/.exec(source.slice(offset))
        if (q !== null) {
          if (Number(q[1]) === 0) mandatory.clear()
          offset += q[0].length
        }
      }
      for (const id of mandatory) sequence.add(id)
    }
    choices.push(sequence)
    return new Set([...choices[0]!].filter((group) => choices.every((arm) => arm.has(group))))
  }
  try {
    const required = captures()
    return { groups, required }
  } catch {
    return undefined
  }
}

const abstractString = (m: FloatModel, s: FlowState, label: string): Value => {
  const length = m.fresh(`${label}.length`, "Float64", false)
  s.domains.push(all([term("integer", length), term("ge", length, ZERO), term("le", length, literal(Number.MAX_SAFE_INTEGER))]))
  return value({ kind: "string", length, key: label })
}

const matchShape = (m: FloatModel, s: FlowState, source: string, flags: string, label: string): Value | undefined => {
  const shape = shapeOf(source, flags)
  if (shape === undefined) return undefined
  const fields = new Map<string, Value>()
  for (let i = 0; i <= shape.groups; i++) {
    const labelAt = `${label}[${i}]`
    const c = abstractString(m, s, labelAt)
    fields.set(String(i), value(c, FALSE, i === 0 || shape.required.has(i) ? FALSE : m.fresh(`${labelAt} did not capture`, "Bool", false)))
  }
  return m.allocate(s, "array", label, { length: literal(shape.groups + 1), fields })
}

// A stateless expression with fixed width can start at any offset. Allow
// one repetition for anchored expressions only. Its fixed suffix keeps
// evaluation linear. Captures, alternation and backreferences stay opaque.
const exactMatch = (text: string, source: string, flags: string): RegExpExecArray | null | undefined => {
  if (source.length > 128 || /[^is]/.test(flags)) return
  let repeated = false
  for (let k = 0; k < source.length; k++) {
    const c = source[k]!
    if (c === "\\") {
      if (!/^[bBdDsSwWtnrvf\\.$^*+?()[\]{}|/-]$/.test(source[++k] ?? "")) return
    } else if (c === "*" || c === "+" || c === "?") {
      if (source[0] !== "^" || repeated) return
      repeated = true
      if (source[k + 1] === "?") k++
    } else if ("[]{}()|".includes(c)) return
  }
  try {
    return new RegExp(source, flags).exec(text)
  } catch {
    return
  }
}

const foldMatch = (m: FloatModel, s: FlowState, text: string, source: string, flags: string, label: string): Value | undefined => {
  const matched = exactMatch(text, source, flags)
  if (matched === undefined) return
  if (!matched) return NULL
  const fields = new Map([
    ["0", textValue(matched[0])],
    ["input", textValue(text)],
    ["index", num(matched.index)],
  ])
  return m.allocate(s, "array", label, { length: literal(1), fields })
}

export const regexMethod = (m: FloatModel, s: FlowState, recv: Value, name: string, args: readonly Value[], label: string): Value | undefined => {
  const regex = recv.kind === "regex" ? recv : args[0]?.kind === "regex" ? args[0] : undefined
  if (regex === undefined) return undefined
  if (recv.kind === "regex" && name === "test" && args[0]?.kind === "string" && args[0].text !== undefined && constOf(nullish(args[0])) === false) {
    const matched = exactMatch(args[0].text, regex.source, regex.flags)
    if (matched !== undefined) return bool(literal(matched !== null))
  }
  if (recv.kind === "string" && name === "match" && !regex.flags.includes("g")) {
    if (recv.text !== undefined) {
      const folded = foldMatch(m, s, recv.text, regex.source, regex.flags, label)
      if (folded) return folded
    }
    const result = matchShape(m, s, regex.source, regex.flags, label)
    return result === undefined ? m.unknown("regular expression capture structure") : value(result, not(m.fresh(label + " matches", "Bool", false)), FALSE)
  }
  if (recv.kind === "regex" && name === "exec") {
    const result = matchShape(m, s, regex.source, regex.flags, label)
    return result === undefined ? m.unknown("regular expression capture structure") : value(result, not(m.fresh(`${label} matches`, "Bool", false)), FALSE)
  }
  if (recv.kind === "string" && name === "matchAll") {
    const sample = matchShape(m, s, regex.source, regex.flags, label)
    if (sample === undefined || !regex.flags.includes("g")) return m.unknown("matchAll pattern or flags")
    const length = m.fresh(`${label} iterator length`, "Float64", false)
    s.domains.push(all([term("integer", length), term("ge", length, ZERO), term("le", length, term("plus", recv.length, literal(1)))]))
    return value({ kind: "iterator", length, sample })
  }
  return undefined
}
