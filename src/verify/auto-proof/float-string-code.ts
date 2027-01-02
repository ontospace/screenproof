import { demand } from "./float-demand"
import { RegExpParser } from "@eslint-community/regexpp"
import { bool, num, OBJECT, textValue, type ExprFlow, toNumber, value, type FloatModel, type FlowState, type Value } from "./float-model"
import { all, choose, constOf, FALSE, keyOfTerm, literal, not, ONE, term, validIndex, ZERO, type Term } from "./float-terms"

type Text = Extract<Value, { kind: "string" }>
// A single literal atom requires no regexp execution. A freshly allocated
// literal cannot expose lastIndex updates to another read. Keep observable
// stateful regexes, callbacks and replacement substitutions on the effect path.
export const replaceLiteral = (
  m: FloatModel,
  node: import("../../lang/ts").CallExpression,
  text: string,
  method: "replace" | "replaceAll",
  args: readonly Value[]
): Value | undefined => {
  const [needle, subst] = args
  if (!needle || subst?.kind !== "string" || subst.text === undefined || subst.text.includes("$") || constOf(subst.nil) !== false || constOf(subst.undef) !== false) return
  let all = method === "replaceAll"
  let raw: string | undefined
  if (needle.kind === "string" && constOf(needle.nil) === false && constOf(needle.undef) === false) raw = needle.text
  if (needle.kind === "regex" && node.arguments[0] && m.ts.isRegularExpressionLiteral(node.arguments[0])) {
    if (needle.flags !== "g" && (all || needle.flags !== "")) return
    all = needle.flags === "g"
    try {
      const pattern = new RegExpParser().parsePattern(needle.source)
      const arm = pattern.alternatives[0]
      if (pattern.alternatives.length === 1 && arm?.elements.length === 1 && arm.elements[0]?.type === "Character") raw = String.fromCharCode(arm.elements[0].value)
    } catch {
      return
    }
  }
  if (!raw || subst.text.length > raw.length) return
  return textValue(all ? text.replaceAll(raw, subst.text) : text.replace(raw, subst.text))
}
const units = new WeakMap<FloatModel, Map<string, Term>>()

// Unknown code units are existential auxiliaries in the overapproximation,
// never independent witness inputs. Repeated reads of an immutable string
// at the same symbolic position share a term. A concrete string and offset
// select the actual UTF-16 code unit, including an unpaired surrogate.
const unitAt = (m: FloatModel, s: FlowState, text: Text, pos: Term): Term => {
  const i = constOf(pos)
  if (text.text !== undefined) {
    if (typeof i === "number") return literal(text.text.charCodeAt(i))
    if (text.text.length <= 128) {
      let out = literal(NaN)
      for (let k = text.text.length - 1; k >= 0; k--) out = choose(term("eq", pos, literal(k)), literal(text.text.charCodeAt(k)), out)
      return out
    }
  }
  const memo = units.get(m) ?? new Map<string, Term>()
  units.set(m, memo)
  const token = JSON.stringify([text.key, keyOfTerm(text.length), keyOfTerm(pos)])
  const u = memo.get(token) ?? m.fresh("UTF-16 code unit", "Float64", false)
  memo.set(token, u)
  s.domains.push(all([term("integer", u), term("ge", u, ZERO), term("le", u, literal(0xffff)), not(term("same", u, literal(-0)))]))
  return choose(validIndex(pos, text.length), u, literal(NaN))
}

const within = (x: Term, lo: number, hi: number) => all([term("ge", x, literal(lo)), term("le", x, literal(hi))])
const converted = (arg: Value | undefined) => {
  const n = arg === undefined ? ZERO : toNumber(arg)
  return n && choose(term("nan", n), ZERO, term("trunc", n))
}

export const fromCharCodes = (m: FloatModel, s: FlowState, args: readonly Value[]): Value => {
  const parts: string[] = []
  let known = true
  for (const arg of args) {
    const code = constOf(toNumber(demand(s, arg)))
    if (typeof code === "number") parts.push(String.fromCharCode(code))
    else known = false
  }
  if (known) return textValue(parts.join(""))
  const tag = m.fresh("UTF-16 sequence identity", "Float64", false)
  return value({ kind: "string", length: literal(args.length), key: "fromCharCode:" + keyOfTerm(tag), tag })
}

// Repeat uses ToIntegerOrInfinity. Resolve the exceptional path before
// materializing any text, including for an empty source. Larger uncertain
// allocations use the ordinary opaque-call path, never a truncated string.
export const repeatText = (s: FlowState, text: Text, arg?: Value): ExprFlow[] | undefined => {
  const n = constOf(converted(arg && demand(s, arg)))
  if (typeof n !== "number") return undefined
  const length = constOf(text.length)
  if (n < 0 || !Number.isFinite(n) || (typeof length === "number" && n * length > Number.MAX_SAFE_INTEGER)) return [{ state: s, value: OBJECT, thrown: true }]
  if (n === 0 || length === 0) return [{ state: s, value: textValue("") }]
  if (n === 1) return [{ state: s, value: text }]
  if (text.text === undefined || text.text.length * n > 65536) return undefined
  return [{ state: s, value: textValue(text.text.repeat(n)) }]
}

export const stringCall = (m: FloatModel, s: FlowState, text: Text, method: string, args: readonly Value[]): Value | undefined => {
  const arg = args[0]
  if (text.text !== undefined) {
    if (method === "trim" || method === "trimStart" || method === "trimEnd") return textValue(text.text[method]())
    if (method === "toLowerCase") return textValue(text.text.toLowerCase())
    if (method === "toUpperCase") return textValue(text.text.toUpperCase())
    if (
      (method === "startsWith" || method === "endsWith" || method === "includes") &&
      arg?.kind === "string" &&
      arg.text !== undefined &&
      constOf(arg.nil) === false &&
      constOf(arg.undef) === false
    ) {
      const end = args[1]
      const at = method === "endsWith" && (!end || constOf(end.undef) === true) ? text.text.length : constOf(converted(end))
      if (typeof at === "number") return bool(text.text[method](arg.text, at))
    }
  }
  if (method !== "charCodeAt" && method !== "codePointAt" && method !== "charAt") return
  if (arg) demand(s, arg)
  const index = converted(arg)
  if (index === undefined) return m.unknown("character index conversion")
  const i = constOf(index)
  if (method === "charAt" && text.text !== undefined && typeof i === "number") return textValue(text.text.charAt(i))
  const hi = unitAt(m, s, text, index)
  if (method === "charCodeAt") return num(hi)
  const valid = validIndex(index, text.length)
  if (method === "charAt") return value({ kind: "string", length: choose(valid, ONE, ZERO), key: "charAt:" + JSON.stringify([text.key, keyOfTerm(index)]) })
  const lo = unitAt(m, s, text, term("plus", index, ONE))
  const pair = all([within(hi, 0xd800, 0xdbff), within(lo, 0xdc00, 0xdfff)])
  const cp = term("plus", literal(0x10000), term("plus", term("times", term("minus", hi, literal(0xd800)), literal(1024)), term("minus", lo, literal(0xdc00))))
  return value({ kind: "number", scalar: choose(pair, cp, hi) }, FALSE, not(valid))
}
