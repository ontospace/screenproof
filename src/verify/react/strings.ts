// Fold primitive string operations over the actual UTF-16 contents. No
// callback or user-defined coercion is invoked by this transition.
import { arrayValue } from "./bindings"
import { literal, type RunState, type Value } from "./model"
import { concrete } from "./values"

export const stringMember = (s: RunState, raw: Value, key: string, args: readonly Value[]): Value | undefined => {
  const v = concrete(raw)
  if (v.kind !== "literal" || typeof v.value !== "string") return
  const str = v.value
  const parts = args.map(concrete)
  if (!parts.every((x) => x.kind === "literal" && typeof x.value !== "bigint")) return
  const data = parts.map((x) => (x.kind === "literal" ? x.value : undefined))
  const first = data[0],
    second = data[1]
  const i = first === undefined ? 0 : Number(first)
  const j = second === undefined ? undefined : Number(second)
  switch (key) {
    case "split": {
      const out = first === undefined ? (j === undefined || j >>> 0 !== 0 ? [str] : []) : str.split(String(first), j)
      if (out.length <= 512) return arrayValue(s, out.map(literal))
      return
    }
    case "slice":
      return literal(str.slice(i, j))
    case "substring":
      return literal(str.substring(i, j))
    case "charAt":
      return literal(str.charAt(i))
    case "at":
      return literal(str.at(i))
    case "charCodeAt":
      return literal(str.charCodeAt(i))
    case "codePointAt":
      return literal(str.codePointAt(i))
    case "trim":
      return literal(str.trim())
    case "trimStart":
      return literal(str.trimStart())
    case "trimEnd":
      return literal(str.trimEnd())
    case "toLowerCase":
      return literal(str.toLowerCase())
    case "toUpperCase":
      return literal(str.toUpperCase())
    case "includes":
      return literal(str.includes(String(first), j))
    case "indexOf":
      return literal(str.indexOf(String(first), j))
    case "startsWith":
      return literal(str.startsWith(String(first), j))
    case "endsWith":
      return literal(str.endsWith(String(first), j))
    case "replace":
      return literal(str.replace(String(first), String(second)))
    case "concat":
      return literal(str.concat(...data.map(String)))
    default:
      return
  }
}
