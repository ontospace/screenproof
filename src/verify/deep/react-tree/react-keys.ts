import { isV4Uuid } from "../../react/evidence"
import { literal, type Element, type Value } from "../../react/model"
import { calc, concrete, valueKey } from "../../react/values"

const isNumeric = (v: Value): boolean => {
  if (v.kind === "literal") return typeof v.value === "number"
  if (v.kind === "atom") return v.type === "number"
  if (v.kind !== "calc") return false
  if (v.op === "+") return v.args.every((a) => isNumeric(concrete(a)))
  return ["-", "/", "*", "%", "abs", "floor", "ceil", "trunc", "|", "&", "^"].includes(v.op)
}
const isTextLeaf = (v: Value) => (v.kind === "literal" && typeof v.value === "string") || (v.kind === "atom" && v.type === "string")
export const keyOf = (node: Element): Value | undefined => {
  const entry = node.props.get("key")
  const raw = entry && concrete(entry)
  return raw === undefined || (raw.kind === "literal" && raw.value === undefined) ? undefined : calc("string", raw)
}

// React compares canonical JS strings. Numeric strings identify exactly the
// SameValueZero classes (including NaN and the two zeros). Normalize -0 by
// addition of +0 before posing that relation to the IEEE solver.
export const sameKey = (a: Value, b: Value): Value => {
  const unbox = (v: Value): Value => (v.kind === "calc" && v.op === "string" ? unbox(concrete(v.args[0]!)) : v)
  const left = unbox(a),
    right = unbox(b)
  // Cancel a common literal prefix or suffix only for concatenation.
  // Floating-point addition does not have this cancellation property.
  if (left.kind === "calc" && right.kind === "calc" && left.op === "+" && right.op === "+" && left.args.length === 2 && right.args.length === 2) {
    for (const i of [0, 1]) {
      const lhs = concrete(left.args[i]!),
        rhs = concrete(right.args[i]!)
      if (lhs.kind === "literal" && typeof lhs.value === "string" && rhs.kind === "literal" && lhs.value === rhs.value)
        return sameKey(calc("string", left.args[1 - i]!), calc("string", right.args[1 - i]!))
    }
  }
  if (isNumeric(left) && isNumeric(right)) return calc("same", calc("+", left, literal(0)), calc("+", right, literal(0)))
  for (const [value, other] of [
    [left, right],
    [right, left],
  ] as const) {
    if (value.kind !== "atom") continue
    if (value.intrinsic === "uuid-v4") {
      if ((other.kind === "atom" && other.type === "number") || (other.kind === "literal" && !isV4Uuid(String(other.value)))) return literal(false)
    }
    if (value.type === "number" && other.kind === "literal" && typeof other.value === "string") {
      const num = Number(other.value)
      if (String(num) !== other.value) return literal(false)
      return calc("same", calc("+", value, literal(0)), literal(num))
    }
  }
  if (isTextLeaf(left) && isTextLeaf(right)) return calc("same", left, right)
  if (left.kind === "atom" && right.kind === "atom" && left.type === "boolean" && right.type === "boolean") return calc("same", left, right)
  return calc("same", a, b)
}

/** Keys and element types on the entire path constrain state retention,
 * including keys on fragments and host nodes between component fibers. */
export const sameLineage = (a: readonly Element[], b: readonly Element[]): Value => {
  if (a.length !== b.length) return literal(false)
  let equal = literal(true)
  for (let i = 0; i < a.length; i++) {
    const x = a[i]!,
      y = b[i]!
    if (x.type && y.type ? valueKey(x.type) !== valueKey(y.type) : x.tag !== y.tag || x.type !== y.type) return literal(false)
    const left = keyOf(x),
      right = keyOf(y)
    if (!left || !right) {
      if (left !== right) return literal(false)
    } else equal = calc("and", equal, sameKey(left, right))
  }
  return equal
}
