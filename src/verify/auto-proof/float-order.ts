// Projection for comparisons across rounded offsets and ToInteger.
// Each rank represents the numerical order of a JS Number. Signed
// zeros coincide, so sign-sensitive operators receive an unconstrained
// result. Every concrete assignment has an image. Only UNSAT transfers.
import { NUMBER_ORDER_NAN, NUMBER_ORDER_UNIT, numberOrderCode } from "../ts-dafny/number-order"
import { constOf, type Term } from "./float-terms"

const rank = (n: number) => {
  const code = numberOrderCode(n)
  return code < 0n ? `(- ${-code})` : String(code)
}
const nan = String(NUMBER_ORDER_NAN)
const ordered = (x: string, y: string) => `(and (distinct ${x} ${nan}) (distinct ${y} ${nan}))`
const relation = { eq: "=", lt: "<", le: "<=", gt: ">", ge: ">=" } as const

// The integer part occupies whole units. The fractional part is strictly
// less than a unit. Reflection handles negatives, including subnormals.
// Both infinity codes are multiples of a unit and remain unchanged.
const truncate = (x: string) => {
  const unit = NUMBER_ORDER_UNIT
  return `(ite (= ${x} ${nan}) ${nan} (* ${unit} (ite (< ${x} 0) (- (div (- ${x}) ${unit})) (div ${x} ${unit}))))`
}

/** Project the violation and its path to ordered ranks. The caller
 * checks feasibility separately in the original model. */
export const encodeFloatOrder = (facts: readonly Term[], goal: Term): string | undefined => {
  if (goal.kind !== "op") return
  const ids = new Map<Term, string>()
  const definitions: string[] = []
  const constraints: string[] = []
  let usedTruncation = false
  const emit = (node: Term): string => {
    if (node.kind === "literal") return typeof node.value === "number" ? rank(node.value) : String(node.value)
    const prev = ids.get(node)
    if (prev) return prev
    const id = "order" + ids.size
    ids.set(node, id)
    const sort = node.sort === "Bool" ? "Bool" : "Int"
    const body = node.kind === "op" ? expression(node, id) : undefined
    definitions.push(body === undefined ? `(declare-const ${id} ${sort})` : `(define-fun ${id} () ${sort} ${body})`)
    return id
  }
  const expression = (node: Extract<Term, { kind: "op" }>, id: string): string | undefined => {
    const { op, args } = node
    const x = emit(args[0]!)
    const y = args[1] ? emit(args[1]) : ""
    switch (op) {
      case "and":
      case "or":
        return `(${op} ${x} ${y})`
      case "not":
        return `(not ${x})`
      case "chooseBool":
      case "chooseNum":
        return `(ite ${x} ${y} ${emit(args[2]!)})`
      case "nan":
        return `(= ${x} ${nan})`
      case "zero":
        return `(= ${x} 0)`
      case "lt":
      case "le":
      case "gt":
      case "ge":
      case "eq":
        return `(and ${ordered(x, y)} (${relation[op]} ${x} ${y}))`
      case "min":
      case "max":
        return `(ite ${ordered(x, y)} (ite (${op === "min" ? "<" : ">"} ${x} ${y}) ${x} ${y}) ${nan})`
      case "trunc":
        usedTruncation = true
        return truncate(x)
      case "plus":
      case "minus": {
        const leftConstant = op === "plus" && args[0]!.kind === "literal"
        const c = constOf(args[leftConstant ? 0 : 1])
        if (typeof c !== "number" || !Number.isFinite(c)) return
        const value = leftConstant ? y : x
        const offset = op === "plus" ? c : -c
        if (offset === 0) return value
        // Adding a finite offset preserves NaN and cannot move in the
        // opposite direction. Rounding can make the two values equal.
        constraints.push(`(assert (= (= ${id} ${nan}) (= ${value} ${nan})))`)
        constraints.push(`(assert (=> (distinct ${value} ${nan}) (${offset > 0 ? ">=" : "<="} ${id} ${value})))`)
        return
      }
      default:
        return
    }
  }
  const target = emit(goal)
  if (!usedTruncation) return
  const assumptions = facts.map((fact) => `(assert ${emit(fact)})`)
  return ["(set-logic QF_LIA)", ...definitions, ...constraints, ...assumptions, "; @goal", `(assert ${target})`, "(check-sat)"].join("\n")
}
