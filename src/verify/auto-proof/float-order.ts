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
const unit = NUMBER_ORDER_UNIT
const ordered = (x: string, y: string) => `(and (distinct ${x} ${nan}) (distinct ${y} ${nan}))`
const relation = { eq: "=", lt: "<", le: "<=", gt: ">", ge: ">=" } as const

// The integer part occupies whole units. The fractional part is strictly
// less than a unit. Reflection handles negatives, including subnormals.
// Both infinity codes are multiples of a unit and remain unchanged.
const truncate = (x: string) => {
  return `(ite (= ${x} ${nan}) ${nan} (* ${unit} (ite (< ${x} 0) (- (div (- ${x}) ${unit})) (div ${x} ${unit}))))`
}

// The rank of x lies between whole multiples of the unit for floor(x)
// and ceil(x), even when x is a negative subnormal. If an integral
// offset keeps both endpoints exactly representable, monotonicity of
// binary64 rounding puts the result in the translated interval.
const encloseOffset = (x: string, offset: number, result: string): string | undefined => {
  const limit = 2 ** 52
  if (!Number.isInteger(offset) || Math.abs(offset) > limit) return
  const domain = `(and (distinct ${x} ${nan}) (<= ${rank(-limit)} ${x}) (<= ${x} ${rank(limit)}))`
  const lower = `(+ ${rank(offset)} (* ${unit} (div ${x} ${unit})))`
  const upper = `(- ${rank(offset)} (* ${unit} (div (- ${x}) ${unit})))`
  return `(assert (=> ${domain} (and (<= ${lower} ${result}) (<= ${result} ${upper}))))`
}

// A right shift always produces a bounded integer. In the non-wrapping,
// nonnegative range the operation is exactly floor(x / scale), including
// fractional x. Outside that range use only the global output interval.
const rightShift = (x: string, scale: unknown, unsigned: boolean, result: string): string[] | undefined => {
  if (typeof scale !== "number" || scale < 1 || scale > 2 ** 31 || !Number.isInteger(Math.log2(scale)) || 2 ** Math.log2(scale) !== scale) return
  const min = unsigned ? 0 : -(2 ** 31)
  const max = unsigned ? 2 ** 32 - 1 : 2 ** 31 - 1
  const exact = `(and (distinct ${x} ${nan}) (<= 0 ${x}) (<= ${x} ${rank(max)}))`
  return [
    `(assert (and (= (mod ${result} ${unit}) 0) (<= ${rank(min / scale)} ${result}) (<= ${result} ${rank(Math.floor(max / scale))})))`,
    `(assert (=> ${exact} (= ${result} (* ${unit} (div ${x} ${unit * BigInt(scale)})))))`,
  ]
}

/** Project the violation and its path to ordered ranks. The caller
 * checks feasibility separately in the original model. */
export const encodeFloatOrder = (facts: readonly Term[], goal: Term, compareRanks = false): string | undefined => {
  if (goal.kind !== "op") return
  const ids = new Map<Term, string>()
  const definitions: string[] = []
  const constraints: string[] = []
  const offsets: [string, number, string][] = []
  let usedProjection = false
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
      case "same":
        if (args[0]!.sort === "Bool") return `(= ${x} ${y})`
        // Object.is implies equal ranks. At zero the sign remains free.
        constraints.push(`(assert (=> ${id} (= ${x} ${y})))`, `(assert (=> (and (= ${x} ${y}) (distinct ${x} 0)) ${id}))`)
        return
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
        usedProjection = true
        return truncate(x)
      case "signedShift":
      case "unsignedShift": {
        const bounds = rightShift(x, constOf(args[1]), op === "unsignedShift", id)
        if (bounds) {
          usedProjection = true
          constraints.push(...bounds)
        }
        return
      }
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
        offsets.push([value, offset, id])
        return
      }
      default:
        return
    }
  }
  const target = emit(goal)
  if (!usedProjection && !compareRanks) return
  const assumptions = facts.map((fact) => `(assert ${emit(fact)})`)
  for (const args of offsets) {
    const bounds = encloseOffset(...args)
    if (bounds) constraints.push(bounds)
  }
  return ["(set-logic QF_LIA)", ...definitions, ...constraints, ...assumptions, "; @goal", `(assert ${target})`, "(check-sat)"].join("\n")
}
