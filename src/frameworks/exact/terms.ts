import type { RouteCondition } from "../../check/routing/condition"
import { dafnyString } from "../expo/proof"
import type { Datum, FlowRuntime, Primitive } from "../expo/source-values"

export type ScalarType = "boolean" | "string" | "number" | "bigint" | "null" | "undefined"
export interface ExactParameter {
  readonly key: string
  readonly label: string
  readonly types: readonly ScalarType[]
  /** A finite type annotation bound, for example a union of literal identifiers. */
  readonly literals?: readonly Primitive[]
}

export type ExactTerm =
  | { readonly kind: "input"; readonly name: string }
  | { readonly kind: "scalar"; readonly value: Primitive }
  | { readonly kind: "not"; readonly operand: ExactTerm }
  | { readonly kind: "truth" | "nullish"; readonly operand: ExactTerm }
  | { readonly kind: "logic"; readonly op: "and" | "or"; readonly operands: readonly ExactTerm[] }
  | { readonly kind: "compare"; readonly op: "===" | "!==" | "<" | "<=" | ">" | ">="; readonly left: ExactTerm; readonly right: ExactTerm }

export const termInput = (name: string): ExactTerm => ({ kind: "input", name })
export const termLiteral = (value: Primitive): ExactTerm => ({ kind: "scalar", value })
export const termNot = (operand: ExactTerm): ExactTerm => ({ kind: "not", operand })
export const termTruth = (operand: ExactTerm): ExactTerm => ({ kind: "truth", operand })
export const termEq = (left: ExactTerm, right: ExactTerm): ExactTerm => ({ kind: "compare", op: "===", left, right })
export const truthTerm = termLiteral(true)

export const termsIn = (term: ExactTerm): readonly string[] => {
  switch (term.kind) {
    case "input":
      return [term.name]
    case "not":
    case "truth":
    case "nullish":
      return termsIn(term.operand)
    case "logic":
      return term.operands.flatMap(termsIn)
    case "compare":
      return [...termsIn(term.left), ...termsIn(term.right)]
    case "scalar":
      return []
  }
}

/** Number equality is lowered by the IEEE-754 encoding itself, including NaN and signed zero. */
const bits = (value: number): string => {
  const bytes = new DataView(new ArrayBuffer(8))
  bytes.setFloat64(0, value)
  return bytes.getBigUint64(0).toString()
}

export const encodeExactScalar = (value: Primitive): string => {
  if (value === undefined) return "ExactUndefined"
  if (value === null) return "ExactNull"
  if (typeof value === "boolean") return `ExactBoolean(${value})`
  if (typeof value === "string") return `ExactText(${dafnyString(value)})`
  if (typeof value === "number") return `ExactNumber(${bits(value)})`
  return `ExactBigInt(${value})`
}

const scalarTestName: Record<ScalarType, string> = {
  boolean: "ExactBoolean",
  string: "ExactText",
  number: "ExactNumber",
  bigint: "ExactBigInt",
  null: "ExactNull",
  undefined: "ExactUndefined",
}

export const parameterTypeGuard = (param: ExactParameter, symbol: string): string => {
  if (param.literals !== undefined) return param.literals.map((value) => `${symbol} == ${encodeExactScalar(value)}`).join(" || ") || "false"
  return (
    param.types.map((type) => (type === "number" ? `(${symbol}.ExactNumber? && 0 <= ${symbol}.bits < 18446744073709551616)` : `${symbol}.${scalarTestName[type]}?`)).join(" || ") ||
    "false"
  )
}

export const emitExactTerm = (term: ExactTerm, names: ReadonlyMap<string, string>, predicate = true): string => {
  if (term.kind === "input") {
    const variable = names.get(term.name)
    if (variable === undefined) throw new Error(`No symbolic binding for ${term.name}`)
    return predicate ? `ExactTruth(${variable})` : variable
  }
  if (term.kind === "scalar")
    return predicate && typeof term.value === "boolean" ? String(term.value) : predicate ? `ExactTruth(${encodeExactScalar(term.value)})` : encodeExactScalar(term.value)
  const emit = (value: ExactTerm, bool = true) => emitExactTerm(value, names, bool)
  let result: string
  switch (term.kind) {
    case "not":
      result = `!(${emit(term.operand)})`
      break
    case "truth":
      result = emit(term.operand)
      break
    case "nullish":
      result = `ExactNullish(${emit(term.operand, false)})`
      break
    case "logic":
      result = `(${term.operands.map((operand) => emit(operand)).join(term.op === "and" ? " && " : " || ")})`
      break
    case "compare": {
      const left = emit(term.left, false),
        right = emit(term.right, false)
      if (term.op === "===" || term.op === "!==") result = `${term.op === "!==" ? "!" : ""}ExactEqual(${left}, ${right})`
      else if (term.op === "<" || term.op === ">") result = `ExactLess(${term.op === "<" ? `${left}, ${right}` : `${right}, ${left}`})`
      else result = `(ExactEqual(${left}, ${right}) || ExactLess(${term.op === "<=" ? `${left}, ${right}` : `${right}, ${left}`}))`
    }
  }
  return predicate ? result : `ExactBoolean(${result})`
}

export const datumExactTerm = (runtime: FlowRuntime, datum: Datum): ExactTerm | undefined => {
  if (datum.kind === "literal") return termLiteral(datum.value)
  if (datum.kind === "symbolic") return termInput(datum.key)
  if (datum.kind === "condition") return flowExactTerm(runtime, datum.value)
  return undefined
}

export const flowExactTerm = (runtime: FlowRuntime, condition: RouteCondition): ExactTerm | undefined => {
  if (condition.kind === "constant") return termLiteral(condition.value)
  if (condition.kind === "equals") return termEq(termInput(condition.key), termLiteral(condition.value))
  if (condition.kind === "not") {
    const operand = flowExactTerm(runtime, condition.operand)
    return operand === undefined ? undefined : termNot(operand)
  }
  if (condition.kind === "and" || condition.kind === "or") {
    const operands = condition.operands.map((operand) => flowExactTerm(runtime, operand))
    return operands.some((operand) => operand === undefined) ? undefined : { kind: "logic", op: condition.kind, operands: operands as ExactTerm[] }
  }
  if (condition.kind !== "input") return undefined
  const test = runtime.tests.get(condition.key)
  if (test === undefined) return undefined
  if (test.kind === "compare") {
    const left = datumExactTerm(runtime, test.left),
      right = datumExactTerm(runtime, test.right)
    if (left === undefined || right === undefined) return undefined
    if (test.op === "==" || test.op === "!=") {
      const nil = left.kind === "scalar" && left.value == null ? right : right.kind === "scalar" && right.value == null ? left : undefined
      if (nil === undefined) return undefined
      const term: ExactTerm = { kind: "nullish", operand: nil }
      return test.op === "==" ? term : termNot(term)
    }
    if (test.op === "===" || test.op === "!==" || test.op === "<" || test.op === "<=" || test.op === ">" || test.op === ">=") {
      return { kind: "compare", op: test.op, left, right }
    }
    return undefined
  }
  const operand = datumExactTerm(runtime, test.arg)
  return operand === undefined ? undefined : { kind: test.kind, operand }
}

export const evalExactTerm = (term: ExactTerm, inputs: ReadonlyMap<string, Primitive>): Primitive => {
  switch (term.kind) {
    case "input":
      return inputs.get(term.name)
    case "scalar":
      return term.value
    case "not":
      return !evalExactTerm(term.operand, inputs)
    case "truth":
      return Boolean(evalExactTerm(term.operand, inputs))
    case "nullish":
      return evalExactTerm(term.operand, inputs) == null
    case "logic":
      return term.op === "and" ? term.operands.every((item) => Boolean(evalExactTerm(item, inputs))) : term.operands.some((item) => Boolean(evalExactTerm(item, inputs)))
    case "compare": {
      const left = evalExactTerm(term.left, inputs),
        right = evalExactTerm(term.right, inputs)
      if (term.op === "===") return left === right
      if (term.op === "!==") return left !== right
      if (!(typeof left === "number" && typeof right === "number") && !(typeof left === "bigint" && typeof right === "bigint")) return false
      if (term.op === "<") return left < right
      if (term.op === "<=") return left <= right
      if (term.op === ">") return left > right
      return left >= right
    }
  }
}
