// Lowers a contract expression to a JavaScript condition. The shared contract parser reads the text.
import { parseContractExpr, type ContractExprCtx } from "../verify/ts-dafny/contract-expr"
import type { IrExpr } from "../verify/ts-dafny/types"

export interface RuntimeContract {
  /** JavaScript text, or undefined when the contract has no runtime form. */
  readonly code?: string
  readonly unsupported?: string
  readonly hasFraction: boolean
  /** Names that the contract compares as numbers. */
  readonly numeric: ReadonlySet<string>
}

// The dot cannot be in a name, so a method call stays different from a function call.
const context: ContractExprCtx = {
  usePrelude: () => undefined,
  lowerIntrinsic: async () => undefined,
  lowerMethod: async (target, method, args) => ({ kind: "call", name: `.${method}`, args: [target, ...args] }),
}

/** A comment cannot parse as a part of the contract, so the longest prefix that parses is the contract. */
const parseWithoutComment = async (source: string): Promise<IrExpr> => {
  const parts = source.split("//")
  for (let count = parts.length; count > 0; count -= 1) {
    const parsed = await parseContractExpr(parts.slice(0, count).join("//"), context)
    if (parsed.kind !== "raw") return parsed
  }
  return { kind: "raw", code: source }
}

class NoRuntimeForm extends Error {}
const reject = (construct: string): never => {
  throw new NoRuntimeForm(construct)
}

const isPostfix = ({ kind }: IrExpr): boolean => kind === "var" || kind === "field" || kind === "index" || kind === "call" || kind === "seq" || kind === "string"
const operand = (expr: IrExpr): string => (expr.kind === "binop" || expr.kind === "unop" || expr.kind === "ternary" ? `(${print(expr)})` : print(expr))
const receiver = (expr: IrExpr): string => (isPostfix(expr) ? print(expr) : `(${print(expr)})`)
const list = (items: readonly IrExpr[]): string => items.map(print).join(", ")

const printCall = (name: string, args: readonly IrExpr[]): string => {
  const [first, second] = args
  if (name.startsWith(".")) return `${receiver(first!)}${name}(${list(args.slice(1))})`
  // The parser gives these names to the operators.
  if (name === "IntPow") return `(${operand(first!)} ** ${operand(second!)})`
  return name === "JsNullishCoalesce" ? `(${operand(first!)} ?? ${operand(second!)})` : `${name}(${list(args)})`
}

const printBinary = (op: string, left: string, right: string): string => {
  if (op === "==>") return `(!${left} || ${right})`
  if (op === "!in") return `!(${left} in ${right})`
  return op === "<==>" ? reject("<==>") : `${left} ${op === "==" ? "===" : op === "!=" ? "!==" : op} ${right}`
}

const print = (expr: IrExpr): string => {
  switch (expr.kind) {
    case "int":
      return expr.raw === undefined ? String(expr.value) : `${expr.raw}n`
    case "real":
    case "bool":
      return String(expr.value)
    case "string":
      return JSON.stringify(expr.value)
    case "null":
      return expr.isUndefined ? "undefined" : "null"
    case "var":
      return expr.name
    case "field":
      return `${receiver(expr.target)}${expr.access === "optional" ? "?." : "."}${expr.field}`
    case "index":
      return `${receiver(expr.target)}${expr.access === "optional" ? "?." : ""}[${print(expr.index)}]`
    case "seq":
      return `[${list(expr.elems)}]`
    case "unop":
      return `${expr.op}${operand(expr.expr)}`
    case "ternary":
      return `${operand(expr.cond)} ? ${operand(expr.thenExpr)} : ${operand(expr.elseExpr)}`
    case "call":
      return printCall(expr.name, expr.args)
    case "binop":
      // `!(a) || (b)` needs parentheses around a name too, so that each side stays one operand.
      return expr.op === "==>" ? printBinary(expr.op, `(${print(expr.left)})`, `(${print(expr.right)})`) : printBinary(expr.op, operand(expr.left), operand(expr.right))
    case "quant":
    case "old":
      return reject("forall/exists/old")
    case "len":
      return reject("|...|")
    case "result":
      return reject("\\result")
    case "set":
      return reject("{...}")
    default:
      return reject("unsupported syntax")
  }
}

const childrenOf = (expr: IrExpr): readonly IrExpr[] =>
  Object.values(expr).flatMap((value: unknown) =>
    (Array.isArray(value) ? (value as unknown[]) : [value]).filter((item): item is IrExpr => typeof item === "object" && item !== null && "kind" in item)
  )

const ARITHMETIC = new Set(["+", "-", "*", "/", "%"])
const ORDER = new Set(["<", "<=", ">", ">="])

const addNumbers = (expr: IrExpr, out: Set<string>): void => {
  if (expr.kind === "var") out.add(expr.name)
  else if (expr.kind === "unop" && expr.op === "-") addNumbers(expr.expr, out)
  else if (expr.kind === "binop" && ARITHMETIC.has(expr.op)) for (const side of [expr.left, expr.right]) addNumbers(side, out)
}

/** A string or a bigint literal. A comparison with it does not compare numbers. */
const isOtherOrder = (expr: IrExpr): boolean => expr.kind === "string" || (expr.kind === "int" && expr.raw !== undefined)

const inspect = (expr: IrExpr, numeric: Set<string>): boolean => {
  if (expr.kind === "binop" && ORDER.has(expr.op) && !isOtherOrder(expr.left) && !isOtherOrder(expr.right)) for (const side of [expr.left, expr.right]) addNumbers(side, numeric)
  return childrenOf(expr).reduce((found, child) => inspect(child, numeric) || found, expr.kind === "real")
}

export const lowerRuntimeContract = async (source: string): Promise<RuntimeContract> => {
  const expr = await parseWithoutComment(source)
  const numeric = new Set<string>()
  const hasFraction = inspect(expr, numeric)
  try {
    return { code: print(expr), hasFraction, numeric }
  } catch (error) {
    if (!(error instanceof NoRuntimeForm)) throw error
    return { unsupported: error.message, hasFraction, numeric }
  }
}
