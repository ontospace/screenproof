import { unwrapExpr, type TsExpression } from "../../ast-utils"
import type { DataflowProgram } from "../../ts-dataflow"
import { knownGlobal } from "./financial-model"

type Rational = readonly [numerator: bigint, denominator: bigint]
interface MoneyValue {
  readonly exact: Rational
  readonly js: number
}
const add = ([n, d]: Rational, [m, e]: Rational): Rational => [n * e + m * d, d * e]
const neg = ([n, d]: Rational): Rational => [-n, d]
const mul = ([n, d]: Rational, [m, e]: Rational): Rational => [n * m, d * e]
const divide = ([n, d]: Rational, [m, e]: Rational): Rational | undefined => (m === 0n ? undefined : m > 0n ? [n * e, d * m] : [-n * e, -d * m])
const floor = ([n, d]: Rational): bigint => (n < 0n ? (n - d + 1n) / d : n / d)

const decimal = (raw: string): Rational | undefined => {
  const num = Number(raw)
  if (!Number.isFinite(num)) return undefined
  const match = /^([+-]?)(\d*)(?:\.(\d*))?(?:e([+-]?\d+))?$/i.exec(raw)
  if (!match) return Number.isSafeInteger(num) ? [BigInt(num), 1n] : undefined
  const magnitude = BigInt(`${match[2]}${match[3] ?? ""}` || "0")
  const exponent = Number(match[4] ?? 0) - (match[3]?.length ?? 0)
  const n = match[1] === "-" ? -magnitude : magnitude
  return exponent >= 0 ? [n * 10n ** BigInt(exponent), 1n] : [n, 10n ** BigInt(-exponent)]
}

const represented = (num: number): Rational | undefined => {
  if (!Number.isFinite(num)) return undefined
  const bytes = new DataView(new ArrayBuffer(8))
  bytes.setFloat64(0, num, false)
  const bits = bytes.getBigUint64(0, false)
  const exp = Number((bits >> 52n) & 0x7ffn)
  const sign = bits >> 63n ? -1n : 1n
  const fraction = sign * ((bits & 0xfffffffffffffn) + (exp === 0 ? 0n : 0x10000000000000n))
  const shift = BigInt((exp || 1) - 1075)
  return shift >= 0n ? [fraction << shift, 1n] : [fraction, 1n << -shift]
}

const differs = (r: MoneyValue): boolean => {
  const actual = represented(r.js)
  return actual !== undefined && actual[0] * r.exact[1] !== r.exact[0] * actual[1]
}

export const checkRoundingWitness = async (
  prog: DataflowProgram,
  expression: TsExpression
): Promise<{
  readonly applicable: boolean
  readonly complete: boolean
  readonly witness?: string
}> => {
  const { ts } = prog
  const symbols = new Set<string>()
  let fractional = false
  let operation = false
  const interpret = async (raw: TsExpression, sample: ReadonlyMap<string, number>, depth = 0): Promise<MoneyValue | undefined> => {
    if (depth > 30) return undefined
    const node = unwrapExpr(ts, raw)
    if (ts.isNumericLiteral(node)) {
      const js = Number(node.text)
      if (Number.isFinite(js) && !Number.isInteger(js)) fractional = true
      const exact = decimal(node.text)
      return exact ? { js, exact } : undefined
    }
    if (ts.isIdentifier(node) || ts.isPropertyAccessExpression(node)) {
      const symbol = ts.isIdentifier(node) ? await prog.symbolOf(node) : undefined
      const dec = symbol?.valueDeclaration
      if (
        dec &&
        ts.isVariableDeclaration(dec) &&
        dec.initializer &&
        (dec.parent.flags & ts.NodeFlags.Const) !== 0 &&
        dec.getSourceFile() === node.getSourceFile() &&
        dec.getEnd() <= node.getStart()
      )
        return await interpret(dec.initializer, sample, depth + 1)
      const owner = ts.isPropertyAccessExpression(node) ? (await prog.symbolOf(node.expression))?.valueDeclaration : undefined
      if (((dec && (ts.isParameter(dec) || ts.isBindingElement(dec))) || (owner && ts.isParameter(owner))) && (await prog.isNumericType(node))) {
        const name = node.getText()
        symbols.add(name)
        const js = sample.get(name) ?? 1
        return { js, exact: decimal(String(js))! }
      }
    }
    if (ts.isPrefixUnaryExpression(node) && node.operator === ts.SyntaxKind.MinusToken) {
      const value = await interpret(node.operand, sample, depth + 1)
      return value ? { js: -value.js, exact: neg(value.exact) } : undefined
    }
    if (ts.isBinaryExpression(node)) {
      const lhs = await interpret(node.left, sample, depth + 1)
      const rhs = await interpret(node.right, sample, depth + 1)
      if (!lhs || !rhs) return undefined
      const op = node.operatorToken.getText()
      if (!["+", "-", "*", "/"].includes(op)) return undefined
      operation = true
      const exact = op === "+" ? add(lhs.exact, rhs.exact) : op === "-" ? add(lhs.exact, neg(rhs.exact)) : op === "*" ? mul(lhs.exact, rhs.exact) : divide(lhs.exact, rhs.exact)
      const js = op === "+" ? lhs.js + rhs.js : op === "-" ? lhs.js - rhs.js : op === "*" ? lhs.js * rhs.js : lhs.js / rhs.js
      return exact ? { js, exact } : undefined
    }
    if (
      ts.isCallExpression(node) &&
      ts.isPropertyAccessExpression(node.expression) &&
      ts.isIdentifier(node.expression.expression) &&
      (await knownGlobal(prog, node.expression.expression, "Math")) &&
      node.arguments.length === 1
    ) {
      const value = await interpret(node.arguments[0]!, sample, depth + 1)
      if (!value) return undefined
      const method = node.expression.name.text
      if (method === "round") return { js: Math.round(value.js), exact: [floor(add(value.exact, [1n, 2n])), 1n] }
      if (method === "floor") return { js: Math.floor(value.js), exact: [floor(value.exact), 1n] }
      if (method === "ceil") return { js: Math.ceil(value.js), exact: [-floor(neg(value.exact)), 1n] }
      if (method === "trunc") return { js: Math.trunc(value.js), exact: [value.exact[0] / value.exact[1], 1n] }
    }
    return undefined
  }

  const baseline = await interpret(expression, new Map())
  if (!operation || !fractional) return { applicable: false, complete: false }
  if (!baseline) return { applicable: true, complete: false }
  const samples = [1, 100, 5, 0.1, 101, 0.2, 1.005, 10.075, 0, -1, 10_000]
  for (const varied of symbols.size > 0 ? symbols : [""]) {
    for (const sample of varied ? samples : [0]) {
      const assignment = new Map([...symbols].map((name) => [name, name === varied ? sample : 1]))
      const value = await interpret(expression, assignment)
      if (value && differs(value)) {
        const args = [...assignment].map(([key, n]) => `${key}=${n}`).join(", ")
        return {
          applicable: true,
          complete: symbols.size === 0,
          witness: `${args ? `${args}: ` : ""}${expression.getText()} returns ${value.js}; exact decimal result ${value.exact[0]}/${value.exact[1]}.`,
        }
      }
    }
  }
  return { applicable: true, complete: symbols.size === 0 }
}
