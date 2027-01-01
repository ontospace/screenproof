// JavaScript functions can omit every type. A contract then takes an input type
// only from JSDoc, from the checker, or from a `typeof` precondition.
import { syntaxErrorsOf } from "../../lang/ts"
import { parseSource } from "../../lang/ts/client"
import { languageOf } from "../../lang/registry"
import { unwrapExpr, type TsExpression, type TsModule, type TsSourceFile } from "../ast-utils"
import type { FnNode } from "./lower-stmt-decls"
import { PRIM_BOOL, PRIM_INT, PRIM_REAL, PRIM_STRING, UNKNOWN_TYPE } from "./lower-types"
import type { ContractDirective, IrType } from "./types"

type Scalar = "number" | "string" | "boolean"
const scalars: ReadonlySet<string> = new Set<Scalar>(["number", "string", "boolean"])

export const isJavaScript = (sf: TsSourceFile): boolean => languageOf(sf.fileName)?.id === "js"

const scalarType = (kind: Scalar, real: boolean): IrType => (kind === "string" ? PRIM_STRING : kind === "boolean" ? PRIM_BOOL : real ? PRIM_REAL : PRIM_INT)

const scalarOf = (type: IrType): Scalar | undefined => {
  if (type.kind !== "prim" || type.runtime === "bigint") return undefined
  if (type.name === "int" || type.name === "real" || type.name === "nat") return "number"
  return type.name === "bool" ? "boolean" : type.name === "string" ? "string" : undefined
}

const conjuncts = (ts: TsModule, expr: TsExpression): TsExpression[] => {
  const e = unwrapExpr(ts, expr)
  return ts.isBinaryExpression(e) && e.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken ? [...conjuncts(ts, e.left), ...conjuncts(ts, e.right)] : [e]
}

const guardOf = (ts: TsModule, expr: TsExpression): { readonly name: string; readonly kind: Scalar } | undefined => {
  if (!ts.isBinaryExpression(expr)) return undefined
  const op = expr.operatorToken.kind
  if (op !== ts.SyntaxKind.EqualsEqualsEqualsToken && op !== ts.SyntaxKind.EqualsEqualsToken) return undefined
  const [query, text] = ts.isTypeOfExpression(expr.left) ? [expr.left, expr.right] : [expr.right, expr.left]
  if (!ts.isTypeOfExpression(query) || !ts.isIdentifier(query.expression) || !ts.isStringLiteralLike(text) || !scalars.has(text.text)) return undefined
  return { name: query.expression.text, kind: text.text as Scalar }
}

interface Precondition {
  readonly directive: ContractDirective
  readonly parts: readonly { readonly text: string; readonly guard?: { readonly name: string; readonly kind: Scalar } }[]
}

export interface TypeofGuards {
  readonly typeOf: (name: string, real: boolean) => IrType
  /** Preconditions without the guards that the parameter types already state. */
  readonly remaining: (typeOf: (name: string) => IrType | undefined) => readonly ContractDirective[]
}

/** Read `typeof x === "number"` conjuncts from the preconditions of a JavaScript function. */
export const typeofGuards = async (ts: TsModule, sf: TsSourceFile, requires: readonly ContractDirective[]): Promise<TypeofGuards> => {
  const rows: Precondition[] = []
  for (const directive of requires) {
    const whole = { directive, parts: [{ text: directive.expr }] }
    const source = isJavaScript(sf) && directive.expr.includes("typeof") ? await parseSource(`${sf.fileName}.requires.ts`, `(${directive.expr}\n)`) : undefined
    const stmt = source?.statements[0]
    if (!source || source.statements.length !== 1 || !stmt || !ts.isExpressionStatement(stmt) || syntaxErrorsOf(source).length > 0) {
      rows.push(whole)
      continue
    }
    rows.push({
      directive,
      parts: conjuncts(ts, stmt.expression).map((part) => {
        const guard = guardOf(ts, part)
        return { text: part.getText(), ...(guard ? { guard } : {}) }
      }),
    })
  }
  const guards = rows.flatMap((row) => row.parts.flatMap((part) => part.guard ?? []))
  return {
    typeOf: (name, real) => {
      const kinds = new Set(guards.filter((g) => g.name === name).map((g) => g.kind))
      return kinds.size === 1 ? scalarType([...kinds][0]!, real) : UNKNOWN_TYPE
    },
    remaining: (typeOf) =>
      rows.flatMap(({ directive, parts }) => {
        const open = parts.filter(({ guard }) => {
          const type = guard && typeOf(guard.name)
          return !type || scalarOf(type) !== guard.kind
        })
        if (open.length === parts.length) return [directive]
        return open.length === 0 ? [] : [{ ...directive, expr: open.map((part) => `(${part.text})`).join(" && ") }]
      }),
  }
}

/** Result type of a JavaScript body whose inputs have known scalar types. The
 * rules are those of the JavaScript operators. Any other form stays unknown. */
export const scalarResult = (ts: TsModule, fn: FnNode, inputs: ReadonlyMap<string, IrType>, real: boolean): IrType => {
  const kind = (expr: TsExpression): Scalar | undefined => {
    const e = unwrapExpr(ts, expr)
    if (ts.isNumericLiteral(e)) return "number"
    if (ts.isStringLiteralLike(e) || ts.isTemplateExpression(e)) return "string"
    if (e.kind === ts.SyntaxKind.TrueKeyword || e.kind === ts.SyntaxKind.FalseKeyword) return "boolean"
    if (ts.isIdentifier(e)) {
      const type = inputs.get(e.text)
      return type && scalarOf(type)
    }
    if (ts.isConditionalExpression(e)) return same(kind(e.whenTrue), kind(e.whenFalse))
    if (ts.isPrefixUnaryExpression(e)) {
      if (e.operator === ts.SyntaxKind.ExclamationToken) return "boolean"
      return kind(e.operand) === "number" ? "number" : undefined
    }
    if (!ts.isBinaryExpression(e)) return undefined
    const [a, b] = [kind(e.left), kind(e.right)]
    switch (e.operatorToken.kind) {
      case ts.SyntaxKind.PlusToken:
        return a === "string" || b === "string" ? (a && b ? "string" : undefined) : a === "number" && b === "number" ? "number" : undefined
      case ts.SyntaxKind.MinusToken:
      case ts.SyntaxKind.AsteriskToken:
      case ts.SyntaxKind.SlashToken:
      case ts.SyntaxKind.PercentToken:
        return a === "number" && b === "number" ? "number" : undefined
      case ts.SyntaxKind.LessThanToken:
      case ts.SyntaxKind.LessThanEqualsToken:
      case ts.SyntaxKind.GreaterThanToken:
      case ts.SyntaxKind.GreaterThanEqualsToken:
      case ts.SyntaxKind.EqualsEqualsToken:
      case ts.SyntaxKind.EqualsEqualsEqualsToken:
      case ts.SyntaxKind.ExclamationEqualsToken:
      case ts.SyntaxKind.ExclamationEqualsEqualsToken:
        return "boolean"
      case ts.SyntaxKind.AmpersandAmpersandToken:
      case ts.SyntaxKind.BarBarToken:
        return same(a, b)
      default:
        return undefined
    }
  }
  const same = (a: Scalar | undefined, b: Scalar | undefined) => (a === b ? a : undefined)
  const { body } = fn
  if (!body) return UNKNOWN_TYPE
  const returned: (Scalar | undefined)[] = []
  let ends = true
  if (ts.isBlock(body)) {
    // Locals and nested blocks need the checker. Accept guard clauses and a final return.
    for (const stmt of body.statements) {
      const inner = ts.isIfStatement(stmt) && !stmt.elseStatement ? stmt.thenStatement : stmt
      const exit = ts.isBlock(inner) && inner.statements.length === 1 ? inner.statements[0]! : inner
      if (!ts.isReturnStatement(exit) || !exit.expression) return UNKNOWN_TYPE
      returned.push(kind(exit.expression))
    }
    const last = body.statements.at(-1)
    ends = last !== undefined && ts.isReturnStatement(last)
  } else returned.push(kind(body))
  const first = returned[0]
  return ends && first && returned.every((k) => k === first) ? scalarType(first, real) : UNKNOWN_TYPE
}

/** Tell the user which JSDoc tag makes a contract on untyped JavaScript provable. */
export const missingTypeReason = (ts: TsModule, sf: TsSourceFile, fn: FnNode, name: string, params: readonly IrType[], result: IrType): string | undefined => {
  if (!isJavaScript(sf)) return undefined
  const index = fn.parameters.findIndex((p, i) => p.type === undefined && params[i]?.kind === "unknown")
  const param = fn.parameters[index]
  if (param) {
    const label = ts.isIdentifier(param.name) ? param.name.text : `argument ${index + 1}`
    return `The parameter "${label}" of "${name}" has no type. Add a JSDoc type such as \`@param {number} ${label}\`.`
  }
  return fn.type === undefined && result.kind === "unknown" ? `The result of "${name}" has no type. Add a JSDoc type such as \`@returns {number}\`.` : undefined
}
