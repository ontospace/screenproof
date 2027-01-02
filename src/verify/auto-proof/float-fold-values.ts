// A filter predicate and a later projection are evaluated on the same
// element. One symbolic value per declared field preserves aliases,
// duplicate items and all Float64 values, including subnormals and NaN.
import type { ArrowFunction, ClassDeclaration, Identifier } from "../../lang/ts"
import { unwrapExpr, type TsExpression, type TsNode } from "../ast-utils"
import { symbolCell, type FloatModel } from "./float-model"
import { literal, not, term, type Term } from "./float-terms"
import { literalNumber, singleValue } from "./float-fold-sites"

export const itemProjection = (m: FloatModel) => {
  const { ts: t } = m
  const stored = new Map<TsNode, Term>()
  const active = new Set<TsNode>()
  const read = async (expr: TsExpression, item: Identifier, cls?: ClassDeclaration): Promise<Term | undefined> => {
    const e = unwrapExpr(t, expr)
    const c = literalNumber(m, e)
    if (c !== undefined) return literal(c)
    if (e.kind === t.SyntaxKind.TrueKeyword || e.kind === t.SyntaxKind.FalseKeyword) return literal(e.kind === t.SyntaxKind.TrueKeyword)
    if (t.isPrefixUnaryExpression(e) && e.operator === t.SyntaxKind.ExclamationToken) {
      const v = await read(e.operand, item, cls)
      if (v?.sort === "Bool") return not(v)
      return
    }
    if (t.isBinaryExpression(e)) {
      const a = await read(e.left, item, cls),
        b = await read(e.right, item, cls)
      if (!a || !b || a.sort !== b.sort) return
      const op = e.operatorToken.getText()
      if (a.sort === "Bool") return op === "&&" ? term("and", a, b) : op === "||" ? term("or", a, b) : undefined
      const code = ({ ">": "gt", ">=": "ge", "<": "lt", "<=": "le", "===": "eq", "!==": "eq", "+": "plus", "-": "minus", "*": "times" } as const)[op as ">"]
      if (code) return op === "!==" ? not(term(code, a, b)) : term(code, a, b)
      return
    }
    const same = async (x: TsExpression) => (cls ? x.kind === t.SyntaxKind.ThisKeyword : t.isIdentifier(x) && (await symbolCell(m, x)) === (await symbolCell(m, item)))
    if (t.isCallExpression(e) && !e.questionDotToken && !e.arguments.length && t.isPropertyAccessExpression(e.expression) && !e.expression.questionDotToken) {
      if (!(await same(e.expression.expression))) return
      const owner = cls ?? (await m.prog.checker.getTypeAtLocation(item)).getSymbol()?.valueDeclaration
      if (!owner || !t.isClassDeclaration(owner) || owner.heritageClauses?.length || t.getDecorators(owner)?.length || owner.getSourceFile().isDeclarationFile) return
      const method = (await m.prog.symbolOf(e.expression.name))?.valueDeclaration
      if (
        !method ||
        !t.isMethodDeclaration(method) ||
        method.parent !== owner ||
        !method.body ||
        method.body.statements.length !== 1 ||
        method.parameters.length ||
        method.asteriskToken ||
        active.has(method) ||
        t.getDecorators(method)?.length ||
        t.getCombinedModifierFlags(method) & (t.ModifierFlags.Static | t.ModifierFlags.Async)
      )
        return
      const ret = method.body.statements[0]!
      if (!t.isReturnStatement(ret) || !ret.expression) return
      active.add(method)
      const answer = await read(ret.expression, item, owner)
      active.delete(method)
      return answer
    }
    if (t.isPropertyAccessExpression(e) && !e.questionDotToken && (await same(e.expression))) {
      const field = (await m.prog.symbolOf(e.name))?.valueDeclaration
      if (!field) return
      if (t.isParameter(field)) {
        if (!cls || !t.isConstructorDeclaration(field.parent) || field.parent.parent !== cls || !t.isParameterPropertyDeclaration(field, field.parent)) return
      } else if (cls ? !t.isPropertyDeclaration(field) || field.parent !== cls : !t.isPropertySignature(field)) return
      if (t.canHaveDecorators(field) && t.getDecorators(field)?.length) return
      const existing = stored.get(field)
      if (existing) return existing
      const type = await m.prog.checker.getTypeAtLocation(e)
      const sort = type.flags & t.TypeFlags.NumberLike ? "Float64" : type.flags & t.TypeFlags.BooleanLike ? "Bool" : undefined
      if (!sort) return
      const value = m.fresh(e.name.text, sort, false)
      stored.set(field, value)
      return value
    }
    if (!cls && t.isIdentifier(e) && (await same(e)) && (await m.prog.isNumericType(e))) {
      const key = item.getSourceFile()
      const value = stored.get(key) ?? m.fresh("selected number", "Float64", false)
      stored.set(key, value)
      return value
    }
  }
  return async (arrow: ArrowFunction, node?: TsExpression) => {
    const p = arrow.parameters[0]?.name
    if (!node && t.isBlock(arrow.body) && (!arrow.body.statements.length || !t.isReturnStatement(arrow.body.statements[0]!))) return
    const expr = node ?? singleValue(m, arrow)
    if (!p || !t.isIdentifier(p) || !expr) return
    return await read(expr, p)
  }
}
