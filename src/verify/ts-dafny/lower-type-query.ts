import type { TsModule } from "../ast-utils"
import { typeReferenceScope, typeReferenceSource, type TypeEnv } from "./lower-types"

export const findConstInit = (ts: TsModule, sf: import("../ast-utils").TsSourceFile, name: string): import("../../lang/ts").Expression | undefined => {
  let value: import("../../lang/ts").Expression | undefined
  for (const stmt of sf.statements) {
    if (!ts.isVariableStatement(stmt) || (stmt.declarationList.flags & ts.NodeFlags.Const) === 0) continue
    for (const d of stmt.declarationList.declarations) {
      if (!ts.isIdentifier(d.name) || d.name.text !== name || d.initializer === undefined || d.type !== undefined) continue
      let init = d.initializer
      while (ts.isParenthesizedExpression(init) || ts.isSatisfiesExpression(init)) init = init.expression
      if (ts.isAsExpression(init) && ts.isTypeReferenceNode(init.type) && ts.isIdentifier(init.type.typeName) && init.type.typeName.text === "const") {
        init = init.expression
      } else if (!ts.isStringLiteral(init) && !ts.isNoSubstitutionTemplateLiteral(init) && !ts.isNumericLiteral(init)) {
        continue
      }
      if (value !== undefined) return undefined
      value = init
    }
  }
  return value
}

/** Recover literal TypeScript values in a same-file const assertion without
 * treating a separate variable or unrelated declaration as that binding. */
export const queriedConst = (ts: TsModule, query: import("../../lang/ts").TypeQueryNode, env: TypeEnv): import("../../lang/ts").Expression | undefined => {
  if (!ts.isIdentifier(query.exprName)) return undefined
  const sf = typeReferenceSource(query, env)
  // A top-level declaration cannot establish the meaning of a shadowed local.
  for (let parent: import("../../lang/ts").Node | undefined = typeReferenceScope(query, env); parent !== undefined && !ts.isSourceFile(parent); parent = parent.parent) {
    if (ts.isFunctionLike(parent) || ts.isBlock(parent) || ts.isModuleBlock(parent)) return undefined
  }
  return findConstInit(ts, sf, query.exprName.text)
}

export const constLiteral = (ts: TsModule, node: import("../../lang/ts").Expression): string | number | boolean | undefined => {
  if (ts.isStringLiteral(node) || ts.isNoSubstitutionTemplateLiteral(node)) return node.text
  if (ts.isNumericLiteral(node)) return Number(node.text)
  if (node.kind === ts.SyntaxKind.TrueKeyword || node.kind === ts.SyntaxKind.FalseKeyword) return node.kind === ts.SyntaxKind.TrueKeyword
  if (ts.isPrefixUnaryExpression(node) && node.operator === ts.SyntaxKind.MinusToken && ts.isNumericLiteral(node.operand)) return -Number(node.operand.text)
  return undefined
}

/** Expand a same-file or imported `as const` array literal, following spreads
 * and literal identifier bindings with cycle detection. */
export const constArrayLiterals = (
  ts: TsModule,
  sf: import("../ast-utils").TsSourceFile,
  array: import("../../lang/ts").ArrayLiteralExpression,
  seen: ReadonlySet<string> = new Set(),
  resolveConst?: TypeEnv["resolveConstInit"]
): (string | number | boolean)[] | undefined => {
  const lookup = (name: string): { readonly sf: import("../ast-utils").TsSourceFile; readonly expr: import("../../lang/ts").Expression } | undefined => {
    const local = findConstInit(ts, sf, name)
    if (local !== undefined) return { sf, expr: local }
    return resolveConst?.(sf, name)
  }
  const out: (string | number | boolean)[] = []
  for (const elem of array.elements) {
    if (ts.isSpreadElement(elem)) {
      if (!ts.isIdentifier(elem.expression)) return undefined
      const key = `${sf.fileName}#${elem.expression.text}`
      if (seen.has(key)) return undefined
      const nested = lookup(elem.expression.text)
      if (!nested || !ts.isArrayLiteralExpression(nested.expr)) return undefined
      const expanded = constArrayLiterals(ts, nested.sf, nested.expr, new Set([...seen, key]), resolveConst)
      if (!expanded) return undefined
      out.push(...expanded)
      continue
    }
    const lit = constLiteral(ts, elem)
    if (lit !== undefined) {
      out.push(lit)
      continue
    }
    if (ts.isIdentifier(elem)) {
      const resolved = lookup(elem.text)
      const val = resolved ? constLiteral(ts, resolved.expr) : undefined
      if (val !== undefined) {
        out.push(val)
        continue
      }
    }
    return undefined
  }
  return out
}
