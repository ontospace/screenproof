import type { TsModule } from "../ast-utils"
import { typeReferenceScope, typeReferenceSource, type TypeEnv } from "./lower-types"

/** Recover literal TypeScript values in a same-file const assertion without
 * treating a separate variable or unrelated declaration as that binding. */
export const queriedConst = (ts: TsModule, query: import("../../lang/ts").TypeQueryNode, env: TypeEnv): import("../../lang/ts").Expression | undefined => {
  if (!ts.isIdentifier(query.exprName)) return undefined
  const name = query.exprName.text
  const sf = typeReferenceSource(query, env)
  // A top-level declaration cannot establish the meaning of a shadowed local.
  for (let parent: import("../../lang/ts").Node | undefined = typeReferenceScope(query, env); parent !== undefined && !ts.isSourceFile(parent); parent = parent.parent) {
    if (ts.isFunctionLike(parent) || ts.isBlock(parent) || ts.isModuleBlock(parent)) return undefined
  }
  let value: import("../../lang/ts").Expression | undefined
  for (const stmt of sf.statements) {
    if (!ts.isVariableStatement(stmt) || (stmt.declarationList.flags & ts.NodeFlags.Const) === 0) continue
    for (const d of stmt.declarationList.declarations) {
      if (!ts.isIdentifier(d.name) || d.name.text !== name || d.initializer === undefined || d.type !== undefined) continue
      let init = d.initializer
      while (ts.isParenthesizedExpression(init)) init = init.expression
      if (!ts.isAsExpression(init) || !ts.isTypeReferenceNode(init.type) || !ts.isIdentifier(init.type.typeName) || init.type.typeName.text !== "const") continue
      if (value !== undefined) return undefined
      value = init.expression
    }
  }
  return value
}

export const constLiteral = (ts: TsModule, node: import("../../lang/ts").Expression): string | number | boolean | undefined => {
  if (ts.isStringLiteral(node) || ts.isNoSubstitutionTemplateLiteral(node)) return node.text
  if (ts.isNumericLiteral(node)) return Number(node.text)
  if (node.kind === ts.SyntaxKind.TrueKeyword || node.kind === ts.SyntaxKind.FalseKeyword) return node.kind === ts.SyntaxKind.TrueKeyword
  if (ts.isPrefixUnaryExpression(node) && node.operator === ts.SyntaxKind.MinusToken && ts.isNumericLiteral(node.operand)) return -Number(node.operand.text)
  return undefined
}
