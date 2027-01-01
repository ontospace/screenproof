import { forEachChildAsync } from "../../lang/ts/async"
import { unwrapExpr, type TsModule, type TsSourceFile, type TsNode, type TsExpression } from "../ast-utils"
import { memberUses } from "./module-enum-reads"
import { declarationKey } from "./module-symbols"

type Declaration = import("../../lang/ts").VariableDeclaration
const reads = new Set(["includes", "indexOf", "lastIndexOf", "at", "slice", "join"])

/** Only a private array literal with no writes or escaping aliases can serve
 * as a fixed sequence. This establishes the frame, not any user contract. */
export const immutableSequences = async (ts: TsModule, sf: TsSourceFile, binding: (e: TsExpression) => string | undefined | Promise<string | undefined>) => {
  const candidates = new Map<string, Declaration>()
  const arrays = new Map<Declaration, readonly TsExpression[]>()
  if (!ts.isExternalModule(sf)) return arrays
  for (const stmt of sf.statements) {
    if (!ts.isVariableStatement(stmt) || !(stmt.declarationList.flags & ts.NodeFlags.Const) || stmt.modifiers?.some((m) => m.kind === ts.SyntaxKind.ExportKeyword)) continue
    for (const d of stmt.declarationList.declarations) {
      if (!ts.isIdentifier(d.name) || !d.initializer) continue
      const init = unwrapExpr(ts, d.initializer)
      if (!ts.isArrayLiteralExpression(init) || !init.elements.length || init.elements.some((e) => ts.isOmittedExpression(e) || ts.isSpreadElement(e))) continue
      candidates.set(d.name.text, d)
      arrays.set(d, init.elements)
    }
  }
  const { valueUse, writes } = memberUses(ts)
  const observed = (node: TsNode) => {
    const use = valueUse(node)
    const member = use.parent
    if (ts.isForOfStatement(member)) return member.expression === use
    if (ts.isElementAccessExpression(member) && member.expression === use) {
      if (writes(member)) return false
      const access = valueUse(member)
      const parent = access.parent
      // A dynamic method call (e.g. xs[k]()) could receive the original
      // array as its this argument, even across a type assertion.
      return !(ts.isCallExpression(parent) && parent.expression === access) && !(ts.isTaggedTemplateExpression(parent) && parent.tag === access)
    }
    if (!ts.isPropertyAccessExpression(member) || member.expression !== use || writes(member)) return false
    if (member.name.text === "length") return true
    const access = valueUse(member)
    return reads.has(member.name.text) && ts.isCallExpression(access.parent) && access.parent.expression === access
  }
  const visit = async (node: TsNode): Promise<void> => {
    if (!arrays.size || ts.isTypeNode(node) || ts.isImportDeclaration(node)) return
    if (ts.isIdentifier(node)) {
      const p = node.parent
      if (node.text === "eval") {
        arrays.clear()
        return
      }
      const d = candidates.get(node.text)
      if (!d || node === d.name || !arrays.has(d)) return
      if ((ts.isPropertyAccessExpression(p) && p.name === node) || (ts.isPropertyAssignment(p) && p.name === node)) return
      if (ts.isShorthandPropertyAssignment(p) || ts.isExportSpecifier(p)) {
        arrays.delete(d)
        return
      }
      const site = await binding(node)
      if (site === undefined || (site === declarationKey(d) && !observed(node))) arrays.delete(d)
      return
    }
    await forEachChildAsync(node, visit)
  }
  if (arrays.size) await visit(sf)
  return arrays
}
