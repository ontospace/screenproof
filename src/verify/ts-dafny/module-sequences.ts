import { forEachChildAsync } from "../../lang/ts/async"
import { unwrapExpr, type TsModule, type TsSourceFile, type TsNode, type TsExpression } from "../ast-utils"
import { memberUses } from "./module-enum-reads"
import { declarationKey } from "./module-symbols"
import type { IntrinsicRef } from "./intrinsic-bindings"

type Declaration = import("../../lang/ts").VariableDeclaration
const reads = new Set(["includes", "indexOf", "lastIndexOf", "at", "slice", "join"])

const readOnlyParam = (ts: TsModule, writes: (n: TsNode) => boolean, fn: import("../../lang/ts").FunctionLikeDeclaration, index: number): boolean => {
  const param = fn.parameters[index]
  if (!param || !ts.isIdentifier(param.name) || param.dotDotDotToken || !fn.body) return false
  const name = param.name.text
  let safe = true
  const check = (node: TsNode): void => {
    if (!safe || ts.isTypeNode(node)) return
    if (ts.isFunctionLike(node) && node !== fn) {
      safe = false
      return
    }
    if (ts.isIdentifier(node) && node.text === name) {
      const p = node.parent
      if (p === param) return
      if (ts.isPropertyAccessExpression(p) && p.name === node) return
      if (ts.isPropertyAccessExpression(p) && p.expression === node && !writes(p)) return
      safe = false
      return
    }
    ts.forEachChild(node, check)
  }
  check(fn.body)
  return safe
}

const readOnlyTupleAlias = (ts: TsModule, writes: (n: TsNode) => boolean, decl: import("../../lang/ts").VariableDeclaration): boolean => {
  if (!ts.isIdentifier(decl.name)) return false
  const name = decl.name.text
  const stmt = decl.parent.parent
  const scope = ts.isVariableStatement(stmt) && stmt.parent ? stmt.parent : undefined
  if (!scope) return false
  let safe = true
  const check = (node: TsNode): void => {
    if (!safe || ts.isTypeNode(node)) return
    if (ts.isIdentifier(node) && node.text === name) {
      if (node === decl.name) return
      const p = node.parent
      if (ts.isPropertyAccessExpression(p) && p.name === node) return
      if (ts.isElementAccessExpression(p) && p.expression === node && !writes(p)) return
      if (
        ts.isVariableDeclaration(p) &&
        p.initializer === node &&
        ts.isArrayBindingPattern(p.name) &&
        p.name.elements.every((el) => ts.isOmittedExpression(el) || (ts.isBindingElement(el) && !el.dotDotDotToken && ts.isIdentifier(el.name)))
      )
        return
      if (
        ts.isBinaryExpression(p) &&
        (p.operatorToken.kind === ts.SyntaxKind.EqualsEqualsEqualsToken || p.operatorToken.kind === ts.SyntaxKind.ExclamationEqualsEqualsToken) &&
        ((p.left === node && ts.isIdentifier(p.right) && p.right.text === "undefined") || (p.right === node && ts.isIdentifier(p.left) && p.left.text === "undefined"))
      )
        return
      safe = false
      return
    }
    ts.forEachChild(node, check)
  }
  check(scope)
  return safe
}

/** A private literal is stable when there are no writes or escaping aliases.
 * A frozen literal may also be exported. The constant evaluator separately
 * requires every slot to contain a primitive, since freeze is shallow. */
export const immutableSequences = async (
  ts: TsModule,
  sf: TsSourceFile,
  binding: (e: TsExpression) => string | undefined | Promise<string | undefined>,
  intrinsic?: (e: TsExpression) => IntrinsicRef | undefined | Promise<IntrinsicRef | undefined>
) => {
  const candidates = new Map<string, Declaration>()
  const arrays = new Map<Declaration, readonly TsExpression[]>()
  if (!ts.isExternalModule(sf)) return arrays
  for (const stmt of sf.statements) {
    if (!ts.isVariableStatement(stmt) || !(stmt.declarationList.flags & ts.NodeFlags.Const)) continue
    for (const d of stmt.declarationList.declarations) {
      if (!ts.isIdentifier(d.name) || !d.initializer) continue
      const source = unwrapExpr(ts, d.initializer)
      const call = ts.isCallExpression(source) && !source.questionDotToken && source.arguments.length === 1 ? source : undefined
      const ref = call && (await intrinsic?.(call.expression))
      const frozen = call && ref?.owner === "Object" && ref.member === "freeze"
      const isExported = Boolean(stmt.modifiers?.some((m) => m.kind === ts.SyntaxKind.ExportKeyword))
      if (!frozen && isExported) continue
      const init = frozen ? unwrapExpr(ts, call.arguments[0]!) : source
      if (!ts.isArrayLiteralExpression(init) || !init.elements.length || init.elements.some((e) => ts.isOmittedExpression(e) || ts.isSpreadElement(e))) continue
      const hasTuples = init.elements.some((e) => ts.isArrayLiteralExpression(unwrapExpr(ts, e)))
      // Object.freeze is shallow, so exported tuple arrays can still have inner elements mutated externally.
      if (hasTuples && isExported) continue
      if (!frozen || hasTuples) candidates.set(d.name.text, d)
      arrays.set(d, init.elements)
    }
  }
  const { valueUse, writes } = memberUses(ts)
  const observed = (node: TsNode, hasTuples: boolean) => {
    const use = valueUse(node)
    const member = use.parent
    if (ts.isForOfStatement(member)) return member.expression === use && !hasTuples
    if (ts.isElementAccessExpression(member) && member.expression === use) {
      if (writes(member)) return false
      const access = valueUse(member)
      const parent = access.parent
      // A dynamic method call (e.g. xs[k]()) could receive the original
      // array as its this argument, even across a type assertion.
      if (ts.isCallExpression(parent) && parent.expression === access) return false
      if (ts.isTaggedTemplateExpression(parent) && parent.tag === access) return false
      if (!hasTuples) return true
      if (ts.isElementAccessExpression(parent) && parent.expression === access && !writes(parent)) return true
      if (ts.isVariableDeclaration(parent) && parent.initializer === access) return readOnlyTupleAlias(ts, writes, parent)
      return false
    }
    if (!ts.isPropertyAccessExpression(member) || member.expression !== use || writes(member)) return false
    if (member.name.text === "length") return true
    if (hasTuples) return false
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
      const hasTuples = arrays.get(d)!.some((e) => ts.isArrayLiteralExpression(unwrapExpr(ts, e)))
      if (site === undefined || (site === declarationKey(d) && !observed(node, hasTuples))) arrays.delete(d)
      return
    }
    await forEachChildAsync(node, visit)
  }
  if (arrays.size) await visit(sf)
  return arrays
}

/** Private, non-escaping, non-mutated object literals (or `Object.freeze({...})`).
 * Allows direct non-written property reads and passing to same-file functions
 * whose matching parameter only performs non-written property reads. */
export const immutableObjects = async (
  ts: TsModule,
  sf: TsSourceFile,
  binding: (e: TsExpression) => string | undefined | Promise<string | undefined>,
  intrinsic?: (e: TsExpression) => IntrinsicRef | undefined | Promise<IntrinsicRef | undefined>
): Promise<Map<Declaration, import("../../lang/ts").ObjectLiteralExpression>> => {
  const candidates = new Map<string, Declaration>()
  const objects = new Map<Declaration, import("../../lang/ts").ObjectLiteralExpression>()
  const localFns = new Map<string, { readonly fn: import("../../lang/ts").FunctionLikeDeclaration; readonly declKey: string }>()
  if (!ts.isExternalModule(sf)) return objects
  for (const stmt of sf.statements) {
    if (ts.isFunctionDeclaration(stmt) && stmt.name) localFns.set(stmt.name.text, { fn: stmt, declKey: declarationKey(stmt) })
    if (!ts.isVariableStatement(stmt)) continue
    const isConst = (stmt.declarationList.flags & ts.NodeFlags.Const) !== 0
    for (const d of stmt.declarationList.declarations) {
      if (!ts.isIdentifier(d.name) || !d.initializer) continue
      const source = unwrapExpr(ts, d.initializer)
      if (isConst && (ts.isArrowFunction(source) || ts.isFunctionExpression(source))) {
        localFns.set(d.name.text, { fn: source, declKey: declarationKey(d) })
        continue
      }
      if (!isConst) continue
      const call = ts.isCallExpression(source) && !source.questionDotToken && source.arguments.length === 1 ? source : undefined
      const ref = call && (await intrinsic?.(call.expression))
      const frozen = call && ref?.owner === "Object" && ref.member === "freeze"
      if (!frozen && stmt.modifiers?.some((m) => m.kind === ts.SyntaxKind.ExportKeyword)) continue
      const init = frozen ? unwrapExpr(ts, call.arguments[0]!) : source
      if (!ts.isObjectLiteralExpression(init) || !init.properties.length) continue
      if (init.properties.some((prop) => !ts.isPropertyAssignment(prop) || (!ts.isIdentifier(prop.name) && !ts.isStringLiteral(prop.name)))) continue
      if (!frozen) candidates.set(d.name.text, d)
      objects.set(d, init)
    }
  }
  const { valueUse, writes } = memberUses(ts)
  const observed = async (node: TsNode): Promise<boolean> => {
    const use = valueUse(node)
    const parent = use.parent
    if (ts.isPropertyAccessExpression(parent) && parent.expression === use && !writes(parent)) return true
    if (ts.isCallExpression(parent) && ts.isIdentifier(parent.expression)) {
      if (parent.arguments.some((a) => ts.isSpreadElement(a))) return false
      const argIndex = parent.arguments.indexOf(use as TsExpression)
      const entry = localFns.get(parent.expression.text)
      if (argIndex >= 0 && entry && (await binding(parent.expression)) === entry.declKey) return readOnlyParam(ts, writes, entry.fn, argIndex)
    }
    return false
  }
  const visit = async (node: TsNode): Promise<void> => {
    if (!objects.size || ts.isTypeNode(node) || ts.isImportDeclaration(node)) return
    if (ts.isIdentifier(node)) {
      const p = node.parent
      if (node.text === "eval") {
        objects.clear()
        return
      }
      const d = candidates.get(node.text)
      if (!d || node === d.name || !objects.has(d)) return
      if ((ts.isPropertyAccessExpression(p) && p.name === node) || (ts.isPropertyAssignment(p) && p.name === node)) return
      if (ts.isShorthandPropertyAssignment(p) || ts.isExportSpecifier(p)) {
        objects.delete(d)
        return
      }
      const site = await binding(node)
      if (site === undefined || (site === declarationKey(d) && !(await observed(node)))) objects.delete(d)
      return
    }
    await forEachChildAsync(node, visit)
  }
  if (objects.size) await visit(sf)
  return objects
}
