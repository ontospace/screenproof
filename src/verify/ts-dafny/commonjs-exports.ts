// CommonJS edges for contract modules. A call through `require` uses the source
// of the callee only if each export has one value for the life of the program.
import type { Expression, ObjectLiteralExpression } from "../../lang/ts"
import { unwrapExpr, type TsModule, type TsNode, type TsSourceFile } from "../ast-utils"
import { isJavaScript } from "./untyped-params"

/** A JavaScript file with no import or export syntax. Its exports are one mutable object. */
export const hasExportsObject = (ts: TsModule, sf: TsSourceFile): boolean =>
  isJavaScript(sf) &&
  !sf.statements.some(
    (n) =>
      ts.isImportDeclaration(n) ||
      ts.isExportDeclaration(n) ||
      ts.isExportAssignment(n) ||
      ((ts.isFunctionDeclaration(n) || ts.isClassDeclaration(n) || ts.isVariableStatement(n)) && n.modifiers?.some((mod) => mod.kind === ts.SyntaxKind.ExportKeyword))
  )

/** Literal specifiers of `require` calls in a JavaScript file. */
export const requireSpecifiers = (ts: TsModule, sf: TsSourceFile): string[] => [
  ...new Set(
    sf.imports.flatMap((n) => {
      const call = n.parent
      return ts.isStringLiteralLike(n) && ts.isCallExpression(call) && ts.isIdentifier(call.expression) && call.expression.text === "require" ? [n.text] : []
    })
  ),
]

const isModuleExports = (ts: TsModule, n: Expression): boolean =>
  ts.isPropertyAccessExpression(n) && ts.isIdentifier(n.expression) && n.expression.text === "module" && n.name.text === "exports"

/** An assignment target that publishes a value. It does not change the binding of that value. */
export const isExportTarget = (ts: TsModule, n: Expression): boolean =>
  isModuleExports(ts, n) || (ts.isPropertyAccessExpression(n) && ((ts.isIdentifier(n.expression) && n.expression.text === "exports") || isModuleExports(ts, n.expression)))

/** The object in a top-level `module.exports = { ... }` statement. */
export const isExportLiteral = (ts: TsModule, literal: TsNode): literal is ObjectLiteralExpression => {
  const assign = literal.parent
  return (
    ts.isObjectLiteralExpression(literal) &&
    ts.isBinaryExpression(assign) &&
    assign.right === literal &&
    isModuleExports(ts, assign.left) &&
    ts.isExpressionStatement(assign.parent)
  )
}

/** True when every use of `module` and `exports` is one top-level assignment to
 * one name. A second assignment, a computed name or an escape makes it false. */
export const hasStableExports = (ts: TsModule, sf: TsSourceFile): boolean => {
  const names = new Set<string>()
  const accepted = new Set<TsNode>()
  let whole = 0
  for (const stmt of sf.statements) {
    if (!ts.isExpressionStatement(stmt)) continue
    const e = unwrapExpr(ts, stmt.expression)
    if (!ts.isBinaryExpression(e) || e.operatorToken.kind !== ts.SyntaxKind.EqualsToken || !ts.isPropertyAccessExpression(e.left)) continue
    const target = e.left
    const owner = target.expression
    if (isModuleExports(ts, target)) {
      whole++
      accepted.add(target.expression)
    } else if (ts.isIdentifier(owner) && owner.text === "exports") {
      if (names.has(target.name.text)) return false
      names.add(target.name.text)
      accepted.add(owner)
    } else if (isModuleExports(ts, owner) && ts.isPropertyAccessExpression(owner)) {
      if (names.has(target.name.text)) return false
      names.add(target.name.text)
      accepted.add(owner.expression)
    }
  }
  if (whole > 1 || (whole === 1 && names.size > 0)) return false
  let stable = true
  const visit = (n: TsNode): void => {
    if (ts.isIdentifier(n) && (n.text === "module" || n.text === "exports") && !accepted.has(n)) {
      const property = ts.isPropertyAccessExpression(n.parent) && n.parent.name === n
      if (!property) stable = false
    }
    if (stable) ts.forEachChild(n, visit)
  }
  visit(sf)
  return stable
}

/** A read of one named property. A write, a delete or a computed name can change the object. */
const isPropertyRead = (ts: TsModule, object: TsNode): boolean => {
  const access = object.parent
  if (!ts.isPropertyAccessExpression(access) || access.expression !== object) return false
  const use = access.parent
  if (ts.isDeleteExpression(use) || ts.isPostfixUnaryExpression(use)) return false
  if (ts.isPrefixUnaryExpression(use)) return use.operator !== ts.SyntaxKind.PlusPlusToken && use.operator !== ts.SyntaxKind.MinusMinusToken
  if (!ts.isBinaryExpression(use) || use.left !== access) return true
  return use.operatorToken.kind < ts.SyntaxKind.FirstAssignment || use.operatorToken.kind > ts.SyntaxKind.LastAssignment
}

export interface ModuleEscapes {
  /** Modules whose exports object this file can change or give to other code. */
  readonly specifiers: ReadonlySet<string>
  /** `require` is an ordinary value here, so the file can load any module. */
  readonly all: boolean
}

/** Find each exports object that a JavaScript file uses for more than property reads. */
export const escapingModules = (ts: TsModule, sf: TsSourceFile): ModuleEscapes => {
  const specifiers = new Set<string>()
  const handles = new Map<string, Set<string>>()
  const handle = (name: string, spec: string) => handles.set(name, (handles.get(name) ?? new Set()).add(spec))
  const bindings = new Set<TsNode>()
  let all = false
  const visitRequire = (n: TsNode): void => {
    const call = n.parent
    if (ts.isPropertyAccessExpression(call) && (call.name === n || call.name.text === "main" || call.name.text === "resolve")) return
    const [arg] = ts.isCallExpression(call) && call.expression === n ? call.arguments : []
    if (!arg || !ts.isStringLiteralLike(arg)) {
      all = true
      return
    }
    const use = call.parent
    if (ts.isExpressionStatement(use) || isPropertyRead(ts, call)) return
    if (ts.isVariableDeclaration(use) && use.initializer === call) {
      if (ts.isObjectBindingPattern(use.name)) return
      if (ts.isIdentifier(use.name)) {
        handle(use.name.text, arg.text)
        bindings.add(use.name)
        return
      }
    }
    specifiers.add(arg.text)
  }
  const collect = (n: TsNode): void => {
    if (ts.isIdentifier(n) && n.text === "require") visitRequire(n)
    if (ts.isImportDeclaration(n) && n.importClause && ts.isStringLiteralLike(n.moduleSpecifier)) {
      const named = n.importClause.namedBindings
      for (const name of [n.importClause.name, named && ts.isNamespaceImport(named) ? named.name : undefined]) {
        if (!name) continue
        handle(name.text, n.moduleSpecifier.text)
        bindings.add(name)
      }
    }
    ts.forEachChild(n, collect)
  }
  collect(sf)
  // Match by name. A shadowed name can only add an escape.
  const uses = (n: TsNode): void => {
    const specs = ts.isIdentifier(n) ? handles.get(n.text) : undefined
    const property = ts.isPropertyAccessExpression(n.parent) && n.parent.name === n
    const called = ts.isCallExpression(n.parent) && n.parent.expression === n
    if (specs && !property && !called && !bindings.has(n) && !isPropertyRead(ts, n)) for (const spec of specs) specifiers.add(spec)
    ts.forEachChild(n, uses)
  }
  if (handles.size > 0) ts.forEachChild(sf, uses)
  return { specifiers, all }
}
