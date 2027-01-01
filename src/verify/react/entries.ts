// Select work only. Every diagnostic is decided downstream from the executed
// render, commits, effects, resources or a transition query.
import { unwrapExpr, type TsExpression, type TsNode, type TsSourceFile } from "../ast-utils"
import type { Component, Fn, Runtime } from "./model"
import { HOOKS, isHookName, REACT_FAMILY, JSX_RUNTIMES } from "./bindings"

type Program = Runtime["program"]
const candidates = new WeakMap<Program, WeakMap<TsSourceFile, Component[]>>()
const exportsOf = (p: Program, expr: TsExpression, seen = new Set<TsNode>()): string | undefined => {
  const { ts } = p
  const x = unwrapExpr(ts, expr)
  if (seen.has(x)) return
  seen.add(x)
  if (ts.isPropertyAccessExpression(x)) return exportsOf(p, x.expression, seen) === "*" ? x.name.text : undefined
  if (!ts.isIdentifier(x)) return
  const sym = p.symbolOf(x)
  const d = sym?.valueDeclaration ?? sym?.declarations?.[0]
  if (!d) return x.text === "React" ? "*" : x.text
  if (ts.isVariableDeclaration(d) && d.initializer) return exportsOf(p, d.initializer, seen)
  if (ts.isBindingElement(d) && ts.isVariableDeclaration(d.parent.parent) && d.parent.parent.initializer && exportsOf(p, d.parent.parent.initializer, seen) === "*")
    return (d.propertyName ?? d.name).getText()
  let decl: TsNode = d
  while (decl.parent && !ts.isSourceFile(decl.parent) && !ts.isImportDeclaration(decl)) decl = decl.parent
  if (!ts.isImportDeclaration(decl) || !ts.isStringLiteralLike(decl.moduleSpecifier)) return
  const imported = ts.isImportSpecifier(d) ? (d.propertyName ?? d.name).text : "*"
  if (REACT_FAMILY.has(decl.moduleSpecifier.text) || JSX_RUNTIMES.has(decl.moduleSpecifier.text) || isHookName(imported)) return imported
  return
}

const entries = (p: Program, file: TsSourceFile) => {
  const { ts } = p
  const out: Component[] = []
  const visited = new Set<Fn>()
  const environment = file.statements.some(
    (s) =>
      ts.isImportDeclaration(s) &&
      !s.importClause?.isTypeOnly &&
      ts.isStringLiteral(s.moduleSpecifier) &&
      (REACT_FAMILY.has(s.moduleSpecifier.text) || JSX_RUNTIMES.has(s.moduleSpecifier.text))
  )
  const wrapped = (raw: TsExpression): Fn | undefined => {
    const node = unwrapExpr(ts, raw)
    if (ts.isArrowFunction(node) || ts.isFunctionExpression(node)) return node
    if (!ts.isCallExpression(node) || !node.arguments.length) return
    const name = exportsOf(p, node.expression)
    if (name === "memo" || name === "forwardRef") return wrapped(node.arguments[0]!)
    return
  }
  const isJsx = (n: TsNode) => ts.isJsxElement(n) || ts.isJsxSelfClosingElement(n) || ts.isJsxFragment(n)
  const add = (name: string, node: TsNode, fn: Fn | undefined) => {
    if (!fn?.body || visited.has(fn)) return
    const upper = name.charAt(0) >= "A" && name.charAt(0) <= "Z"
    if (!upper && !isHookName(name) && file.languageVariant !== ts.LanguageVariant.JSX && !environment) return
    let render = false,
      hook = false
    const visit = (n: TsNode): void => {
      if (render || ts.isTypeNode(n)) return
      if (isJsx(n)) {
        render = true
        return
      }
      if (ts.isCallExpression(n)) {
        const k = exportsOf(p, n.expression)
        if (k === "createElement" || k === "jsx" || k === "jsxs" || k === "jsxDEV") {
          render = true
          return
        }
        if (k && (HOOKS.has(k) || isHookName(k))) hook = true
        if (ts.isIdentifier(n.expression) && isHookName(n.expression.text)) hook = true
      }
      ts.forEachChild(n, visit)
    }
    visit(fn.body)
    if (render || ((upper || isHookName(name)) && (environment || hook))) {
      visited.add(fn)
      out.push({ name, node, fn })
    }
  }
  const walk = (n: TsNode): void => {
    if (ts.isFunctionLike(n) || ts.isTypeNode(n) || ts.isClassLike(n)) return
    if (ts.isPropertyAssignment(n) && ts.isIdentifier(n.name)) add(n.name.text, n, wrapped(n.initializer))
    ts.forEachChild(n, walk)
  }
  for (const stmt of file.statements) {
    if (ts.isFunctionDeclaration(stmt)) add(stmt.name?.text ?? "DefaultExport", stmt, stmt)
    if (ts.isVariableStatement(stmt)) {
      for (const d of stmt.declarationList.declarations)
        if (ts.isIdentifier(d.name) && d.initializer) {
          add(d.name.text, d, wrapped(d.initializer))
          if (environment || file.languageVariant === ts.LanguageVariant.JSX) walk(d.initializer)
        }
    }
    if (ts.isExportAssignment(stmt)) add("DefaultExport", stmt, wrapped(stmt.expression))
  }
  return out
}

export const findComponents = (p: Program, file: TsSourceFile): Component[] => {
  let cache = candidates.get(p)
  if (!cache) {
    cache = new WeakMap()
    candidates.set(p, cache)
  }
  let group = cache.get(file)
  if (!group) {
    group = entries(p, file)
    cache.set(file, group)
  }
  return group
}
