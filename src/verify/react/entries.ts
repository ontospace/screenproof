// Select work only. Every diagnostic is decided downstream from the executed
// render, commits, effects, resources or a transition query.
import { forEachChildAsync } from "../../lang/ts/async"
import { isTypeOnlyImport } from "../../lang/ts/compat"
import { unwrapExpr, type TsExpression, type TsNode, type TsSourceFile } from "../ast-utils"
import type { Component, Fn, Runtime } from "./model"
import { HOOKS, isHookName, REACT_FAMILY, JSX_RUNTIMES } from "./bindings"

type Program = Runtime["program"]
const candidates = new WeakMap<Program, WeakMap<TsSourceFile, Component[]>>()
const exportsOf = async (p: Program, expr: TsExpression, seen = new Set<TsNode>()): Promise<string | undefined> => {
  const { ts } = p
  const x = unwrapExpr(ts, expr)
  if (seen.has(x)) return
  seen.add(x)
  if (ts.isPropertyAccessExpression(x)) return (await exportsOf(p, x.expression, seen)) === "*" ? x.name.text : undefined
  if (!ts.isIdentifier(x)) return
  const sym = await p.symbolOf(x)
  const d = sym?.valueDeclaration ?? sym?.declarations?.[0]
  if (!d) return x.text === "React" ? "*" : x.text
  if (ts.isVariableDeclaration(d) && d.initializer) return await exportsOf(p, d.initializer, seen)
  if (ts.isBindingElement(d) && ts.isVariableDeclaration(d.parent.parent) && d.parent.parent.initializer && (await exportsOf(p, d.parent.parent.initializer, seen)) === "*")
    return (d.propertyName ?? d.name!).getText()
  let decl: TsNode = d
  while (decl.parent && !ts.isSourceFile(decl.parent) && !ts.isImportDeclaration(decl)) decl = decl.parent
  if (!ts.isImportDeclaration(decl) || !ts.isStringLiteralLike(decl.moduleSpecifier)) return
  const imported = ts.isImportSpecifier(d) ? (d.propertyName ?? d.name).text : "*"
  if (REACT_FAMILY.has(decl.moduleSpecifier.text) || JSX_RUNTIMES.has(decl.moduleSpecifier.text) || isHookName(imported)) return imported
  return
}

const entries = async (p: Program, file: TsSourceFile) => {
  const { ts } = p
  const out: Component[] = []
  const visited = new Set<Fn>()
  const environment = file.statements.some(
    (s) =>
      ts.isImportDeclaration(s) &&
      !isTypeOnlyImport(s.importClause) &&
      ts.isStringLiteral(s.moduleSpecifier) &&
      (REACT_FAMILY.has(s.moduleSpecifier.text) || JSX_RUNTIMES.has(s.moduleSpecifier.text))
  )
  const wrapped = async (raw: TsExpression): Promise<Fn | undefined> => {
    const node = unwrapExpr(ts, raw)
    if (ts.isArrowFunction(node) || ts.isFunctionExpression(node)) return node
    if (!ts.isCallExpression(node) || !node.arguments.length) return
    const name = await exportsOf(p, node.expression)
    if (name === "memo" || name === "forwardRef") return await wrapped(node.arguments[0]!)
    return
  }
  const isJsx = (n: TsNode) => ts.isJsxElement(n) || ts.isJsxSelfClosingElement(n) || ts.isJsxFragment(n)
  const add = async (name: string, node: TsNode, fn: Fn | undefined) => {
    if (!fn?.body || visited.has(fn)) return
    const upper = name.charAt(0) >= "A" && name.charAt(0) <= "Z"
    if (!upper && !isHookName(name) && file.languageVariant !== ts.LanguageVariant.JSX && !environment) return
    let render = false,
      hook = false
    const visit = async (n: TsNode): Promise<void> => {
      if (render || ts.isTypeNode(n)) return
      if (isJsx(n)) {
        render = true
        return
      }
      if (ts.isCallExpression(n)) {
        const k = await exportsOf(p, n.expression)
        if (k === "createElement" || k === "jsx" || k === "jsxs" || k === "jsxDEV") {
          render = true
          return
        }
        if (k && (HOOKS.has(k) || isHookName(k))) hook = true
        if (ts.isIdentifier(n.expression) && isHookName(n.expression.text)) hook = true
      }
      await forEachChildAsync(n, visit)
    }
    await visit(fn.body)
    if (render || ((upper || isHookName(name)) && (environment || hook))) {
      visited.add(fn)
      out.push({ name, node, fn })
    }
  }
  const walk = async (n: TsNode): Promise<void> => {
    if (ts.isFunctionLike(n) || ts.isTypeNode(n) || ts.isClassLike(n)) return
    if (ts.isPropertyAssignment(n) && ts.isIdentifier(n.name)) await add(n.name.text, n, await wrapped(n.initializer))
    await forEachChildAsync(n, walk)
  }
  for (const stmt of file.statements) {
    if (ts.isFunctionDeclaration(stmt)) await add(stmt.name?.text ?? "DefaultExport", stmt, stmt)
    if (ts.isVariableStatement(stmt)) {
      for (const d of stmt.declarationList.declarations)
        if (ts.isIdentifier(d.name) && d.initializer) {
          await add(d.name.text, d, await wrapped(d.initializer))
          if (environment || file.languageVariant === ts.LanguageVariant.JSX) await walk(d.initializer)
        }
    }
    if (ts.isExportAssignment(stmt)) await add("DefaultExport", stmt, await wrapped(stmt.expression))
  }
  return out
}

export const findComponents = async (p: Program, file: TsSourceFile): Promise<Component[]> => {
  let cache = candidates.get(p)
  if (!cache) {
    cache = new WeakMap()
    candidates.set(p, cache)
  }
  let group = cache.get(file)
  if (!group) {
    group = await entries(p, file)
    cache.set(file, group)
  }
  return group
}
