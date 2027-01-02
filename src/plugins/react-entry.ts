import { forEachChildAsync } from "../lang/ts/async"
import type { Node, Expression, Identifier } from "../lang/ts"
import { unwrapExpr } from "../verify/ast-utils"
import type { DataflowProgram } from "../verify/ts-dataflow"

export interface Mount {
  readonly root: string
  readonly file: string
}

/** Follow immutable bindings back to react-dom. A method called render on
 * an unrelated object does not make its argument an application root. */
export const findMountedRoots = async (program: DataflowProgram, paths: readonly string[]): Promise<Mount[]> => {
  const { ts, checker } = program
  const roots: Mount[] = []
  const sourceOf = async (id: Identifier): Promise<{ from: string; name: string } | undefined> => {
    const decl = (await checker.getSymbolAtLocation(id))?.declarations?.[0]
    if (!decl) return undefined
    let parent: Node = decl
    while (parent.parent && !ts.isImportDeclaration(parent)) parent = parent.parent
    if (!ts.isImportDeclaration(parent) || !ts.isStringLiteralLike(parent.moduleSpecifier)) return undefined
    const from = parent.moduleSpecifier.text
    if (ts.isImportSpecifier(decl)) return { from, name: (decl.propertyName ?? decl.name).text }
    if (ts.isNamespaceImport(decl) || ts.isImportClause(decl)) return { from, name: "*" }
    return undefined
  }
  const binding = async (expr: Expression, seen = new Set<Node>()): Promise<Expression> => {
    const e = unwrapExpr(ts, expr)
    if (!ts.isIdentifier(e)) return e
    const decl = (await checker.getSymbolAtLocation(e))?.declarations?.[0]
    if (!decl || seen.has(decl) || !ts.isVariableDeclaration(decl) || !decl.initializer || !ts.isVariableDeclarationList(decl.parent) || !(decl.parent.flags & ts.NodeFlags.Const))
      return e
    seen.add(decl)
    return await binding(decl.initializer, seen)
  }
  const dom = async (expr: Expression): Promise<string | undefined> => {
    const e = await binding(expr)
    const ref = ts.isPropertyAccessExpression(e) ? await binding(e.expression) : e
    const value = ts.isIdentifier(ref) ? await sourceOf(ref) : undefined
    if (!value || !["react-dom/client", "react-dom"].includes(value.from)) return undefined
    if (ts.isPropertyAccessExpression(e)) return value.name === "*" ? e.name.text : undefined
    return value.name
  }
  const root = async (expr: Expression, file: string): Promise<void> => {
    const e = await binding(expr)
    if (ts.isJsxFragment(e)) {
      for (const c of e.children) if (ts.isJsxElement(c) || ts.isJsxSelfClosingElement(c)) await root(c, file)
      return
    }
    const item = ts.isJsxElement(e) ? e.openingElement : ts.isJsxSelfClosingElement(e) ? e : undefined
    if (!item) return
    const tag = item.tagName
    const sym = await program.symbolOf(tag)
    const decl = sym?.declarations?.[0]
    if (decl && (ts.isFunctionDeclaration(decl) || ts.isVariableDeclaration(decl)) && decl.name && ts.isIdentifier(decl.name)) {
      roots.push({ root: decl.name.text, file: decl.getSourceFile().fileName.replace(/^\//, "") })
      return
    }
    if (ts.isJsxElement(e)) {
      const local = ts.isIdentifier(tag) ? await sourceOf(tag) : undefined
      const ns = ts.isPropertyAccessExpression(tag) && ts.isIdentifier(tag.expression) ? await sourceOf(tag.expression) : undefined
      // StrictMode does not change the provider environment.
      if ((local?.from === "react" && local.name === "StrictMode") || (ns?.from === "react" && ts.isPropertyAccessExpression(tag) && tag.name.text === "StrictMode"))
        for (const c of e.children) if (ts.isJsxElement(c) || ts.isJsxSelfClosingElement(c)) await root(c, file)
    }
  }
  for (const file of paths) {
    const sf = program.getSourceFile(file)
    if (!sf) continue
    const walk = async (node: Node): Promise<void> => {
      if (ts.isCallExpression(node)) {
        const callee = await binding(node.expression)
        const method = await dom(callee)
        if (method === "render" || method === "hydrate" || method === "hydrateRoot") {
          const child = node.arguments[method === "hydrateRoot" ? 1 : 0]
          if (child) await root(child, file)
        } else if (ts.isPropertyAccessExpression(callee) && callee.name.text === "render" && node.arguments[0]) {
          const owner = await binding(callee.expression)
          if (ts.isCallExpression(owner) && (await dom(owner.expression)) === "createRoot") await root(node.arguments[0], file)
        }
      }
      await forEachChildAsync(node, walk)
    }
    await walk(sf)
  }
  return roots
}
