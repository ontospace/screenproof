import { forEachChildAsync } from "../../lang/ts/async"
import type { Identifier, Node, SourceFile } from "../../lang/ts"
import type { DataflowProgram } from "../ts-dataflow"
import { SYNTHETIC_LIB_PATH } from "../ts-dataflow/lib-source"
import { unwrapExpr } from "../ast-utils"
import type { Local } from "./values"

export type Entry = { site: Node; name: string; fn?: Local }
export const intrinsic = async (program: DataflowProgram, node: Identifier) =>
  ((await program.symbolOf(node))?.declarations ?? []).every((d) => d.getSourceFile().fileName === SYNTHETIC_LIB_PATH)

// Backwards slice to entry candidates only. Names and edges here cannot
// issue evidence. Actual callee bindings are read in the execution state.
export const entries = async (program: DataflowProgram, file: SourceFile): Promise<Entry[]> => {
  const { ts } = program
  const uses = new Map<Node, Set<Node>>()
  const live = new Set<Node>()
  const functions: Entry[] = []
  const owner = (node: Node): Node => {
    let n = node
    while (n.parent && n.parent !== file) {
      if (ts.isVariableDeclaration(n) && ts.isVariableDeclarationList(n.parent) && n.parent.parent.parent === file) return n
      n = n.parent
    }
    return ts.isFunctionDeclaration(n) ? n : file
  }
  const edge = (from: Node, to: Node) => {
    if (from === to) return
    const callers = uses.get(from) ?? new Set()
    callers.add(to)
    uses.set(from, callers)
  }
  const walk = async (n: Node, scope: Node) => {
    if (ts.isTypeNode(n)) return
    if (ts.isIdentifier(n)) {
      if (n.text === "JSON" && (await intrinsic(program, n))) {
        const parent = n.parent
        if (
          !ts.isPropertyAccessExpression(parent) ||
          parent.name.text === "parse" ||
          (parent.name === n && ts.isIdentifier(parent.expression) && parent.expression.text === "globalThis")
        )
          live.add(scope)
      }
      const decl = (await program.symbolOf(n))?.valueDeclaration
      if (decl && decl.getSourceFile() === file) {
        const target = owner(decl)
        if (target !== file) edge(target, scope)
      }
    }
    if (ts.isElementAccessExpression(n) && ts.isStringLiteralLike(n.argumentExpression) && n.argumentExpression.text === "JSON") live.add(scope)
    await forEachChildAsync(n, async (c) => await walk(c, scope))
  }
  for (const stmt of file.statements) {
    if (ts.isFunctionDeclaration(stmt)) {
      if (stmt.body) {
        functions.push({ site: stmt, name: stmt.name?.text ?? "default", fn: stmt })
        await walk(stmt.body, stmt)
      }
    } else if (ts.isVariableStatement(stmt)) {
      for (const decl of stmt.declarationList.declarations) {
        if (!decl.initializer) continue
        const init = unwrapExpr(ts, decl.initializer)
        if (ts.isArrowFunction(init) || ts.isFunctionExpression(init)) functions.push({ site: decl, name: decl.name.getText(), fn: init })
        else edge(decl, file)
        await walk(init, decl)
      }
    } else if (ts.isExportAssignment(stmt) && (ts.isArrowFunction(stmt.expression) || ts.isFunctionExpression(stmt.expression))) {
      functions.push({ site: stmt, name: "default", fn: stmt.expression })
      await walk(stmt.expression, stmt)
    } else await walk(stmt, file)
  }
  for (const n of live) for (const user of uses.get(n) ?? []) live.add(user)
  const exposed = new Set<Node>()
  const moduleSymbol = await program.symbolOf(file)
  if (moduleSymbol) {
    for (const entry of await program.checker.getExportsOfModule(moduleSymbol)) {
      const symbol = entry.flags & ts.SymbolFlags.Alias ? await program.checker.getAliasedSymbol(entry) : entry
      for (const decl of symbol.declarations ?? []) exposed.add(decl)
    }
  }
  const roots = functions.filter(({ site }) => live.has(site) && (ts.isExportAssignment(site) || (moduleSymbol ? exposed.has(site) : !uses.has(site))))
  if (live.has(file)) roots.unshift({ site: file, name: "<module>" })
  return roots
}
