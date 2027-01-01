// Bind framework APIs and source functions by TypeScript declaration identity.
import { forEachChildAsync } from "../../lang/ts/async"
import { isTypeOnlyImport } from "../../lang/ts/compat"
import type * as ts from "../../lang/ts"
import { resolveLocalTsImport, unwrapExpr } from "../../verify/ast-utils"
import type { DataflowProgram } from "../../verify/ts-dataflow"
import { isFunction, lit, siteOf, type FlowFunction, type Value } from "./types"

const externalNamespaceMember = (module: string, name: string): boolean =>
  (module === "express" && name === "Router") || ((module === "node:path" || module === "path") && name === "posix")

interface ModuleExport {
  readonly module: string
  readonly name: string
}

export const declarationOf = async (prog: DataflowProgram, id: ts.Node): Promise<ts.Declaration | undefined> => {
  const { ts } = prog
  const shorthand = ts.isIdentifier(id) && ts.isShorthandPropertyAssignment(id.parent) && id.parent.name === id
  const symbol = shorthand ? await prog.checker.getShorthandAssignmentValueSymbol(id.parent) : await prog.symbolOf(id)
  return symbol?.valueDeclaration ?? symbol?.declarations?.[0]
}

export const lexicalId = async (prog: DataflowProgram, id: ts.Identifier): Promise<string | undefined> => {
  if (!prog.ts.isShorthandPropertyAssignment(id.parent) || id.parent.name !== id) return await prog.symbolId(id)
  const decl = await declarationOf(prog, id)
  const name = decl === undefined || !("name" in decl) ? undefined : decl.name
  return name !== undefined && prog.ts.isIdentifier(name as ts.Node) ? await prog.symbolId(name as ts.Node) : undefined
}

export const constInitializer = (prog: DataflowProgram, decl: ts.Node | undefined): ts.Expression | undefined => {
  const { ts } = prog
  if (decl === undefined || !ts.isVariableDeclaration(decl) || !ts.isVariableDeclarationList(decl.parent)) return undefined
  return (decl.parent.flags & ts.NodeFlags.Const) !== 0 ? decl.initializer : undefined
}

const moduleOfImport = (ts: typeof import("../../lang/ts"), node: ts.Node): string | undefined => {
  for (let cur: ts.Node | undefined = node; cur !== undefined; cur = cur.parent) {
    if (ts.isImportDeclaration(cur)) return ts.isStringLiteral(cur.moduleSpecifier) ? cur.moduleSpecifier.text : undefined
    if (ts.isSourceFile(cur)) return undefined
  }
  return undefined
}

const directImport = async (prog: DataflowProgram, id: ts.Identifier): Promise<ModuleExport | undefined> => {
  const { ts } = prog
  const decl = (await prog.checker.getSymbolAtLocation(id))?.declarations?.[0]
  if (decl === undefined) return undefined
  const module = moduleOfImport(ts, decl)
  if (module === undefined) return undefined
  if (ts.isImportSpecifier(decl) && !decl.isTypeOnly && !isTypeOnlyImport(decl.parent.parent)) return { module, name: decl.propertyName?.text ?? decl.name.text }
  if (ts.isImportClause(decl) && !isTypeOnlyImport(decl)) return { module, name: "default" }
  if (ts.isNamespaceImport(decl) && !isTypeOnlyImport(decl.parent)) return { module, name: "*" }
  return undefined
}

export const moduleExportOf = async (prog: DataflowProgram, expr: ts.Expression, seen = new Set<ts.Node>()): Promise<ModuleExport | undefined> => {
  const { ts } = prog
  const node = unwrapExpr(ts, expr)
  if (seen.has(node) || seen.size >= 12) return undefined
  seen.add(node)
  if (ts.isIdentifier(node)) {
    const direct = await directImport(prog, node)
    if (direct !== undefined) {
      if (!direct.module.startsWith(".")) return direct
      const exportSource = await declarationOf(prog, node)
      const localValue = constInitializer(prog, exportSource)
      const alias =
        exportSource !== undefined && prog.ts.isImportSpecifier(exportSource)
          ? await moduleExportOf(prog, exportSource.name, seen)
          : localValue !== undefined
            ? await moduleExportOf(prog, localValue, seen)
            : undefined
      return alias ?? (await reexportOf(prog, node.getSourceFile(), direct, seen)) ?? direct
    }
    const init = constInitializer(prog, await declarationOf(prog, node))
    return init === undefined ? undefined : await moduleExportOf(prog, init, seen)
  }
  if (ts.isPropertyAccessExpression(node) || ts.isElementAccessExpression(node)) {
    const receiver = await moduleExportOf(prog, node.expression, seen)
    const name = ts.isPropertyAccessExpression(node) ? node.name.text : staticMemberName(prog, node.argumentExpression)
    if (receiver === undefined || name === undefined) return undefined
    return receiver.name === "*" || (receiver.name === "default" && externalNamespaceMember(receiver.module, name)) ? { module: receiver.module, name } : undefined
  }
  if (
    ts.isCallExpression(node) &&
    ts.isIdentifier(node.expression) &&
    node.expression.text === "require" &&
    (await declarationOf(prog, node.expression)) === undefined &&
    node.arguments.length === 1 &&
    ts.isStringLiteral(node.arguments[0]!)
  ) {
    return { module: node.arguments[0]!.text, name: "*" }
  }
  return undefined
}

const reexportOf = async (prog: DataflowProgram, from: ts.SourceFile, target: ModuleExport, seen: Set<ts.Node>): Promise<ModuleExport | undefined> => {
  if (seen.size >= 12 || target.name === "*") return undefined
  const { ts } = prog
  const files = new Set(prog.program.getSourceFiles().map((f) => f.fileName.replace(/^\//, "")))
  const resolved = resolveLocalTsImport(from.fileName.replace(/^\//, ""), target.module, files)
  const file = resolved === undefined ? undefined : prog.getSourceFile(resolved)
  if (file === undefined || seen.has(file)) return undefined
  seen.add(file)
  for (const stmt of file.statements) {
    if (!ts.isExportDeclaration(stmt) || stmt.isTypeOnly || stmt.exportClause === undefined || !ts.isNamedExports(stmt.exportClause)) continue
    const part = stmt.exportClause.elements.find((item) => !item.isTypeOnly && item.name.text === target.name)
    if (part === undefined) continue
    const original = part.propertyName ?? part.name
    if (stmt.moduleSpecifier !== undefined && ts.isStringLiteral(stmt.moduleSpecifier)) {
      const next = { module: stmt.moduleSpecifier.text, name: original.text }
      return next.module.startsWith(".") ? await reexportOf(prog, file, next, seen) : next
    }
    const local = (await prog.checker.getExportSpecifierLocalTargetSymbol(part))?.declarations?.[0]
    if (local !== undefined && ts.isImportSpecifier(local)) return await moduleExportOf(prog, local.name, seen)
  }
  return undefined
}

export const resolveSourceFn = async (prog: DataflowProgram, expr: ts.Expression, seen = new Set<ts.Node>()): Promise<FlowFunction | undefined> => {
  const { ts } = prog
  const node = unwrapExpr(ts, expr)
  if (seen.has(node) || seen.size >= 12) return undefined
  seen.add(node)
  if (isFunction(ts, node)) return node
  const decl = await declarationOf(prog, node)
  if (decl !== undefined && isFunction(ts, decl) && decl.body !== undefined) return decl
  const init = constInitializer(prog, decl)
  return init === undefined ? undefined : await resolveSourceFn(prog, init, seen)
}

export const staticMemberName = (prog: DataflowProgram, node: ts.Expression): string | undefined => {
  const { ts } = prog
  const expr = unwrapExpr(ts, node)
  if (ts.isStringLiteralLike(expr) || ts.isNumericLiteral(expr)) return expr.text
  return undefined
}

export const valueOfLiteral = (prog: DataflowProgram, node: ts.Expression): Value | undefined => {
  const { ts } = prog
  if (ts.isStringLiteralLike(node)) return lit(node.text)
  if (ts.isNumericLiteral(node)) return lit(Number(node.text))
  if (ts.isBigIntLiteral(node)) return lit(BigInt(node.text.slice(0, -1)))
  if (node.kind === ts.SyntaxKind.TrueKeyword) return lit(true)
  if (node.kind === ts.SyntaxKind.FalseKeyword) return lit(false)
  if (node.kind === ts.SyntaxKind.NullKeyword) return lit(null)
  return undefined
}

export const functionValue = (node: FlowFunction): Value => ({ kind: "function", node, id: siteOf(node) })

export const walkExecutable = async (ts: typeof import("../../lang/ts"), root: ts.Node, visit: (node: ts.Node) => Promise<unknown>): Promise<void> => {
  const walk = async (node: ts.Node): Promise<void> => {
    if (node !== root && (isFunction(ts, node) || ts.isClassLike(node))) return
    await visit(node)
    await forEachChildAsync(node, walk)
  }
  await walk(root)
}

/** Check a declared contract tag, including a variable statement that owns this declaration. */
export const hasContractTag = (prog: DataflowProgram, decl: ts.Node | undefined, tag: string): boolean => {
  if (decl === undefined) return false
  const { ts } = prog
  const sources = ts.isVariableDeclaration(decl) && ts.isVariableDeclarationList(decl.parent) ? [decl, decl.parent.parent] : [decl]
  return sources.some((node) => ts.getJSDocTags(node).some((item) => item.tagName.text === tag))
}
