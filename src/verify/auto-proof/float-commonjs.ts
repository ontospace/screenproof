// CommonJS modules. `module` and `exports` are ordinary objects in the store,
// so the usual statement lowering runs every export assignment in order. A
// `require` call runs the required file at the call, as Node does, and returns
// the value that `module.exports` holds at that moment.
import { flatMapAsync } from "../../lang/ts/async"
import type { Identifier } from "../../lang/ts"
import { extensionOf } from "../../lang/registry"
import type { TsExpression, TsModule, TsNode, TsSourceFile } from "../ast-utils"
import type { DataflowProgram } from "../ts-dataflow"
import { argumentsOf, one, type ExprHost } from "./float-expr"
import { bool, nullish, UNDEF, value, type ExprFlow, type Flow, type FloatModel, type FlowState, type Frame, type Value } from "./float-model"
import { runStatement, type StatementHost } from "./float-stmt"
import { compress } from "./float-summary"
import { constOf } from "./float-terms"

const names = new Set(["module", "exports", "require"])
const extensions = new Set([".js", ".jsx", ".cjs"])
const kinds = new WeakMap<TsSourceFile, boolean>()

/** A JavaScript file with no import or export syntax. Node gives such a file the module wrapper. */
export const isCommonJs = (ts: TsModule, sf: TsSourceFile): boolean => {
  const known = kinds.get(sf)
  if (known !== undefined) return known
  const wrapped =
    extensions.has(extensionOf(sf.fileName)) &&
    !sf.statements.some(
      (n) =>
        ts.isImportDeclaration(n) ||
        ts.isExportDeclaration(n) ||
        ts.isExportAssignment(n) ||
        ((ts.isFunctionDeclaration(n) || ts.isClassDeclaration(n) || ts.isVariableStatement(n)) && n.modifiers?.some((mod) => mod.kind === ts.SyntaxKind.ExportKeyword))
    )
  kinds.set(sf, wrapped)
  return wrapped
}

const recordCell = (sf: TsSourceFile): string => "commonjs-module:" + sf.fileName
const exportsCell = (sf: TsSourceFile): string => "commonjs-exports:" + sf.fileName
const phaseCell = (sf: TsSourceFile): string => "commonjs-phase:" + sf.fileName

/** Every module of one execution has one `module` object. */
export const hoistCommonJs = (m: FloatModel, s: FlowState, files: readonly TsSourceFile[]): void => {
  for (const sf of files) {
    if (!isCommonJs(m.ts, sf)) continue
    const exports = m.allocate(s, "record", "exports")
    s.cells.set(exportsCell(sf), exports)
    s.cells.set(recordCell(sf), m.allocate(s, "record", "module", { fields: new Map([["exports", exports]]), openFields: true }))
  }
}

/** True for a wrapper parameter that no declaration in the file shadows. */
const isWrapperName = async (m: FloatModel, node: TsNode): Promise<boolean> => {
  const { ts, prog } = m
  if (!ts.isIdentifier(node) || !names.has(node.text) || !isCommonJs(ts, node.getSourceFile())) return false
  const symbol = await prog.symbolOf(node)
  return (symbol?.declarations ?? []).every((d) => ts.isSourceFile(d) || d.getSourceFile().isDeclarationFile)
}

/** The value of an unshadowed `module`, `exports` or `require`. */
export const commonJsBinding = async (m: FloatModel, s: FlowState, node: Identifier): Promise<Value | undefined> => {
  if (!(await isWrapperName(m, node))) return undefined
  if (node.text === "require") return value({ kind: "known-object", callable: true })
  return s.cells.get((node.text === "module" ? recordCell : exportsCell)(node.getSourceFile()))
}

/** The current `module.exports` of a file. */
export const exported = async (m: FloatModel, s: FlowState, sf: TsSourceFile): Promise<Value> => {
  const record = s.cells.get(recordCell(sf))
  return record?.kind === "ref" ? await m.getField(s, record.id, "exports") : m.unknown(`module ${sf.fileName}`)
}

/** Run the top-level statements of one file in order. */
export const runModule = async (host: StatementHost, sf: TsSourceFile, start: readonly FlowState[]): Promise<Flow[]> => {
  const { model: m } = host
  const { ts } = m
  let live = [...start]
  const ended: Flow[] = []
  for (const stmt of sf.statements) {
    if (ts.isImportDeclaration(stmt) || ts.isExportDeclaration(stmt) || ts.isImportEqualsDeclaration(stmt) || ts.isModuleDeclaration(stmt) || ts.isEnumDeclaration(stmt)) continue
    const flows = await flatMapAsync(live, async (s) => await runStatement(host, stmt, s))
    ended.push(...flows.filter((p) => p.completion !== "next"))
    live = flows.filter((p) => p.completion === "next").map((p) => p.state)
    if (live.length > 4)
      live = compress(
        m,
        live.map((state) => ({ state, completion: "next" as const })),
        4
      ).map((p) => p.state)
  }
  return [...live.map((state) => ({ state, completion: "next" as const })), ...ended]
}

/** Load a CommonJS file once. A file that is still loading supplies its partial exports. */
export const loadCommonJs = async (host: StatementHost, sf: TsSourceFile, s: FlowState): Promise<ExprFlow[]> => {
  const { model: m } = host
  if (s.cells.get(phaseCell(sf)) !== undefined) return await one(s, await exported(m, s, sf))
  s.cells.set(phaseCell(sf), bool(true))
  return await flatMapAsync(await runModule(host, sf, [s]), async (p): Promise<ExprFlow[]> =>
    p.completion === "throw" ? [{ state: p.state, value: p.value ?? UNDEF, thrown: true }] : await one(p.state, await exported(m, p.state, sf))
  )
}

/** Lower `require(specifier)`, or return undefined when the callee is not the module's `require`. */
export const requireCall = async (host: ExprHost, node: import("../../lang/ts").CallExpression, s: FlowState, frame?: Frame): Promise<ExprFlow[] | undefined> => {
  const { model: m } = host
  const callee: TsExpression = node.expression
  if (!m.ts.isIdentifier(callee) || callee.text !== "require" || !(await isWrapperName(m, callee))) return undefined
  return await flatMapAsync(await argumentsOf(host, node.arguments, s, frame), async (r): Promise<ExprFlow[]> => {
    if (r.thrown) return [{ state: r.state, value: r.values.at(-1) ?? UNDEF, thrown: true }]
    const [name] = r.values
    const gap = async (reason: string) => {
      r.state.gaps.add(reason)
      return await one(r.state, m.unknown(reason))
    }
    if (name?.kind !== "string" || name.text === undefined || constOf(nullish(name)) !== false) return await gap("require of a computed module path is unmodelled")
    const target = m.prog.resolveSourceFile(node.getSourceFile().fileName, name.text)
    // A package outside the project supplies an arbitrary value, as an ES import of it does.
    if (target === undefined) return await one(r.state, m.unknown(`module ${name.text}`))
    if (!isCommonJs(m.ts, target)) return await gap(`require of the ES module ${name.text} is unmodelled`)
    if (!r.state.cells.has(recordCell(target))) return await gap(`module initialization is unresolved for ${name.text}`)
    // The first call of a function can load the file, and later calls see its
    // changed state. Only a file that startup loaded has one known store.
    if (frame !== undefined && !r.state.cells.has(phaseCell(target))) return await gap(`require of ${name.text} inside a function is unmodelled`)
    return [...(await host.load(target, r.state))]
  })
}

const specifierOf = (ts: TsModule, n: TsNode) => (ts.isImportSpecifier(n) ? n.parent.parent.parent.moduleSpecifier : ts.isImportClause(n) ? n.parent.moduleSpecifier : undefined)

/** An ES import of a CommonJS file copies the property of `module.exports` after the file has run. */
export const importedCommonJs = async (m: FloatModel, s: FlowState, node: Identifier): Promise<Value | undefined> => {
  const { ts, prog } = m
  if (!m.hasCommonJs || isCommonJs(ts, node.getSourceFile())) return undefined
  const binding = (await prog.checker.getSymbolAtLocation(node))?.declarations?.[0]
  const specifier = binding && specifierOf(ts, binding)
  if (!binding || !specifier || !ts.isStringLiteralLike(specifier)) return undefined
  const target = prog.resolveSourceFile(node.getSourceFile().fileName, specifier.text)
  if (!target || !isCommonJs(ts, target) || !s.cells.has(phaseCell(target))) return undefined
  const all = await exported(m, s, target)
  if (ts.isImportClause(binding)) return all
  if (!ts.isImportSpecifier(binding)) return undefined
  const key = (binding.propertyName ?? binding.name).text
  if (key === "default") return all
  return all.kind === "ref" ? await m.getField(s, all.id, key) : m.unknown(`import ${key}`)
}

/** Files that `require` calls with a literal path load. */
export const requiredFiles = (prog: DataflowProgram, sf: TsSourceFile): TsSourceFile[] => {
  const { ts } = prog
  if (!isCommonJs(ts, sf)) return []
  return sf.imports.flatMap((n) => {
    if (!ts.isStringLiteralLike(n) || !ts.isCallExpression(n.parent)) return []
    return prog.resolveSourceFile(sf.fileName, n.text) ?? []
  })
}

/** Files that only `require` reaches run at the call, and never before the entry file. */
export const deferredFiles = (prog: DataflowProgram, files: readonly TsSourceFile[]): ReadonlySet<TsSourceFile> => {
  const { ts } = prog
  const required = new Set(files.flatMap((sf) => requiredFiles(prog, sf)))
  for (const sf of files)
    for (const n of sf.statements) {
      if ((!ts.isImportDeclaration(n) && !ts.isExportDeclaration(n)) || !n.moduleSpecifier || !ts.isStringLiteralLike(n.moduleSpecifier)) continue
      const target = prog.resolveSourceFile(sf.fileName, n.moduleSpecifier.text)
      if (target) required.delete(target)
    }
  const entry = files.at(-1)
  if (entry) required.delete(entry)
  return required
}
