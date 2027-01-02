import { flatMapAsync } from "../../lang/ts/async"
import type { TsNode, TsSourceFile } from "../ast-utils"
import { classAt, classCell, moduleDefaultCell } from "./float-classes"
import { hasIndex, readIndexed } from "./float-array"
import { classCallableCaptures, classRefGraph } from "./float-class-graph"
import { symbolCell, UNDEF, value, type FloatModel, type FlowState, type Value } from "./float-model"
import { constOf, literal } from "./float-terms"
import { exported, isCommonJs } from "./float-commonjs"

const namespaceCell = (file: TsSourceFile): string => "module-namespace:" + file.fileName

// Only static dependencies have run before a supplied call. A module
// outside that graph still needs its load, link, and evaluation effects.
export const initializedNamespace = async (m: FloatModel, s: FlowState, from: TsSourceFile, specifier: string): Promise<Value | undefined> => {
  const target = m.prog.resolveSourceFile(from.fileName, specifier)
  if (!target || !m.replayStarted) return
  const namespace = s.cells.get(namespaceCell(target))
  const symbol = namespace?.kind === "ref" && s.heap.get(namespace.id)?.namespace
  // Promise resolution looks up "then" on the namespace object. Avoid
  // inferring its absence through a possibly unresolved wildcard export.
  if (!symbol || (await namespaceTable(m, symbol)).has("then") || target.statements.some((n) => m.ts.isExportDeclaration(n) && !n.exportClause && !n.isTypeOnly)) return
  return namespace
}

export const hoistNamespaces = async (m: FloatModel, s: FlowState, files: readonly TsSourceFile[]): Promise<void> => {
  for (const sf of files) {
    const symbol = await m.prog.checker.getSymbolAtLocation(sf)
    if (!symbol || sf.isDeclarationFile) continue
    const key = namespaceCell(sf)
    s.cells.set(key, m.allocate(s, "record", key, { namespace: symbol, openFields: true, frozen: true }))
  }
}

const declarationValue = async (m: FloatModel, s: FlowState, decl: TsNode): Promise<Value | undefined> => {
  const { ts } = m
  if (ts.isSourceFile(decl)) return s.cells.get(namespaceCell(decl))
  if (ts.isFunctionDeclaration(decl) && decl.body) {
    const key = decl.name && (await symbolCell(m, decl.name))
    if (s.startupProjection) return key ? s.cells.get(key) : undefined
    return key ? (s.cells.get(key) ?? m.moduleCells.get(key) ?? value({ kind: "fn", fn: decl })) : value({ kind: "fn", fn: decl })
  }
  if (ts.isExportAssignment(decl)) return s.cells.get(moduleDefaultCell(decl))
  if (ts.isClassDeclaration(decl)) {
    const key = await classCell(m, decl)
    return key === undefined ? undefined : s.cells.get(key)
  }
  if ((ts.isVariableDeclaration(decl) || ts.isBindingElement(decl) || ts.isEnumDeclaration(decl)) && ts.isIdentifier(decl.name!)) {
    const key = await symbolCell(m, decl.name!)
    return key === undefined ? undefined : s.cells.get(key)
  }
}

export const linkedClassValue = async (m: FloatModel, s: FlowState, id: TsNode): Promise<Value | undefined> => {
  const declaration = (await m.prog.symbolOf(id))?.valueDeclaration
  // An unqualified member in a computed initializer is emitted as a
  // property read, so an earlier initializer may have changed the value.
  if (declaration && m.ts.isEnumMember(declaration) && m.ts.isEnumDeclaration(declaration.parent)) {
    const object = await declarationValue(m, s, declaration.parent)
    const name = declaration.name
    if (object?.kind === "ref" && (m.ts.isIdentifier(name) || m.ts.isStringLiteralLike(name))) return await m.getField(s, object.id, name.text)
    return
  }
  if (!declaration || (!m.ts.isClassDeclaration(declaration) && !m.ts.isExportAssignment(declaration) && !m.ts.isEnumDeclaration(declaration))) return
  return await declarationValue(m, s, declaration)
}

/** One namespace exotic object per module in this execution. Its fields
 * are live bindings. Do not snapshot a mutable export at the import site. */
export const moduleNamespace = async (m: FloatModel, s: FlowState, id: TsNode): Promise<Value | undefined> => {
  const decl = (await m.prog.symbolOf(id))?.valueDeclaration
  return decl && m.ts.isSourceFile(decl) ? s.cells.get(namespaceCell(decl)) : undefined
}

const exportTables = new WeakMap<import("../../lang/ts").Symbol, ReadonlyMap<string, import("../../lang/ts").Symbol>>()
const namespaceTable = async (m: FloatModel, mod: import("../../lang/ts").Symbol): Promise<ReadonlyMap<string, import("../../lang/ts").Symbol>> => {
  const { checker } = m.prog
  let table = exportTables.get(mod)
  if (!table) {
    table = new Map((await checker.getExportsOfModule(mod)).map((sym) => [sym.name, sym]))
    exportTables.set(mod, table)
  }
  return table
}

const exportedDeclaration = async (m: FloatModel, exp: import("../../lang/ts").Symbol): Promise<TsNode | undefined> =>
  ((exp.flags & m.ts.SymbolFlags.Alias) !== 0 ? await m.prog.checker.getAliasedSymbol(exp) : exp).valueDeclaration

export const namespaceExportValues = async (m: FloatModel, s: FlowState, mod: import("../../lang/ts").Symbol): Promise<Value[]> => {
  const values: Value[] = []
  for (const exp of (await namespaceTable(m, mod)).values()) {
    const decl = await exportedDeclaration(m, exp)
    const value = decl && (await declarationValue(m, s, decl))
    if (value) values.push(value)
  }
  return values
}

export const namespaceField = async (m: FloatModel, s: FlowState, mod: import("../../lang/ts").Symbol, name: string): Promise<Value> => {
  const exported = (await namespaceTable(m, mod)).get(name)
  if (!exported) return UNDEF
  const d = await exportedDeclaration(m, exported)
  if (!d) return UNDEF
  const v = await declarationValue(m, s, d)
  if (v) return v
  s.gaps.add(s.startupProjection ? `module initialization is unresolved for ${name}` : "a module export has no initialized live binding")
  return m.unknown("module binding " + name)
}

export const reachableFields = async (m: FloatModel, s: FlowState, ref: Extract<Value, { kind: "ref" }>): Promise<{ value: Value; receiver?: Value }[]> => {
  const obj = s.heap.get(ref.id)
  if (!obj || obj.external) return []
  const open = async (roots: readonly Value[]) => {
    for (const id of await classRefGraph(s, roots, async (fn) => await classCallableCaptures(m, s, fn))) {
      const cls = s.heap.get(id)?.classObject?.definition
      if (cls && !m.classGaps.has(cls.node)) m.classGaps.set(cls.node, "class can escape through an unresolved collection, computed key, or accessor")
    }
  }
  if (obj.kind === "array" && obj.view) {
    const n = constOf(obj.length)
    if (typeof n === "number" && n <= 64) {
      const shown: { value: Value; receiver: Value }[] = []
      for (let i = 0; i < n; i++) {
        const present = constOf(hasIndex(m, s, ref, literal(i)))
        if (present === false) continue
        const item = await readIndexed(m, s, ref, literal(i))
        if (present === true && item.kind !== "opaque") shown.push({ value: item, receiver: ref })
        else await open([ref])
      }
      return shown
    }
    await open([ref])
    return []
  }
  if (obj.computed) {
    await open([ref])
    return []
  }
  const fields: { value: Value; receiver?: Value }[] = [...obj.fields.values()].map((value) => ({ value, receiver: ref }))
  for (const pair of obj.entries.values()) {
    const present = constOf(pair.present)
    if (present === true) fields.push({ value: pair.key }, { value: pair.value })
    else if (present === undefined) await open([pair.key, pair.value])
  }
  if (obj.getters?.size) {
    for (const fn of obj.getters.values()) await open(await classCallableCaptures(m, s, fn))
  }
  return fields
}

/** Read the values that the module actually exposes, following renamed exports. */
export const moduleClassValues = async (m: FloatModel, s: FlowState, file: TsSourceFile): Promise<Value[]> => {
  const { checker } = m.prog
  const { ts } = m
  const symbol = await checker.getSymbolAtLocation(file)
  if (!symbol && ts.isExternalModule(file)) return []
  const declarations: readonly TsNode[] = symbol
    ? await flatMapAsync(await checker.getExportsOfModule(symbol), async (exp) => {
        const sym = (exp.flags & ts.SymbolFlags.Alias) === 0 ? exp : await checker.getAliasedSymbol(exp)
        return sym.valueDeclaration ?? sym.declarations?.[0] ?? []
      })
    : file.statements.flatMap<TsNode>((n) => (ts.isVariableStatement(n) ? n.declarationList.declarations : n))
  const roots = isCommonJs(ts, file) ? [await exported(m, s, file)] : await flatMapAsync(declarations, async (d) => (await declarationValue(m, s, d)) ?? [])
  const reached = new Set<number>()
  const classes: Value[] = []
  const visit = async (v: Value) => {
    if (v.kind !== "ref" || reached.has(v.id)) return
    reached.add(v.id)
    const obj = s.heap.get(v.id)
    if (!obj || obj.external) return
    if (classAt(s, v)) {
      classes.push(v)
      return
    }
    for (const field of await reachableFields(m, s, v)) await visit(field.value)
  }
  for (const v of roots) await visit(v)
  return classes
}
