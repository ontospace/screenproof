// Backward slice for execution. Candidate selection never establishes safety.
// Keep value dependencies (including imported implementations) and top-level
// operations on those values. Retain the original call sites and evaluation order.
import { forEachChildAsync } from "../../../lang/ts/async"
import type { Statement } from "../../../lang/ts"
import type { TsModule, TsNode, TsSourceFile } from "../../ast-utils"
import type { DataflowProgram } from "../../ts-dataflow"
import { DOM_MUT_METHODS, DOM_MUT_PROPS, LAYOUT_READ_METHODS, LAYOUT_READ_PROPS } from "./layout-thrash-smt"
import { JSX_EVENTS, STANDARD_EVENTS } from "./execution-context"

const HOT = new Set(["requestAnimationFrame", "useLayoutEffect", "addEventListener", ...JSX_EVENTS.keys()])
// No check can fire on a write alone. Keep invalidations on the dependency
// path to a flush, promotion, animation or scheduled task.
const APIS = new Set([...HOT, ...LAYOUT_READ_PROPS, ...LAYOUT_READ_METHODS, "getComputedStyle", "animate", "willChange", "will-change", "setProperty"])
const WRITES = new Set([...DOM_MUT_PROPS, ...DOM_MUT_METHODS, "style", "className", "classList", "setAttribute"])
interface Unit {
  sideEffect: boolean
  readonly uses: Set<Statement>
  readonly writes: Set<Statement>
  browser: boolean
  hot: boolean
  dynamic: boolean
  host: boolean
}
const cache = new WeakMap<Statement, Unit>()
const top = (ts: TsModule, node: TsNode | undefined): Statement | undefined => {
  if (!node) return undefined
  let current = node
  while (current.parent && !ts.isSourceFile(current.parent)) current = current.parent
  return ts.isStatement(current) ? current : undefined
}

const describe = async (program: DataflowProgram, statement: Statement): Promise<Unit> => {
  const hit = cache.get(statement)
  if (hit) return hit
  const { ts } = program
  const unit: Unit = { sideEffect: false, uses: new Set(), writes: new Set(), browser: false, hot: false, dynamic: false, host: false }
  const anchor = (name: string) => {
    if (APIS.has(name)) unit.browser = true
    if (HOT.has(name)) unit.hot = true
  }
  const scan = async (node: TsNode, depth: number): Promise<void> => {
    if (ts.isTypeReferenceNode(node) && ts.isIdentifier(node.typeName) && /^(?:(?:HTML|SVG)\w*Element|Element|Window|Document|EventTarget)$/.test(node.typeName.text))
      unit.host = true
    if (ts.isTypeNode(node) || ts.isImportDeclaration(node) || ts.isExportDeclaration(node) || ts.isInterfaceDeclaration(node) || ts.isTypeAliasDeclaration(node)) return
    if (ts.isJsxElement(node) || ts.isJsxSelfClosingElement(node) || ts.isJsxFragment(node)) unit.browser = unit.hot = true
    if (ts.isElementAccessExpression(node)) {
      if (ts.isStringLiteralLike(node.argumentExpression)) anchor(node.argumentExpression.text)
      else if (!ts.isNumericLiteral(node.argumentExpression)) unit.dynamic = true
    }
    if (ts.isIdentifier(node)) {
      const parent = node.parent
      const property = ts.isPropertyAccessExpression(parent) && parent.name === node
      const name = node.text
      if (name === "document" || name === "window" || name === "globalThis") unit.host = true
      const binding = ts.isBindingElement(parent)
      const callee = ts.isCallExpression(parent) && parent.expression === node
      if (depth === 0 && property && WRITES.has(name)) unit.sideEffect = true
      const namedApi = property || binding || ts.isJsxAttribute(parent) || ts.isComputedPropertyName(parent) || callee
      if (namedApi && APIS.has(name)) {
        const call = property ? parent.parent : parent
        const event = ts.isCallExpression(call) ? call.arguments[0] : undefined
        const decl = (await program.symbolOf(node))?.valueDeclaration
        const dataField = decl && (ts.isPropertySignature(decl) || ts.isPropertyDeclaration(decl) || ts.isPropertyAssignment(decl)) && !decl.getSourceFile().isDeclarationFile
        const ignoredEvent = name === "addEventListener" && event && ts.isStringLiteralLike(event) && !STANDARD_EVENTS.has(event.text)
        if (!dataField && !ignoredEvent) anchor(name)
      }
      if (ts.isPropertyAssignment(parent) && parent.name === node && name === "willChange") anchor(name)
      if (!property || (ts.isIdentifier(parent.expression) && (await program.symbolOf(parent.expression))?.declarations?.some((d) => ts.isSourceFile(d)))) {
        let symbol = await program.symbolOf(node)
        if (ts.isShorthandPropertyAssignment(parent)) symbol = (await program.checker.getShorthandAssignmentValueSymbol(parent)) ?? symbol
        const decl = top(ts, symbol?.valueDeclaration)
        if (decl && decl !== statement) {
          unit.uses.add(decl)
          if (depth === 0 && !ts.isImportDeclaration(statement) && !ts.isVariableStatement(statement)) unit.writes.add(decl)
        }
        const spec = (await program.checker.getSymbolAtLocation(node))?.declarations?.[0]
        if (spec && ts.isImportSpecifier(spec)) anchor(spec.propertyName?.text ?? spec.name.text)
        if (!symbol?.valueDeclaration && (name === "requestAnimationFrame" || name === "getComputedStyle" || name === "useLayoutEffect")) anchor(name)
      }
    }
    const next = ts.isFunctionLike(node) ? depth + 1 : depth
    await forEachChildAsync(node, async (child) => await scan(child, next))
  }
  await scan(statement, 0)
  cache.set(statement, unit)
  return unit
}

export interface StatementSlice {
  readonly selected: ReadonlySet<Statement>
  readonly browser: boolean
  readonly hot: boolean
}
export const sliceProgram = async (program: DataflowProgram, files: readonly TsSourceFile[], roots: readonly TsSourceFile[]): Promise<StatementSlice> => {
  const rootSet = new Set(roots)
  const included = new Set(files)
  const reachable = new Map<Statement, Unit>()
  const dependents = new Map<Statement, Statement[]>()
  const updates = new Map<Statement, Statement[]>()
  const pending = roots.flatMap((file) => [...file.statements])
  const add = (map: Map<Statement, Statement[]>, key: Statement, value: Statement) => {
    const list = map.get(key) ?? []
    list.push(value)
    map.set(key, list)
  }
  for (const file of files) {
    if (rootSet.has(file)) continue
    for (const stmt of file.statements) {
      if (program.ts.isFunctionDeclaration(stmt)) continue
      const unit = await describe(program, stmt)
      for (const target of unit.writes) add(updates, target, stmt)
    }
  }
  while (pending.length) {
    const statement = pending.pop()!
    if (reachable.has(statement) || !included.has(statement.getSourceFile())) continue
    const unit = await describe(program, statement)
    reachable.set(statement, unit)
    for (const use of unit.uses) {
      add(dependents, use, statement)
      if (!reachable.has(use)) pending.push(use)
    }
    if (rootSet.has(statement.getSourceFile())) for (const target of unit.writes) add(updates, target, statement)
  }
  const candidates = new Set<Statement>()
  let browser = false
  let hot = false
  for (const [statement, unit] of reachable) {
    browser ||= unit.browser
    hot ||= unit.hot
    if (unit.browser) pending.push(statement)
  }
  for (const [statement, unit] of reachable)
    if (unit.dynamic && (unit.browser || unit.host)) {
      pending.push(statement)
      hot = browser = true
    }
  while (pending.length) {
    const statement = pending.pop()!
    if (candidates.has(statement)) continue
    candidates.add(statement)
    for (const caller of dependents.get(statement) ?? []) pending.push(caller)
  }
  if (browser) for (const [statement, unit] of reachable) if (unit.sideEffect) candidates.add(statement)
  const selected = new Set<Statement>()
  pending.push(...candidates)
  while (pending.length) {
    const statement = pending.pop()!
    if (selected.has(statement) || !included.has(statement.getSourceFile())) continue
    selected.add(statement)
    for (const used of (await describe(program, statement)).uses) pending.push(used)
    for (const writer of updates.get(statement) ?? []) pending.push(writer)
  }
  return { selected, browser, hot }
}
