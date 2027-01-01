import type TS from "typescript"
import { importBinding, sourceImports } from "../frameworks/expo/source-bindings"
import { resolveLocalTsImport, unwrapExpr } from "../verify/ast-utils"
import { getOrCreateDataflowProgram, type DataflowProgram } from "../verify/ts-dataflow"

export interface Bindings {
  readonly program: DataflowProgram
  readonly entries: readonly TS.SourceFile[]
  readonly path: (node: TS.Node) => string
  readonly api: (expr: TS.Expression | TS.JsxNamespacedName) => string | undefined
  readonly value: (expr: TS.Expression) => TS.Expression
}

const routers = new Set(["react-router-dom", "react-router", "@angular/router"])

/** Restrict the checker to the local module graphs containing router bindings.
 * Reverse edges find consumers of local re-exports. Forward edges include
 * the definitions of imported route tables. */
const dependencyGraph = (ts: typeof TS, sources: ReadonlyMap<string, TS.SourceFile>, standalone: boolean) => {
  const files = new Set(sources.keys())
  const entries = new Set<string>()
  const forward = new Map<string, string[]>()
  const reverse = new Map<string, string[]>()
  for (const [path, sf] of sources) {
    const imports = sourceImports(ts, sf)
    if (standalone || [...imports].some((module) => routers.has(module))) entries.add(path)
    for (const specifier of imports) {
      const dependency = resolveLocalTsImport(path, specifier, files)
      if (!dependency) continue
      const paths = forward.get(path) ?? []
      paths.push(dependency)
      forward.set(path, paths)
      const consumers = reverse.get(dependency) ?? []
      consumers.push(path)
      reverse.set(dependency, consumers)
    }
  }
  for (const file of entries) for (const path of reverse.get(file) ?? []) entries.add(path)
  const required = new Set(entries)
  for (const file of required) {
    for (const path of forward.get(file) ?? []) required.add(path)
    const visit = (node: TS.Node): void => {
      if (ts.isCallExpression(node) && node.expression.kind === ts.SyntaxKind.ImportKeyword && node.arguments[0] && ts.isStringLiteralLike(node.arguments[0])) {
        const target = resolveLocalTsImport(file, node.arguments[0].text, files)
        if (target) required.add(target)
      }
      ts.forEachChild(node, visit)
    }
    visit(sources.get(file)!)
  }
  return { entries, required }
}

const resolveValue = (program: DataflowProgram, expression: TS.Expression): TS.Expression => {
  const { ts } = program
  const seen = new Set<TS.Expression>()
  let current = unwrapExpr(ts, expression)
  while (ts.isIdentifier(current) && !seen.has(current)) {
    seen.add(current)
    const decl = program.symbolOf(current)?.valueDeclaration
    if (decl && ts.isVariableDeclaration(decl) && ts.isIdentifier(decl.name) && (decl.parent.flags & ts.NodeFlags.Const) !== 0 && decl.initializer) {
      current = unwrapExpr(ts, decl.initializer)
    } else if (decl && ts.isExportAssignment(decl)) {
      current = unwrapExpr(ts, decl.expression)
    } else break
  }
  return current
}

const routerApi = (program: DataflowProgram, expr: TS.Expression, standalone: boolean): string | undefined => {
  const { ts } = program
  const suffix: string[] = []
  let root = resolveValue(program, expr)
  while (ts.isPropertyAccessExpression(root)) {
    suffix.unshift(root.name.text)
    root = resolveValue(program, root.expression)
  }
  if (!ts.isIdentifier(root)) return undefined
  const binding = importBinding(program, root)
  if (binding && routers.has(binding.module)) {
    const prefix = binding.module === "@angular/router" ? "angular" : "react"
    return [prefix, ...binding.names, ...suffix].join(".")
  }
  // A standalone snippet can supply the route grammar with no import
  // environment. A local binding of the same spelling never takes this path.
  if (standalone && suffix.length === 0 && !program.checker.getSymbolAtLocation(root)) return `declarative.${root.text}`
  return undefined
}

/** Writes and escapes make a const array or object an incomplete description of
 * what reaches registration. Follow constant aliases before recording them. */
const mutableValues = (program: DataflowProgram, files: Iterable<string>, api: Bindings["api"]): Set<TS.Expression> => {
  const { ts } = program
  const writes = new Set<TS.Expression>()
  const mark = (value: TS.Expression) => {
    let root = resolveValue(program, value)
    while (ts.isPropertyAccessExpression(root) || ts.isElementAccessExpression(root)) root = resolveValue(program, root.expression)
    if (ts.isArrayLiteralExpression(root) || ts.isObjectLiteralExpression(root)) writes.add(root)
  }
  const visit = (node: TS.Node): void => {
    if (ts.isBinaryExpression(node) && node.operatorToken.kind >= ts.SyntaxKind.FirstAssignment && node.operatorToken.kind <= ts.SyntaxKind.LastAssignment) mark(node.left)
    if (ts.isDeleteExpression(node)) mark(node.expression)
    if (ts.isCallExpression(node)) {
      if (ts.isPropertyAccessExpression(node.expression) || ts.isElementAccessExpression(node.expression)) mark(node.expression.expression)
      if (node.arguments.some(ts.isIdentifier) && !api(node.expression)) {
        for (const arg of node.arguments) if (ts.isIdentifier(arg)) mark(arg)
      }
    }
    ts.forEachChild(node, visit)
  }
  for (const file of files) {
    const sf = program.getSourceFile(file)
    if (sf) visit(sf)
  }
  return writes
}

export const routeBindings = (ts: typeof TS, sources: ReadonlyMap<string, TS.SourceFile>, standalone: boolean): Bindings | undefined => {
  const { entries, required } = dependencyGraph(ts, sources, standalone)
  if (entries.size === 0) return undefined
  const program = getOrCreateDataflowProgram(
    ts,
    [...required].map((path) => ({ path, code: sources.get(path)!.text }))
  )
  const names = new Map([...required].map((path) => [program.getSourceFile(path), path]))
  const api: Bindings["api"] = (expr) => (ts.isJsxNamespacedName(expr) ? undefined : routerApi(program, expr, standalone))
  const writes = mutableValues(program, required, api)
  return {
    program,
    entries: [...entries].flatMap((path) => program.getSourceFile(path) ?? []),
    path: (node) => names.get(node.getSourceFile()) ?? node.getSourceFile().fileName,
    api,
    value: (expr) => {
      const resolved = resolveValue(program, expr)
      return writes.has(resolved) ? expr : resolved
    },
  }
}
