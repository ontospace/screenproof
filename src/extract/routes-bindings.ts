import { forEachChildAsync } from "../lang/ts/async"
import type * as TS from "../lang/ts"
import { importBinding, sourceImports } from "../frameworks/expo/source-bindings"
import { resolveLocalTsImport, unwrapExpr } from "../verify/ast-utils"
import { getOrCreateDataflowProgram, type DataflowProgram } from "../verify/ts-dataflow"

export interface Bindings {
  readonly program: DataflowProgram
  readonly entries: readonly TS.SourceFile[]
  readonly path: (node: TS.Node) => string
  readonly api: (expr: TS.Expression | TS.JsxNamespacedName) => Promise<string | undefined>
  readonly value: (expr: TS.Expression) => Promise<TS.Expression>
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

const resolveValue = async (program: DataflowProgram, expression: TS.Expression): Promise<TS.Expression> => {
  const { ts } = program
  const seen = new Set<TS.Expression>()
  let current = unwrapExpr(ts, expression)
  while (ts.isIdentifier(current) && !seen.has(current)) {
    seen.add(current)
    const decl = (await program.symbolOf(current))?.valueDeclaration
    if (decl && ts.isVariableDeclaration(decl) && ts.isIdentifier(decl.name) && (decl.parent.flags & ts.NodeFlags.Const) !== 0 && decl.initializer) {
      current = unwrapExpr(ts, decl.initializer)
    } else if (decl && ts.isExportAssignment(decl)) {
      current = unwrapExpr(ts, decl.expression)
    } else break
  }
  return current
}

const routerApi = async (program: DataflowProgram, expr: TS.Expression, standalone: boolean): Promise<string | undefined> => {
  const { ts } = program
  const suffix: string[] = []
  let root = await resolveValue(program, expr)
  while (ts.isPropertyAccessExpression(root)) {
    suffix.unshift(root.name.text)
    root = await resolveValue(program, root.expression)
  }
  if (!ts.isIdentifier(root)) return undefined
  const binding = await importBinding(program, root)
  if (binding && routers.has(binding.module)) {
    const prefix = binding.module === "@angular/router" ? "angular" : "react"
    return [prefix, ...binding.names, ...suffix].join(".")
  }
  // A standalone snippet can supply the route grammar with no import
  // environment. A local binding of the same spelling never takes this path.
  if (standalone && suffix.length === 0 && !(await program.checker.getSymbolAtLocation(root))) return `declarative.${root.text}`
  return undefined
}

/** Writes and escapes make a const array or object an incomplete description of
 * what reaches registration. Follow constant aliases before recording them. */
const mutableValues = async (program: DataflowProgram, files: Iterable<string>, api: Bindings["api"]): Promise<Set<TS.Expression>> => {
  const { ts } = program
  const writes = new Set<TS.Expression>()
  const mark = async (value: TS.Expression) => {
    let root = await resolveValue(program, value)
    while (ts.isPropertyAccessExpression(root) || ts.isElementAccessExpression(root)) root = await resolveValue(program, root.expression)
    if (ts.isArrayLiteralExpression(root) || ts.isObjectLiteralExpression(root)) writes.add(root)
  }
  const visit = async (node: TS.Node): Promise<void> => {
    if (ts.isBinaryExpression(node) && node.operatorToken.kind >= ts.SyntaxKind.FirstAssignment && node.operatorToken.kind <= ts.SyntaxKind.LastAssignment) await mark(node.left)
    if (ts.isDeleteExpression(node)) await mark(node.expression)
    if (ts.isCallExpression(node)) {
      if (ts.isPropertyAccessExpression(node.expression) || ts.isElementAccessExpression(node.expression)) await mark(node.expression.expression)
      if (node.arguments.some(ts.isIdentifier) && !(await api(node.expression))) {
        for (const arg of node.arguments) if (ts.isIdentifier(arg)) await mark(arg)
      }
    }
    await forEachChildAsync(node, visit)
  }
  for (const file of files) {
    const sf = program.getSourceFile(file)
    if (sf) await visit(sf)
  }
  return writes
}

export const routeBindings = async (ts: typeof TS, sources: ReadonlyMap<string, TS.SourceFile>, standalone: boolean): Promise<Bindings | undefined> => {
  const { entries, required } = dependencyGraph(ts, sources, standalone)
  if (entries.size === 0) return undefined
  const program = await getOrCreateDataflowProgram(
    ts,
    [...required].map((path) => ({ path, code: sources.get(path)!.text }))
  )
  const names = new Map([...required].map((path) => [program.getSourceFile(path), path]))
  const api: Bindings["api"] = async (expr) => (ts.isJsxNamespacedName(expr) ? undefined : await routerApi(program, expr, standalone))
  const writes = await mutableValues(program, required, api)
  return {
    program,
    entries: [...entries].flatMap((path) => program.getSourceFile(path) ?? []),
    path: (node) => names.get(node.getSourceFile()) ?? node.getSourceFile().fileName,
    api,
    value: async (expr) => {
      const resolved = await resolveValue(program, expr)
      return writes.has(resolved) ? expr : resolved
    },
  }
}
