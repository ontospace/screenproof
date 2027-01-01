import { forEachChildAsync } from "../../../lang/ts/async"
import type { CallExpression, Expression, FunctionLikeDeclaration, Identifier, Node, SourceFile } from "../../../lang/ts"
import { lineOf, unwrapExpr, type TsModule } from "../../ast-utils"
import { createDataflowProgram, type DataflowProgram } from "../../ts-dataflow"

export interface SourceModel {
  readonly ts: TsModule
  readonly sf: SourceFile
  readonly program: DataflowProgram
  readonly calls: readonly CallExpression[]
  readonly functions: readonly FunctionLikeDeclaration[]
  readonly nodes: readonly Node[]
  readonly key: (node: Identifier) => Promise<string>
  readonly api: (expr: Expression, aliases?: ReadonlySet<Node>) => Promise<string | undefined>
  readonly expression: (expr: Expression, aliases?: ReadonlySet<Node>) => Promise<Expression>
  readonly fn: (node: Node | undefined) => Promise<FunctionLikeDeclaration | undefined>
  readonly line: (node: Node) => number
  readonly reachable: (node: Node) => Promise<boolean>
}

export const isBody = (ts: TsModule, n: Node): n is FunctionLikeDeclaration =>
  ts.isArrowFunction(n) || ts.isFunctionExpression(n) || ts.isFunctionDeclaration(n) || ts.isMethodDeclaration(n) || ts.isConstructorDeclaration(n)

const packageApis = new Map([
  ["react", "react"],
  ["react-dom", "reactDOM"],
  ["@tanstack/react-query", "query"],
  ["@tanstack/vue-query", "query"],
  ["@tanstack/solid-query", "query"],
  ["swr", "swr"],
  ["swr/immutable", "swr"],
  ["zustand", "zustand"],
  ["idb", "idb"],
  ["axios", "axios"],
  ["next/navigation", "router"],
  ["react-router", "router"],
  ["react-router-dom", "router"],
])

const ambientApis = new Map([
  ["useState", "react.useState"],
  ["useReducer", "react.useReducer"],
  ["useRef", "react.useRef"],
  ["useEffect", "react.useEffect"],
  ["useLayoutEffect", "react.useLayoutEffect"],
  ["React", "react"],
  ["flushSync", "reactDOM.flushSync"],
  ["ReactDOM", "reactDOM"],
  ["createPortal", "reactDOM.createPortal"],
  ["useQuery", "query.useQuery"],
  ["useMutation", "query.useMutation"],
  ["useQueryClient", "query.useQueryClient"],
  ["useInfiniteQuery", "query.useInfiniteQuery"],
  ["useSuspenseQuery", "query.useSuspenseQuery"],
  ["queryClient", "queryClient"],
  ["useSWR", "swr.useSWR"],
  ["useSWRImmutable", "swr.useSWRImmutable"],
  ["mutate", "swr.mutate"],
  ["create", "zustand.create"],
  ["useSearchParams", "router.useSearchParams"],
  ["useRouter", "router.useRouter"],
  ["useNavigate", "router.useNavigate"],
  ["navigate", "navigate"],
  ["router", "router"],
  ["api", "transport"],
  ["http", "transport"],
  ["client", "transport"],
])

export const sourceModel = async function (ts: TsModule, fileName: string, source: string): Promise<SourceModel> {
  const program = await createDataflowProgram(ts, [{ path: fileName, code: source }])
  const sf = program.getSourceFile(fileName)!
  const calls: CallExpression[] = []
  const functions: FunctionLikeDeclaration[] = []
  const nodes: Node[] = []
  const visit = (node: Node): void => {
    if (ts.isTypeNode(node)) return
    nodes.push(node)
    if (ts.isCallExpression(node)) calls.push(node)
    if (isBody(ts, node) && node.body) functions.push(node)
    ts.forEachChild(node, visit)
  }
  visit(sf)
  const declaration = async (id: Identifier): Promise<Node | undefined> => {
    const sym = await program.checker.getSymbolAtLocation(id)
    return sym?.valueDeclaration ?? sym?.declarations?.[0]
  }
  const constant = (decl: Node | undefined): Expression | undefined =>
    decl && ts.isVariableDeclaration(decl) && ts.isVariableDeclarationList(decl.parent) && (decl.parent.flags & ts.NodeFlags.Const) !== 0 ? decl.initializer : undefined
  const expression: SourceModel["expression"] = async (expr, aliases = new Set()) => {
    const value = unwrapExpr(ts, expr)
    if (!ts.isIdentifier(value)) return value
    const decl = await declaration(value)
    const init = constant(decl)
    if (!decl || !init || aliases.has(decl)) return value
    return await expression(init, new Set([...aliases, decl]))
  }
  const importApi = function (decl: Node): string | undefined {
    let root: Node | undefined = decl
    while (root && !ts.isImportDeclaration(root)) root = root.parent
    if (!root || !ts.isStringLiteral(root.moduleSpecifier)) return undefined
    const pkg = packageApis.get(root.moduleSpecifier.text)
    if (pkg === undefined) return undefined
    if (ts.isNamespaceImport(decl)) return pkg
    if (ts.isImportSpecifier(decl)) return `${pkg}.${(decl.propertyName ?? decl.name).text}`
    if (ts.isImportClause(decl)) return pkg === "swr" ? "swr.useSWR" : pkg
    return undefined
  }
  const api: SourceModel["api"] = async (expr, aliases = new Set()) => {
    const e = unwrapExpr(ts, expr)
    if (ts.isPropertyAccessExpression(e) || ts.isElementAccessExpression(e)) {
      const prop = ts.isPropertyAccessExpression(e) ? e.name.text : ts.isStringLiteralLike(e.argumentExpression) ? e.argumentExpression.text : undefined
      const owner = await api(e.expression, aliases)
      if (prop === undefined || owner === undefined) return undefined
      if (["window", "globalThis", "self"].includes(owner)) return prop
      return `${owner}.${prop}`
    }
    if (ts.isCallExpression(e)) {
      const target = await api(e.expression, aliases)
      if (target === "query.useQueryClient" || target === "query.QueryClient") return "queryClient"
      if (target === "router.useRouter") return "router"
      if (target === "router.useNavigate") return "navigate"
      return undefined
    }
    if (!ts.isIdentifier(e)) return undefined
    const decl = await declaration(e)
    if (!decl || decl.getSourceFile() !== sf) return ambientApis.get(e.text) ?? e.text
    const declarationStatement = ts.isVariableDeclaration(decl) ? decl.parent.parent : decl
    if (
      (ts.isVariableStatement(declarationStatement) || ts.isFunctionDeclaration(declarationStatement)) &&
      ts.getModifiers(declarationStatement)?.some((m) => m.kind === ts.SyntaxKind.DeclareKeyword)
    )
      return ambientApis.get(e.text) ?? e.text
    const imported = importApi(decl)
    if (imported !== undefined) return imported
    if (aliases.has(decl)) return undefined
    const init = constant(decl)
    if (init !== undefined) return await api(init, new Set([...aliases, decl]))
    if (ts.isBindingElement(decl) && ts.isObjectBindingPattern(decl.parent) && ts.isVariableDeclaration(decl.parent.parent)) {
      const init = constant(decl.parent.parent)
      const base = init ? await api(init, new Set([...aliases, decl])) : undefined
      const name = decl.propertyName ?? decl.name!
      if (base && (ts.isIdentifier(name) || ts.isStringLiteralLike(name))) return `${base}.${name.text}`
    }
    return undefined
  }
  const fn: SourceModel["fn"] = async (node) => {
    if (!node) return undefined
    if (isBody(ts, node) && node.body) return node
    if (!ts.isExpression(node)) return undefined
    const e = await expression(node)
    if (isBody(ts, e) && e.body) return e
    if (!ts.isIdentifier(e)) return undefined
    const decl = await declaration(e)
    return decl && isBody(ts, decl) && decl.body ? decl : undefined
  }
  const reachable: SourceModel["reachable"] = async (node) => {
    let child = node
    for (let parent = node.parent; parent; parent = parent.parent) {
      if (ts.isIfStatement(parent) || ts.isConditionalExpression(parent)) {
        const test = await program.isKnownConstantBool(ts.isIfStatement(parent) ? parent.expression : parent.condition)
        if (ts.isIfStatement(parent)) {
          if ((child === parent.thenStatement && test === false) || (child === parent.elseStatement && test === true)) return false
        } else if ((child === parent.whenTrue && test === false) || (child === parent.whenFalse && test === true)) return false
      }
      if (ts.isBlock(parent) || ts.isSourceFile(parent)) {
        for (const stmt of parent.statements) {
          if (stmt === child) break
          if (ts.isReturnStatement(stmt) || ts.isThrowStatement(stmt)) return false
        }
      }
      child = parent
    }
    return true
  }
  return {
    ts,
    sf,
    program,
    calls,
    functions,
    nodes,
    api,
    expression,
    fn,
    reachable,
    key: async (id) => (await program.symbolId(id)) ?? `ambient:${id.text}`,
    line: (n) => lineOf(sf, n),
  }
}

export const propertyName = function (ts: TsModule, name: Node): string | undefined {
  if (ts.isIdentifier(name) || ts.isStringLiteralLike(name) || ts.isNumericLiteral(name)) return name.text
  if (ts.isComputedPropertyName(name) && ts.isStringLiteralLike(name.expression)) return name.expression.text
  return undefined
}

export const ownNodes = async function (model: SourceModel, root: Node): Promise<Node[]> {
  const out: Node[] = []
  const walk = async (node: Node): Promise<void> => {
    if (node !== root && (isBody(model.ts, node) || model.ts.isTypeNode(node))) return
    if (!(await model.reachable(node))) return
    out.push(node)
    await forEachChildAsync(node, walk)
  }
  await walk(root)
  return out
}
