// Abstract evaluation of immutable dispatch bindings. A call to useState
// produces [value, dispatch], a router call produces [params, navigate].
// A mutable, unbound or unresolved callee is never given either identity.
import { forEachChildAsync, someAsync } from "../../../lang/ts/async"
import { isTypeOnlyImport } from "../../../lang/ts/compat"
import type { CallExpression, Identifier, Node, Expression, FunctionLikeDeclaration, TypeNode, Symbol as TsSymbol } from "../../../lang/ts"
import type { DataflowProgram } from "../../ts-dataflow"
import { unwrapExpr } from "../../ast-utils"

type Dispatch = "react-state" | "navigation" | "atom-action" | "updater-parameter"
type Cell = { kind: "dispatch"; owner: Dispatch; source: Node } | { kind: "api"; module: string; name: string; source: Node } | { kind: "pair"; second: Cell }
const families: ReadonlyMap<string, ReadonlyMap<string, Dispatch>> = new Map<string, ReadonlyMap<string, Dispatch>>([
  ["react", new Map<string, Dispatch>([["useState", "react-state"]])],
  ["react-router", new Map<string, Dispatch>([["useSearchParams", "navigation"]])],
  ["react-router-dom", new Map<string, Dispatch>([["useSearchParams", "navigation"]])],
  ["jotai", new Map<string, Dispatch>([["useSetAtom", "atom-action"]])],
])

export interface SetterCall {
  readonly call: CallExpression
  readonly closure: FunctionLikeDeclaration
  readonly target: Extract<Cell, { kind: "dispatch" }>
  readonly name: string
}

export const setterCalls = async (p: DataflowProgram): Promise<SetterCall[]> => {
  const { ts, checker } = p
  const known = new Map<TsSymbol, Cell | undefined>()
  const propSignature = async (t: TypeNode | undefined): Promise<boolean> => {
    if (!t) return false
    if (ts.isParenthesizedTypeNode(t)) return await propSignature(t.type)
    if (ts.isUnionTypeNode(t))
      return (
        t.types.length > 1 &&
        (await someAsync(t.types, async (a) => {
          while (ts.isParenthesizedTypeNode(a)) a = a.type
          if (!ts.isFunctionTypeNode(a) || a.parameters.length !== 1 || !a.parameters[0]?.type) return false
          const output = a.type
          const result = await checker.getTypeFromTypeNode(output)
          const agrees = async (part: TypeNode): Promise<boolean> => {
            if (!(result.flags & ts.TypeFlags.Any)) return (await checker.getTypeFromTypeNode(part)) === result
            // Unresolved imports may all check as any. Compare the
            // declared aliases rather than collapsing distinct names.
            if (!ts.isTypeReferenceNode(output) || !ts.isTypeReferenceNode(part) || output.typeArguments || part.typeArguments) return false
            const symbol = await checker.getSymbolAtLocation(output.typeName)
            return !!symbol && (await checker.getSymbolAtLocation(part.typeName)) === symbol
          }
          return (await agrees(a.parameters[0].type)) && (await someAsync(t.types, agrees))
        }))
      )
    return false
  }
  const parameter = async (param: import("../../../lang/ts").ParameterDeclaration, key?: string): Promise<Cell | undefined> => {
    const type = await checker.getTypeAtLocation(param)
    const property = key ? await type.getProperty(key) : undefined
    const declaration = property?.valueDeclaration ?? property?.declarations?.[0]
    const binding = key ? (declaration && ts.isPropertySignature(declaration) ? declaration.type : undefined) : param.type
    if (
      binding &&
      ts.isFunctionTypeNode(binding) &&
      binding.parameters.length === 1 &&
      binding.type.kind === ts.SyntaxKind.VoidKeyword &&
      (await propSignature(binding.parameters[0]?.type))
    )
      return { kind: "dispatch", owner: "updater-parameter", source: binding }
    return
  }
  const load = async (id: Identifier): Promise<Cell | undefined> => {
    const sym = await checker.getSymbolAtLocation(id)
    if (!sym) return
    if (known.has(sym)) return known.get(sym)
    known.set(sym, undefined)
    const decl = sym.valueDeclaration ?? sym.declarations?.[0]
    if (!decl) return
    const result = await lower(decl)
    known.set(sym, result)
    return result
  }
  const lower = async (node: Node): Promise<Cell | undefined> => {
    if (ts.isImportSpecifier(node) || ts.isNamespaceImport(node) || ts.isImportClause(node)) {
      let n: Node = node
      while (n.parent && !ts.isImportDeclaration(n)) n = n.parent
      if (
        !ts.isImportDeclaration(n) ||
        p.resolveSourceFile(n.getSourceFile().fileName, ts.isStringLiteralLike(n.moduleSpecifier) ? n.moduleSpecifier.text : "") ||
        !ts.isStringLiteralLike(n.moduleSpecifier) ||
        isTypeOnlyImport(n.importClause) ||
        (ts.isImportSpecifier(node) && node.isTypeOnly)
      )
        return
      const name = ts.isImportSpecifier(node) ? (node.propertyName ?? node.name).text : "*"
      return { kind: "api", module: n.moduleSpecifier.text, name, source: node }
    }
    if (ts.isParameter(node)) return await parameter(node)
    if (ts.isVariableDeclaration(node) && ts.isVariableDeclarationList(node.parent) && node.parent.flags & ts.NodeFlags.Const && node.initializer)
      return await evaluate(node.initializer)
    if (ts.isBindingElement(node) && !node.initializer && !node.dotDotDotToken) {
      const container = node.parent.parent
      if (ts.isObjectBindingPattern(node.parent) && ts.isParameter(container)) {
        const key = node.propertyName ?? node.name!
        return ts.isIdentifier(key) ? await parameter(container, key.text) : undefined
      }
      if (!ts.isVariableDeclaration(container) || !container.initializer || (ts.isIdentifier(unwrapExpr(ts, container.initializer)) && ts.isArrayBindingPattern(node.parent)))
        return
      const value = await lower(container)
      if (ts.isArrayBindingPattern(node.parent) && node.parent.elements[1] === node && value?.kind === "pair") return value.second
      const key = node.propertyName ?? node.name!
      if (ts.isObjectBindingPattern(node.parent) && ts.isIdentifier(key) && value?.kind === "api" && value.name === "*") return { ...value, name: key.text }
    }
    return
  }
  const evaluate = async (expr: Expression): Promise<Cell | undefined> => {
    const n = unwrapExpr(ts, expr)
    if (ts.isIdentifier(n)) {
      // A const binding to a pair does not make its slots immutable.
      const cell = await load(n)
      return cell?.kind === "pair" ? undefined : cell
    }
    if (ts.isPropertyAccessExpression(n)) {
      const parent = await evaluate(n.expression)
      if (parent?.kind === "api" && parent.name === "*") return { ...parent, name: n.name.text }
    }
    if (ts.isElementAccessExpression(n) && ts.isNumericLiteral(n.argumentExpression) && Number(n.argumentExpression.text) === 1) {
      const pair = await evaluate(n.expression)
      if (pair?.kind === "pair") return pair.second
    }
    if (ts.isCallExpression(n)) {
      const target = await evaluate(n.expression)
      if (target?.kind !== "api") return
      const owner = families.get(target.module)?.get(target.name)
      if (!owner) return
      const sink: Cell = { kind: "dispatch", owner, source: n }
      return owner === "atom-action" ? sink : { kind: "pair", second: sink }
    }
    return
  }
  const result: SetterCall[] = []
  const visit = async (n: Node): Promise<void> => {
    if (ts.isTypeNode(n)) return
    if (ts.isCallExpression(n) && n.arguments.length) {
      const fn = unwrapExpr(ts, n.arguments[0]!)
      if (
        (ts.isArrowFunction(fn) || ts.isFunctionExpression(fn)) &&
        fn.parameters.length === 1 &&
        ts.isIdentifier(fn.parameters[0]!.name) &&
        !fn.parameters[0]!.initializer &&
        !fn.asteriskToken &&
        !(ts.getCombinedModifierFlags(fn) & ts.ModifierFlags.Async)
      ) {
        const target = await evaluate(n.expression)
        if (target?.kind === "dispatch") result.push({ call: n, closure: fn, target, name: n.expression.getText() })
      }
    }
    await forEachChildAsync(n, visit)
  }
  for (const file of p.program.getSourceFiles()) if (!file.isDeclarationFile) await visit(file)
  return result
}
