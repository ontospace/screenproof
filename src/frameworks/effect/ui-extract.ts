import type { CallExpression, ClassDeclaration, Expression, FunctionLikeDeclaration, Node, SourceFile } from "typescript"
import { unwrapExpr } from "../../verify/ast-utils"
import { expressionProp, type EffectBindings } from "./bindings"
import { opPosition } from "./extract-helpers"

export type EffectUiKind = "command" | "query" | "infinite" | "stream"
type OptionFields = ReadonlyMap<string, Expression | FunctionLikeDeclaration>

export interface EffectUiDefinition {
  readonly kind: EffectUiKind
  readonly id: string
  readonly line: number
  readonly symbol?: string
  readonly node: Node
  readonly options?: OptionFields
  readonly implementation?: Expression | FunctionLikeDeclaration
  readonly service: boolean
}

const KIND: Readonly<Record<string, EffectUiKind>> = {
  "UI.Command.Service": "command",
  "UI.Command.make": "command",
  "UI.Query.Service": "query",
  "UI.Query.InfiniteService": "infinite",
  "UI.Query.StreamService": "stream",
}

const staticImplementation = (bindings: EffectBindings, owner: ClassDeclaration | undefined): Expression | undefined => {
  if (owner === undefined) return undefined
  const { ts } = bindings.program
  const candidates: Expression[] = []
  for (const member of owner.members) {
    if (!ts.isPropertyDeclaration(member) || !member.modifiers?.some((modifier) => modifier.kind === ts.SyntaxKind.StaticKeyword) || member.initializer === undefined) continue
    const init = bindings.constValue(member.initializer)
    if (!ts.isCallExpression(init) || !ts.isPropertyAccessExpression(init.expression) || init.expression.name.text !== "toLayer") continue
    const receiver = init.expression.expression
    if (receiver.kind !== ts.SyntaxKind.ThisKeyword && (owner.name === undefined || bindings.identity(receiver) !== bindings.identity(owner.name))) continue
    if (init.arguments[0] !== undefined) candidates.push(init.arguments[0])
  }
  return candidates.length === 1 ? candidates[0] : undefined
}

// A const binding does not freeze its contents. Recover the initializer only
// when this call consumes the local object and no other read can expose it.
const constructorOptions = (bindings: EffectBindings, option: Expression | undefined): OptionFields | undefined => {
  const { ts, checker } = bindings.program
  if (option === undefined) return undefined
  const use = unwrapExpr(ts, option)
  if (!ts.isIdentifier(use)) return bindings.props(use)
  const symbol = checker.getSymbolAtLocation(use)
  const decl = symbol?.valueDeclaration
  if (!decl || !ts.isVariableDeclaration(decl) || !ts.isIdentifier(decl.name) || !decl.initializer || !bindings.declaredBeforeUse(use)) return undefined
  const list = decl.parent
  if (!ts.isVariableDeclarationList(list) || (list.flags & ts.NodeFlags.Const) === 0 || !ts.isVariableStatement(list.parent)) return undefined
  if (list.parent.modifiers?.some((m) => m.kind === ts.SyntaxKind.ExportKeyword)) return undefined
  const source = use.getSourceFile()
  if (decl.getSourceFile() !== source || !ts.isExternalModule(source)) return undefined
  const escapes = (node: Node): boolean => {
    if (ts.isIdentifier(node) && node !== decl.name && node !== use) {
      if (node.text === "eval") return true
      if (checker.getSymbolAtLocation(node) === symbol) return true
      if (ts.isShorthandPropertyAssignment(node.parent) && checker.getShorthandAssignmentValueSymbol(node.parent) === symbol) return true
      if (ts.isExportSpecifier(node.parent) && checker.getExportSpecifierLocalTargetSymbol(node.parent) === symbol) return true
    }
    return ts.forEachChild(node, escapes) === true
  }
  return escapes(source) ? undefined : bindings.props(decl.initializer)
}

export const extractUiDefinitions = (bindings: EffectBindings, file: SourceFile): readonly EffectUiDefinition[] => {
  const { ts } = bindings.program
  const definitions: EffectUiDefinition[] = []
  const seen = new Set<Node>()
  const inspect = (call: CallExpression, owner?: ClassDeclaration): boolean => {
    const callee = bindings.constValue(call.expression)
    const path = bindings.path(ts.isCallExpression(callee) ? callee.expression : callee)
    const kind = path === undefined ? undefined : KIND[path]
    if (kind === undefined || path === undefined) return false
    const service = path !== "UI.Command.make"
    if (service && !ts.isCallExpression(callee)) return false
    if (seen.has(call)) return true
    seen.add(call)
    const option = call.arguments[1]
    const options = constructorOptions(bindings, option)
    const explicit = bindings.key(call.arguments[0])
    const line = opPosition(call, path).line
    const id = explicit ?? owner?.name?.text ?? `${kind}:${line}`
    const nameNode = owner?.name ?? (ts.isVariableDeclaration(call.parent) && ts.isIdentifier(call.parent.name) ? call.parent.name : undefined)
    const symbol = nameNode === undefined ? undefined : bindings.identity(nameNode)
    const implementation = service ? staticImplementation(bindings, owner) : call.arguments[2]
    definitions.push({
      kind,
      id,
      line,
      node: call,
      service,
      ...(symbol !== undefined ? { symbol } : {}),
      ...(options !== undefined && explicit !== undefined ? { options } : {}),
      ...(implementation !== undefined ? { implementation } : {}),
    })
    return true
  }
  const visit = (node: Node): void => {
    if (ts.isClassDeclaration(node)) {
      for (const h of node.heritageClauses ?? []) {
        if (h.token !== ts.SyntaxKind.ExtendsKeyword) continue
        for (const t of h.types) if (ts.isCallExpression(t.expression)) inspect(t.expression, node)
      }
    }
    if (ts.isCallExpression(node)) inspect(node)
    ts.forEachChild(node, visit)
  }
  visit(file)
  const bySymbol = new Map(definitions.filter((d) => d.symbol !== undefined).map((d) => [d.symbol!, d]))
  const layers = new Map<EffectUiDefinition, Expression[]>()
  const findExternalLayer = (node: Node): void => {
    if (ts.isCallExpression(node) && ts.isPropertyAccessExpression(node.expression) && node.expression.name.text === "toLayer") {
      const receiver = bindings.constValue(node.expression.expression)
      const symbol = bindings.identity(receiver)
      const definition = symbol === undefined ? undefined : bySymbol.get(symbol)
      const body = node.arguments[0]
      if (definition !== undefined && body !== undefined && definition.implementation !== body) {
        const entries = layers.get(definition) ?? []
        entries.push(body)
        layers.set(definition, entries)
      }
    }
    ts.forEachChild(node, findExternalLayer)
  }
  findExternalLayer(file)
  return definitions.map((d) => {
    const bodies = layers.get(d)
    if (d.implementation === undefined && bodies?.length === 1) return { ...d, implementation: bodies[0]! }
    return d
  })
}

export const uiOption = (bindings: EffectBindings, def: EffectUiDefinition, name: string): Expression | undefined => expressionProp(bindings, def.options, name)
