import { heritageExpression } from "../../lang/ts"
import { forEachChildAsync } from "../../lang/ts/async"
import type { CallExpression, ClassDeclaration, Expression, FunctionLikeDeclaration, Node, SourceFile } from "../../lang/ts"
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

const staticImplementation = async (bindings: EffectBindings, owner: ClassDeclaration | undefined): Promise<Expression | undefined> => {
  if (owner === undefined) return undefined
  const { ts } = bindings.program
  const candidates: Expression[] = []
  for (const member of owner.members) {
    if (!ts.isPropertyDeclaration(member) || !member.modifiers?.some((modifier) => modifier.kind === ts.SyntaxKind.StaticKeyword) || member.initializer === undefined) continue
    const init = await bindings.constValue(member.initializer)
    if (!ts.isCallExpression(init) || !ts.isPropertyAccessExpression(init.expression) || init.expression.name.text !== "toLayer") continue
    const receiver = init.expression.expression
    if (receiver.kind !== ts.SyntaxKind.ThisKeyword && (owner.name === undefined || (await bindings.identity(receiver)) !== (await bindings.identity(owner.name)))) continue
    if (init.arguments[0] !== undefined) candidates.push(init.arguments[0])
  }
  return candidates.length === 1 ? candidates[0] : undefined
}

// A const binding does not freeze its contents. Recover the initializer only
// when this call consumes the local object and no other read can expose it.
const constructorOptions = async (bindings: EffectBindings, option: Expression | undefined): Promise<OptionFields | undefined> => {
  const { ts, checker } = bindings.program
  if (option === undefined) return undefined
  const use = unwrapExpr(ts, option)
  if (!ts.isIdentifier(use)) return await bindings.props(use)
  const symbol = await checker.getSymbolAtLocation(use)
  const decl = symbol?.valueDeclaration
  if (!decl || !ts.isVariableDeclaration(decl) || !ts.isIdentifier(decl.name) || !decl.initializer || !(await bindings.declaredBeforeUse(use))) return undefined
  const list = decl.parent
  if (!ts.isVariableDeclarationList(list) || (list.flags & ts.NodeFlags.Const) === 0 || !ts.isVariableStatement(list.parent)) return undefined
  if (list.parent.modifiers?.some((m) => m.kind === ts.SyntaxKind.ExportKeyword)) return undefined
  const source = use.getSourceFile()
  if (decl.getSourceFile() !== source || !ts.isExternalModule(source)) return undefined
  const escapes = async (node: Node): Promise<boolean> => {
    if (ts.isIdentifier(node) && node !== decl.name && node !== use) {
      if (node.text === "eval") return true
      if ((await checker.getSymbolAtLocation(node)) === symbol) return true
      if (ts.isShorthandPropertyAssignment(node.parent) && (await checker.getShorthandAssignmentValueSymbol(node.parent)) === symbol) return true
      if (ts.isExportSpecifier(node.parent) && (await checker.getExportSpecifierLocalTargetSymbol(node.parent)) === symbol) return true
    }
    return (await forEachChildAsync(node, escapes)) === true
  }
  return (await escapes(source)) ? undefined : await bindings.props(decl.initializer)
}

export const extractUiDefinitions = async (bindings: EffectBindings, file: SourceFile): Promise<readonly EffectUiDefinition[]> => {
  const { ts } = bindings.program
  const definitions: EffectUiDefinition[] = []
  const seen = new Set<Node>()
  const inspect = async (call: CallExpression, owner?: ClassDeclaration): Promise<boolean> => {
    const callee = await bindings.constValue(call.expression)
    const path = await bindings.path(ts.isCallExpression(callee) ? callee.expression : callee)
    const kind = path === undefined ? undefined : KIND[path]
    if (kind === undefined || path === undefined) return false
    const service = path !== "UI.Command.make"
    if (service && !ts.isCallExpression(callee)) return false
    if (seen.has(call)) return true
    seen.add(call)
    const option = call.arguments[1]
    const options = await constructorOptions(bindings, option)
    const explicit = await bindings.key(call.arguments[0])
    const line = opPosition(call, path).line
    const id = explicit ?? owner?.name?.text ?? `${kind}:${line}`
    const nameNode = owner?.name ?? (ts.isVariableDeclaration(call.parent) && ts.isIdentifier(call.parent.name) ? call.parent.name : undefined)
    const symbol = nameNode === undefined ? undefined : await bindings.identity(nameNode)
    const implementation = service ? await staticImplementation(bindings, owner) : call.arguments[2]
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
  const visit = async (node: Node): Promise<void> => {
    if (ts.isClassDeclaration(node)) {
      for (const h of node.heritageClauses ?? []) {
        if (h.token !== ts.SyntaxKind.ExtendsKeyword) continue
        for (const base of h.types.map(heritageExpression)) if (ts.isCallExpression(base)) await inspect(base, node)
      }
    }
    if (ts.isCallExpression(node)) await inspect(node)
    await forEachChildAsync(node, visit)
  }
  await visit(file)
  const bySymbol = new Map(definitions.filter((d) => d.symbol !== undefined).map((d) => [d.symbol!, d]))
  const layers = new Map<EffectUiDefinition, Expression[]>()
  const findExternalLayer = async (node: Node): Promise<void> => {
    if (ts.isCallExpression(node) && ts.isPropertyAccessExpression(node.expression) && node.expression.name.text === "toLayer") {
      const receiver = await bindings.constValue(node.expression.expression)
      const symbol = await bindings.identity(receiver)
      const definition = symbol === undefined ? undefined : bySymbol.get(symbol)
      const body = node.arguments[0]
      if (definition !== undefined && body !== undefined && definition.implementation !== body) {
        const entries = layers.get(definition) ?? []
        entries.push(body)
        layers.set(definition, entries)
      }
    }
    await forEachChildAsync(node, findExternalLayer)
  }
  await findExternalLayer(file)
  return definitions.map((d) => {
    const bodies = layers.get(d)
    if (d.implementation === undefined && bodies?.length === 1) return { ...d, implementation: bodies[0]! }
    return d
  })
}

export const uiOption = (bindings: EffectBindings, def: EffectUiDefinition, name: string): Expression | undefined => expressionProp(bindings, def.options, name)
