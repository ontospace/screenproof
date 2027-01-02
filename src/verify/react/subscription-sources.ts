import type { CallExpression, Expression, FunctionDeclaration, Identifier, ObjectLiteralExpression, Statement, VariableDeclaration } from "../../lang/ts"
import { unwrapExpr, type TsNode, type TsSourceFile } from "../ast-utils"
import type { DataflowProgram } from "../ts-dataflow"
import { importInfo } from "./bindings"
import type { Component, Fn, Runtime } from "./model"

type Program = DataflowProgram
const effectTiming = new Map([
  ["useEffect", "passive"],
  ["useLayoutEffect", "layout"],
  ["useInsertionEffect", "insertion"],
] as const)
const isFn = ({ ts }: Program, n: TsNode): n is Fn =>
  ts.isArrowFunction(n) ||
  ts.isFunctionExpression(n) ||
  ts.isFunctionDeclaration(n) ||
  ts.isConstructorDeclaration(n) ||
  ts.isMethodDeclaration(n) ||
  ts.isGetAccessorDeclaration(n) ||
  ts.isSetAccessorDeclaration(n)

export const sourceNodes = (program: Program, root: TsNode, nested = true): TsNode[] => {
  const nodes: TsNode[] = []
  const walk = (n: TsNode) => {
    if (program.ts.isTypeNode(n) || (!nested && n !== root && program.ts.isFunctionLike(n))) return
    nodes.push(n)
    program.ts.forEachChild(n, walk)
  }
  walk(root)
  return nodes
}

export const ownerFunction = (program: Program, node: TsNode): Fn | undefined => {
  for (let n = node.parent; n; n = n.parent) if (isFn(program, n)) return n
  return undefined
}

const reactImportedName = async (rt: Runtime, raw: Expression): Promise<string | undefined> => {
  const { ts } = rt.program
  const target = unwrapExpr(ts, raw)
  const root = ts.isPropertyAccessExpression(target) ? target.expression : target
  if (!ts.isIdentifier(root)) return
  const d = (await rt.program.symbolOf(root))?.declarations?.[0]
  const imported = d && importInfo(rt, d)
  if (imported?.from !== "react") return
  if (ts.isPropertyAccessExpression(target)) return imported.name === "*" ? target.name.text : undefined
  return imported.name
}

export interface SubscriptionSite {
  readonly component: Component
  readonly timing: "passive" | "layout" | "insertion"
  readonly hook: CallExpression
  readonly setup: Fn
  readonly receiver: Identifier
  readonly member: string
  readonly acquisition: CallExpression
}

export const subscriptionSites = async (rt: Runtime): Promise<SubscriptionSite[]> => {
  const { ts } = rt.program
  const sites: SubscriptionSite[] = []
  const { component } = rt
  for (const hook of sourceNodes(rt.program, component.fn, false)) {
    if (!ts.isCallExpression(hook)) continue
    const imported = await reactImportedName(rt, hook.expression)
    if (imported !== "useEffect" && imported !== "useLayoutEffect" && imported !== "useInsertionEffect") continue
    const timing = effectTiming.get(imported)!
    if (!hook.arguments.length) continue
    const setup = unwrapExpr(ts, hook.arguments[0]!)
    if ((!ts.isArrowFunction(setup) && !ts.isFunctionExpression(setup)) || !setup.body) continue
    for (const acquisition of sourceNodes(rt.program, setup, false)) {
      if (!ts.isCallExpression(acquisition) || !ts.isPropertyAccessExpression(acquisition.expression) || !acquisition.arguments.length) continue
      const receiver = unwrapExpr(ts, acquisition.expression.expression)
      if (!ts.isIdentifier(receiver)) continue
      const binding = (await rt.program.symbolOf(receiver))?.valueDeclaration
      if (!binding || ownerFunction(rt.program, binding) !== component.fn) continue
      sites.push({ component, timing, hook, setup, receiver, member: acquisition.expression.name.text, acquisition })
    }
  }
  return sites
}

type FactoryLink = { readonly factory: FunctionDeclaration; readonly origin?: CallExpression }
export interface SubscriptionSource extends FactoryLink {
  readonly implementation: Fn
  readonly initializers: readonly Statement[]
}

const objectMember = (program: Program, object: ObjectLiteralExpression, name: string) => {
  const { ts } = program
  for (let i = object.properties.length - 1; i >= 0; i--) {
    const property = object.properties[i]!
    if (ts.isSpreadAssignment(property) || !property.name || ts.isComputedPropertyName(property.name)) return
    if ((ts.isIdentifier(property.name) || ts.isStringLiteralLike(property.name)) && property.name.text === name) return property
  }
  return undefined
}

const creationCall = async (rt: Runtime, expression: Expression): Promise<CallExpression | undefined> => {
  const { ts } = rt.program
  const raw = unwrapExpr(ts, expression)
  if (!ts.isCallExpression(raw)) return
  if ((await reactImportedName(rt, raw.expression)) !== "useMemo") return raw
  const callback = raw.arguments[0]
  if (!callback || !ts.isArrowFunction(callback) || ts.isBlock(callback.body)) return
  const result = unwrapExpr(ts, callback.body)
  return ts.isCallExpression(result) ? result : undefined
}

const factoryOrigin = async (rt: Runtime, site: SubscriptionSite): Promise<FactoryLink[]> => {
  const { ts } = rt.program
  const decl = (await rt.program.symbolOf(site.receiver))?.valueDeclaration
  if (!decl) return []
  if (ts.isVariableDeclaration(decl) && decl.initializer) {
    const call = await creationCall(rt, decl.initializer)
    const factory = call && (await rt.program.resolveCalleeDecl(call))
    return call && factory && ts.isFunctionDeclaration(factory) ? [{ factory, origin: call }] : []
  }
  // A memo can return a wrapper record whose field forwards a factory
  // value through a cache. Resolve each write to the same lexical cell.
  if (!ts.isBindingElement(decl) || !ts.isObjectBindingPattern(decl.parent) || !ts.isVariableDeclaration(decl.parent.parent)) return []
  const variable = decl.parent.parent
  if (!variable.initializer) return []
  const call = await creationCall(rt, variable.initializer)
  const wrapper = call && (await rt.program.resolveCalleeDecl(call))
  if (!wrapper?.body || !ts.isBlock(wrapper.body)) return []
  const fieldName = (decl.propertyName ?? decl.name).getText()
  const nodes = sourceNodes(rt.program, wrapper.body, false)
  const roots: FactoryLink[] = []
  for (const exit of nodes) {
    if (!ts.isReturnStatement(exit) || !exit.expression || !ts.isObjectLiteralExpression(exit.expression)) continue
    const field = objectMember(rt.program, exit.expression, fieldName)
    if (!field || !ts.isPropertyAssignment(field)) continue
    const forwarded = unwrapExpr(ts, field.initializer)
    if (!ts.isPropertyAccessExpression(forwarded) || !ts.isIdentifier(forwarded.expression)) continue
    const holder = await rt.program.symbolId(forwarded.expression)
    if (!holder) continue
    for (const write of nodes) {
      if (
        !ts.isBinaryExpression(write) ||
        write.operatorToken.kind !== ts.SyntaxKind.EqualsToken ||
        !ts.isPropertyAccessExpression(write.left) ||
        !ts.isIdentifier(write.left.expression) ||
        write.left.name.text !== forwarded.name.text ||
        (await rt.program.symbolId(write.left.expression)) !== holder ||
        !ts.isCallExpression(write.right)
      )
        continue
      const factory = await rt.program.resolveCalleeDecl(write.right)
      if (factory && ts.isFunctionDeclaration(factory) && !roots.some((item) => item.origin === write.right)) roots.push({ factory, origin: write.right })
    }
  }
  return roots
}

const typedFactories = async (program: Program, site: SubscriptionSite): Promise<FactoryLink[]> => {
  const { ts, checker } = program
  const member = await (await checker.getTypeAtLocation(site.receiver)).getProperty(site.member)
  const declarations = member?.declarations
  if (!declarations?.length) return []
  const sources = new Set<TsSourceFile>(declarations.map((decl) => decl.getSourceFile()).filter((sf) => !sf.isDeclarationFile))
  const matches: FactoryLink[] = []
  for (const source of sources)
    for (const node of source.statements) {
      if (!ts.isFunctionDeclaration(node) || !node.body || !node.type) continue
      const props = await (await checker.getTypeFromTypeNode(node.type)).getProperty(site.member)
      if (props?.declarations?.some((candidate) => declarations.includes(candidate))) matches.push({ factory: node })
    }
  return matches
}

const isVariable = (program: Program, statement: Statement, declaration: VariableDeclaration) =>
  program.ts.isVariableStatement(statement) && statement.declarationList.declarations.includes(declaration)

const factoryObjects = async (program: Program, factory: FunctionDeclaration): Promise<ObjectLiteralExpression[]> => {
  const { ts } = program
  if (!factory.body) return []
  const { statements } = factory.body
  const objects: ObjectLiteralExpression[] = []
  for (const exit of statements) {
    if (!ts.isReturnStatement(exit) || !exit.expression) continue
    const result = unwrapExpr(ts, exit.expression)
    if (ts.isObjectLiteralExpression(result)) objects.push(result)
    if (!ts.isIdentifier(result)) continue
    const id = await program.symbolId(result)
    if (!id) continue
    const declaration = (await program.symbolOf(result))?.valueDeclaration
    if (declaration && ts.isVariableDeclaration(declaration) && declaration.initializer && statements.some((st) => isVariable(program, st, declaration))) {
      const value = unwrapExpr(ts, declaration.initializer)
      if (ts.isObjectLiteralExpression(value)) objects.push(value)
    }
    for (const st of statements) {
      if (st === exit) break
      if (!ts.isExpressionStatement(st)) continue
      const expression = st.expression
      if (
        ts.isBinaryExpression(expression) &&
        expression.operatorToken.kind === ts.SyntaxKind.EqualsToken &&
        ts.isIdentifier(expression.left) &&
        (await program.symbolId(expression.left)) === id &&
        ts.isObjectLiteralExpression(expression.right)
      )
        objects.push(expression.right)
    }
  }
  return objects
}

const capturedInitializers = async (program: Program, factory: FunctionDeclaration, implementation: Fn): Promise<Statement[]> => {
  const { ts } = program
  if (!factory.body) return []
  const pending: TsNode[] = [implementation]
  const statements = new Set<Statement>()
  for (const root of pending)
    for (const n of sourceNodes(program, root)) {
      if (!ts.isIdentifier(n)) continue
      const declaration = (await program.symbolOf(n))?.valueDeclaration
      if (!declaration || !ts.isVariableDeclaration(declaration)) continue
      const statement = declaration.parent.parent
      if (!ts.isVariableStatement(statement) || statement.parent !== factory.body || statements.has(statement)) continue
      statements.add(statement)
      pending.push(statement)
    }
  return factory.body.statements.filter((statement) => statements.has(statement))
}

export const subscriptionSources = async (rt: Runtime, site: SubscriptionSite): Promise<SubscriptionSource[]> => {
  const { ts } = rt.program
  const sources: SubscriptionSource[] = []
  const linked = await factoryOrigin(rt, site)
  for (const entry of linked.length ? linked : await typedFactories(rt.program, site))
    for (const object of await factoryObjects(rt.program, entry.factory)) {
      const property = objectMember(rt.program, object, site.member)
      if (!property) continue
      const value = ts.isMethodDeclaration(property)
        ? property
        : ts.isShorthandPropertyAssignment(property)
          ? (await rt.program.checker.getShorthandAssignmentValueSymbol(property))?.valueDeclaration
          : ts.isPropertyAssignment(property)
            ? unwrapExpr(ts, property.initializer)
            : undefined
      const implementation = value && ts.isVariableDeclaration(value) && value.initializer ? unwrapExpr(ts, value.initializer) : value
      if (!implementation || !isFn(rt.program, implementation) || !implementation.body) continue
      const initializers = await capturedInitializers(rt.program, entry.factory, implementation)
      if (initializers.length) sources.push({ ...entry, implementation, initializers })
    }
  return sources
}
