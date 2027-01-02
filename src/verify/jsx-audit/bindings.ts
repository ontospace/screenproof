import type { FunctionLikeDeclaration, Identifier, Node, SourceFile, Symbol } from "../../lang/ts"
import { literal } from "../hydration/terms"
import { builtin, done, opaque, positionKey, scalar, thrown, UNDEFINED, type Frame, type Model, type Path, type State, type Value } from "./model"
import { exportSymbols, importBinding, localSource, reactBinding } from "./source-index"

export const isFunction = (model: Model, node: Node): node is FunctionLikeDeclaration => {
  const { ts } = model.program
  return ts.isArrowFunction(node) || ts.isFunctionDeclaration(node) || ts.isFunctionExpression(node) || ts.isMethodDeclaration(node)
}

export const moduleFrame = (model: Model, file: SourceFile): Frame => {
  const cached = model.moduleFrames.get(file)
  if (cached) return cached
  const frame = { id: -1 - model.moduleFrames.size, file, depth: 0 }
  model.moduleFrames.set(file, frame)
  return frame
}

const owner = (model: Model, frame: Frame, node: Node): Frame | undefined => {
  const { ts } = model.program
  let current = node.parent
  while (current && !ts.isSourceFile(current) && !isFunction(model, current)) current = current.parent
  if (!current) return undefined
  if (ts.isSourceFile(current)) return moduleFrame(model, current)
  for (let active: Frame | undefined = frame; active; active = active.closure) {
    if (active.fn === current) return active
  }
  return undefined
}

const declarationOf = (symbol: Symbol | undefined): Node | undefined => symbol?.valueDeclaration ?? symbol?.declarations?.[0]

export const bindingSlot = async (model: Model, state: State, node: Node): Promise<string | undefined> => {
  const symbol = await model.program.symbolOf(node)
  const declaration = declarationOf(symbol)
  const scope = declaration && owner(model, state.frame, declaration)
  const identity = scope && (await model.program.symbolId(declaration && "name" in declaration && declaration.name ? (declaration.name as Node) : node))
  return identity === undefined ? undefined : `${scope?.id}:${identity}`
}

export const functionValue = (state: State, fn: FunctionLikeDeclaration, frame: Frame, hoisted = false): Path => {
  const id = hoisted ? `${frame.id}:${positionKey(fn)}` : String(state.nextId)
  return { state: hoisted ? state : { ...state, nextId: state.nextId + 1 }, value: { kind: "function", id, fn, frame } }
}

const importedValue = async (model: Model, state: State, declaration: Node): Promise<Path[] | undefined> => {
  const binding = importBinding(model.program.ts, declaration)
  if (!binding) return undefined
  const { specifier, member } = binding
  const module = localSource(model, declaration.getSourceFile(), specifier)
  if (module) return member === "*" ? done(state, builtin(`module:${module.fileName}`)) : await readExport(model, state, module, member)
  const runtime = reactBinding(specifier, member)
  return done(state, runtime ? builtin(runtime) : opaque(`The external import ${JSON.stringify(specifier)} has no execution model.`))
}

export const readDeclaration = async (model: Model, state: State, declaration: Node, at: Node): Promise<Path[]> => {
  const { ts } = model.program
  const imported = await importedValue(model, state, declaration)
  if (imported) return imported
  if (isFunction(model, declaration) && ts.isFunctionDeclaration(declaration) && declaration.body) {
    const scope = owner(model, state.frame, declaration)
    if (scope) return [functionValue(state, declaration, scope, true)]
  }
  if ((ts.isVariableDeclaration(declaration) || ts.isParameter(declaration) || ts.isBindingElement(declaration)) && ts.isIdentifier(declaration.name!)) {
    const key = await bindingSlot(model, state, declaration.name!)
    const entry = key === undefined ? undefined : state.slots.get(key)
    if (entry) return done(state, entry)
    if (
      ts.isVariableDeclaration(declaration) &&
      ts.isVariableStatement(declaration.parent.parent) &&
      ts.getModifiers(declaration.parent.parent)?.some((modifier) => modifier.kind === ts.SyntaxKind.DeclareKeyword)
    ) {
      return done(state, opaque(`The ambient binding ${declaration.name.text} is supplied by the runtime.`))
    }
    if (ts.isVariableDeclaration(declaration) && (declaration.parent.flags & (ts.NodeFlags.Let | ts.NodeFlags.Const)) === 0) return done(state, UNDEFINED)
    if (ts.isVariableDeclaration(declaration) && declaration.getSourceFile() === state.frame.file && state.frame.depth === 0) {
      return done(state, thrown(`${declaration.name.text} was read before its lexical binding was initialized.`))
    }
    return done(state, opaque(`The binding ${declaration.name!.text} has no established reaching definition.`))
  }
  if (ts.isExportAssignment(declaration))
    return done(state, state.slots.get(`export:${declaration.getSourceFile().fileName}:${declaration.pos}`) ?? opaque("The default export has no evaluated value."))
  return done(state, opaque(`The declaration at ${positionKey(at)} has no modeled runtime value.`))
}

export const readExport = async (model: Model, state: State, file: SourceFile, member: string, seen = new Set<string>()): Promise<Path[]> => {
  const { checker, ts } = model.program
  const id = JSON.stringify([file.fileName, member])
  if (seen.has(id)) return done(state, opaque(`Cyclic export binding for ${member}.`))
  seen.add(id)
  const exported = (await exportSymbols(model, file)).find(({ name }) => name === member)
  const declaration = declarationOf(exported)
  if (declaration && ts.isExportSpecifier(declaration) && !declaration.isTypeOnly && !declaration.parent.parent.isTypeOnly) {
    const external = declaration.parent.parent.moduleSpecifier
    const name = (declaration.propertyName ?? declaration.name).text
    if (external && ts.isStringLiteral(external)) {
      const local = localSource(model, declaration.getSourceFile(), external.text)
      if (local) return await readExport(model, state, local, name, seen)
      const runtime = reactBinding(external.text, name)
      if (runtime) return done(state, builtin(runtime))
    } else {
      const local = await checker.getExportSpecifierLocalTargetSymbol(declaration)
      const owner = declarationOf(local)
      if (owner && owner !== declaration) return await readDeclaration(model, state, owner, declaration)
    }
  }
  const resolved = exported && (exported.flags & ts.SymbolFlags.Alias) !== 0 ? await checker.getAliasedSymbol(exported) : exported
  const target = declarationOf(resolved)
  if (target) return await readDeclaration(model, state, target, target)
  return done(state, opaque(`Cannot resolve module export ${member}.`))
}

const ambient = (name: string): Value | undefined => {
  if (name === "undefined") return UNDEFINED
  if (name === "NaN" || name === "Infinity") return scalar(literal(name === "NaN" ? NaN : Infinity))
  if (name === "React") return builtin("react")
  if (["String", "Boolean", "Number", "Object", "Array", "JSON", "Math", "URL", "Set", "Map"].includes(name)) return builtin(name)
  return undefined
}

export const readName = async (model: Model, state: State, node: Identifier, shorthand = false): Promise<Path[]> => {
  const { checker } = model.program
  const symbol = shorthand ? await checker.getShorthandAssignmentValueSymbol(node.parent) : await checker.getSymbolAtLocation(node)
  const declaration = declarationOf(symbol)
  if (declaration && !declaration.getSourceFile().fileName.startsWith("/__sp_dataflow_lib/")) return await readDeclaration(model, state, declaration, node)
  return done(state, ambient(node.text) ?? opaque(`The runtime binding ${node.text} is unresolved.`))
}
