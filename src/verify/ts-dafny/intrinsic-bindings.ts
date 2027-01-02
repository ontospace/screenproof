import { unwrapExpr, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "../ast-utils"
import { createDataflowProgram } from "../ts-dataflow"
import { SYNTHETIC_LIB_PATH } from "../ts-dataflow/lib-source"

import type { ImportBindings } from "./cross-module"
import { createModuleSymbols, type CheckerIndex } from "./module-symbols"

type Identifier = import("../../lang/ts").Identifier
type Symbol = import("../../lang/ts").Symbol
type Declaration = import("../../lang/ts").VariableDeclaration
export interface IntrinsicRef {
  readonly owner: string
  readonly member?: string
}

const ERROR_CONSTRUCTORS = new Set(["Error", "RangeError", "TypeError", "SyntaxError", "ReferenceError", "EvalError", "URIError"])
const GLOBALS = new Set(["Math", "Number", "BigInt", "Object", "String", "Symbol", "Array", "Map", "Set", "Infinity", "NaN", "undefined"])
const SCALAR_GLOBALS = new Set(["Infinity", "NaN", "undefined"])
const SCALAR_NUMBER_MEMBERS: Readonly<Record<string, number>> = {
  NaN,
  MAX_SAFE_INTEGER: Number.MAX_SAFE_INTEGER,
  MIN_SAFE_INTEGER: Number.MIN_SAFE_INTEGER,
  POSITIVE_INFINITY: Infinity,
  NEGATIVE_INFINITY: -Infinity,
  MAX_VALUE: Number.MAX_VALUE,
  MIN_VALUE: Number.MIN_VALUE,
  EPSILON: Number.EPSILON,
}

export const intrinsicNumber = ({ owner, member }: IntrinsicRef): number | undefined => {
  if (owner === "Number" && member !== undefined && Object.hasOwn(SCALAR_NUMBER_MEMBERS, member)) return SCALAR_NUMBER_MEMBERS[member]
  if (member !== undefined) return undefined
  return owner === "NaN" ? NaN : owner === "Infinity" ? Infinity : undefined
}

const isIntrinsicObjectOrMethod = (ref: IntrinsicRef): boolean => !SCALAR_GLOBALS.has(ref.owner) && intrinsicNumber(ref) === undefined
const namedMember = (base: IntrinsicRef | undefined, name: string): IntrinsicRef | undefined =>
  base !== undefined && base.member === undefined && !SCALAR_GLOBALS.has(base.owner) ? { owner: base.owner, member: name } : undefined

export const createIntrinsicResolver = (ts: TsModule, entry: TsSourceFile, extra: readonly TsSourceFile[], bindings?: ImportBindings) => {
  let indexed: CheckerIndex | undefined
  const ast = async (): Promise<NonNullable<typeof indexed>> => {
    if (indexed !== undefined) return indexed
    const sources = [entry, ...extra]
    const program = await createDataflowProgram(
      ts,
      sources.map((source) => {
        const imports = bindings?.get(source.fileName)
        return { path: source.fileName, code: source.text, ...(imports ? { imports } : {}) }
      })
    )
    const originals = new Map<string, TsSourceFile>()
    const nodes = new Map<string, Map<number, TsNode>>()
    for (const source of sources) {
      const copied = program.getSourceFile(source.fileName)
      if (copied === undefined) continue
      originals.set(copied.fileName, source)
      const positions = new Map<number, TsNode>()
      const walk = (node: TsNode): void => {
        // Positive positions are identifier positions. Negative positions locate function scopes for contract text.
        if (ts.isIdentifier(node)) positions.set(node.getStart(copied), node)
        else if (ts.isFunctionLike(node)) positions.set(-1 - node.getStart(copied), node)
        ts.forEachChild(node, walk)
      }
      walk(copied)
      nodes.set(source.fileName, positions)
      nodes.set(copied.fileName, positions)
    }
    indexed = { program, nodes, originals }
    return indexed
  }

  const copiedIdentifier = async (identifier: Identifier): Promise<TsNode | undefined> => {
    const sf = identifier.getSourceFile()
    return (await ast()).nodes.get(sf.fileName)?.get(identifier.getStart(sf))
  }

  const visibleIdentifier = async (identifier: Identifier): Promise<Symbol | undefined> => {
    const copy = await copiedIdentifier(identifier)
    return copy !== undefined ? await (await ast()).program.symbolOf(copy) : undefined
  }

  const sourceBinding = async (identifier: Identifier): Promise<Symbol | undefined> => {
    const copy = await copiedIdentifier(identifier)
    if (copy === undefined) return undefined
    return ts.isShorthandPropertyAssignment(copy.parent)
      ? await (await ast()).program.checker.getShorthandAssignmentValueSymbol(copy.parent)
      : await (await ast()).program.symbolOf(copy)
  }

  const isConst = (decl: Declaration): boolean => ts.isVariableDeclarationList(decl.parent) && (decl.parent.flags & ts.NodeFlags.Const) !== 0
  const isInitialized = (decl: Declaration, use: TsNode): boolean =>
    decl.getSourceFile().fileName !== use.getSourceFile().fileName ||
    (ts.isVariableStatement(decl.parent.parent) && ts.isSourceFile(decl.parent.parent.parent)) ||
    decl.getEnd() <= use.getStart()

  const resolveSymbol = async (name: string, symbol: Symbol | undefined, use: TsNode, seen: ReadonlySet<Symbol>): Promise<IntrinsicRef | undefined> => {
    if ((symbol?.declarations ?? []).every((decl) => decl.getSourceFile().fileName === SYNTHETIC_LIB_PATH)) return GLOBALS.has(name) ? { owner: name } : undefined
    if (symbol === undefined || seen.has(symbol)) return undefined
    const decl = symbol.valueDeclaration ?? symbol.declarations?.[0]
    if (decl === undefined) return undefined
    const stack = new Set([...seen, symbol])
    if (ts.isVariableDeclaration(decl) && isConst(decl) && isInitialized(decl, use) && decl.initializer !== undefined) return await resolve(decl.initializer, stack)
    if (ts.isBindingElement(decl) && decl.initializer === undefined && decl.dotDotDotToken === undefined && ts.isObjectBindingPattern(decl.parent)) {
      const variable = decl.parent.parent
      if (!ts.isVariableDeclaration(variable) || !isConst(variable) || !isInitialized(variable, use) || variable.initializer === undefined) return undefined
      const property = decl.propertyName ?? decl.name!
      if (ts.isIdentifier(property) || ts.isStringLiteral(property)) return namedMember(await resolve(variable.initializer, stack), property.text)
    }
    return undefined
  }

  const resolve = async (expression: TsExpression, seen: ReadonlySet<Symbol> = new Set()): Promise<IntrinsicRef | undefined> => {
    const node = unwrapExpr(ts, expression)
    if (ts.isIdentifier(node)) return await resolveSymbol(node.text, await visibleIdentifier(node), node, seen)
    if (ts.isPropertyAccessExpression(node)) return namedMember(await resolve(node.expression, seen), node.name.text)
    if (ts.isElementAccessExpression(node) && ts.isStringLiteral(node.argumentExpression)) return namedMember(await resolve(node.expression, seen), node.argumentExpression.text)
    return undefined
  }

  const resolveContract = async (scope: TsNode, name: string, member?: string): Promise<IntrinsicRef | undefined> => {
    const key = -1 - scope.getStart()
    const site = (await ast()).nodes.get(scope.getSourceFile().fileName)?.get(key)
    if (site === undefined) return undefined
    const symbol = await (await ast()).program.checker.resolveName(name, site, ts.SymbolFlags.Value, false)
    const ref = await resolveSymbol(name, symbol, site, new Set())
    return member === undefined ? ref : namedMember(ref, member)
  }

  const isAliasDeclaration = async (decl: Declaration): Promise<boolean> => {
    if (!isConst(decl) || decl.initializer === undefined) return false
    const init = await resolve(decl.initializer)
    if (init === undefined || !isIntrinsicObjectOrMethod(init)) return false
    if (ts.isIdentifier(decl.name)) return true
    if (!ts.isObjectBindingPattern(decl.name) || init.member !== undefined) return false
    return decl.name.elements.every((el) => {
      const property = el.propertyName ?? el.name!
      return (
        el.initializer === undefined &&
        el.dotDotDotToken === undefined &&
        ts.isIdentifier(el.name!) &&
        (ts.isIdentifier(property) || ts.isStringLiteral(property)) &&
        isIntrinsicObjectOrMethod({ owner: init.owner, member: property.text })
      )
    })
  }

  // Exclude direct replacements of host constructors in the analyzed
  // modules. An assignment to a local with the same name is unrelated.
  const replaced = new Set<string>()
  const recordGlobalWrite = async (e: TsExpression) => {
    if (ts.isIdentifier(e)) {
      if (!ERROR_CONSTRUCTORS.has(e.text)) return
      const symbol = await sourceBinding(e)
      if ((symbol?.declarations ?? []).every((d) => d.getSourceFile().fileName === SYNTHETIC_LIB_PATH)) replaced.add(e.text)
    } else if (ts.isPropertyAccessExpression(e) || ts.isElementAccessExpression(e)) {
      const base = unwrapExpr(ts, e.expression)
      if (!ts.isIdentifier(base) || base.text !== "globalThis") return
      const key = ts.isPropertyAccessExpression(e) ? e.name.text : ts.isStringLiteral(e.argumentExpression) ? e.argumentExpression.text : "*"
      replaced.add(key)
    }
  }
  const builtinError = (name: string) => ERROR_CONSTRUCTORS.has(name) && !replaced.has(name) && !replaced.has("*")
  return { recordGlobalWrite, builtinError, resolve, resolveContract, isAliasDeclaration, sourceBinding, symbols: createModuleSymbols(ts, ast) }
}
