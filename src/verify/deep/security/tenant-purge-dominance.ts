// Dominance-backed boundary update facts and function-local binding escape checks for tenant-purge verification.
import type * as tsModule from "../../../lang/ts"
import { buildCfg, createDataflowProgram, queryFactDominates, type CfgOp, type DataflowProgram } from "../../ts-dataflow"

type TsModule = typeof tsModule
type TsNode = tsModule.Node
type TsSourceFile = tsModule.SourceFile

export type UpdateKind = "inc" | "assign"
export type UpdateMatcher = (ts: TsModule, n: TsNode, name: string) => boolean

const isFunctionLike = (ts: TsModule, n: TsNode): n is tsModule.FunctionLikeDeclaration =>
  ts.isFunctionDeclaration(n) ||
  ts.isFunctionExpression(n) ||
  ts.isArrowFunction(n) ||
  ts.isMethodDeclaration(n) ||
  ts.isGetAccessor(n) ||
  ts.isSetAccessor(n) ||
  ts.isConstructorDeclaration(n)

const findNodeAt = (ts: TsModule, sf: TsSourceFile, pos: number, end: number, kind: tsModule.SyntaxKind): tsModule.FunctionLikeDeclaration | undefined => {
  let found: tsModule.FunctionLikeDeclaration | undefined
  const walk = (n: TsNode): void => {
    if (found !== undefined || n.end < pos || n.pos > end) return
    if (n.pos === pos && n.end === end && n.kind === kind && isFunctionLike(ts, n)) {
      found = n
      return
    }
    ts.forEachChild(n, walk)
  }
  walk(sf)
  return found
}

const moduleLetSymbol = async (ts: TsModule, prog: DataflowProgram, sf: TsSourceFile, name: string): Promise<string | undefined> => {
  for (const stmt of sf.statements) {
    if (!ts.isVariableStatement(stmt)) continue
    for (const d of stmt.declarationList.declarations) {
      if (ts.isIdentifier(d.name) && d.name.text === name) return await prog.symbolId(d.name)
    }
  }
  return undefined
}

/** Per-call cache of in-memory checker programs, one per boundary source file. */
export type DominanceProgramCache = Map<TsSourceFile, DataflowProgram | undefined>

const programFor = async (ts: TsModule, sf: TsSourceFile, cache: DominanceProgramCache): Promise<DataflowProgram | undefined> => {
  if (cache.has(sf)) return cache.get(sf)
  let prog: DataflowProgram | undefined
  try {
    prog = await createDataflowProgram(ts, [{ path: sf.fileName, code: sf.text }])
  } catch (error) {
    if (!(error instanceof Error)) throw error
    prog = undefined
  }
  cache.set(sf, prog)
  return prog
}

/**
 * Decide whether a boundary function updates module `let` `name` on every normal exit, using the shared
 * basic-block CFG and fail-closed dominance query. Returns `undefined` when the CFG cannot decide (the caller
 * then keeps its structural must-update result), so an unmodelled path never upgrades to a proof.
 */
export const boundaryUpdateDominatesExits = async (
  ts: TsModule,
  boundary: { readonly statements: readonly tsModule.Statement[]; readonly sourceFile?: TsSourceFile },
  name: string,
  matches: UpdateMatcher,
  cache: DominanceProgramCache
): Promise<boolean | undefined> => {
  const first = boundary.statements[0]
  const fnNode = first?.parent?.parent
  const sf = boundary.sourceFile ?? first?.getSourceFile()
  if (fnNode === undefined || sf === undefined || !isFunctionLike(ts, fnNode)) return undefined
  const prog = await programFor(ts, sf, cache)
  const progSf = prog?.getSourceFile(sf.fileName)
  if (prog === undefined || progSf === undefined) return undefined
  const fn = findNodeAt(ts, progSf, fnNode.pos, fnNode.end, fnNode.kind)
  const sym = await moduleLetSymbol(ts, prog, progSf, name)
  if (fn === undefined || sym === undefined) return undefined
  const graph = await buildCfg(prog, fn)
  if (graph.exitIds.length === 0) return false
  const isUpdate = (op: CfgOp): boolean => op.kind === "assign" && op.symbolId === sym && op.propPath === undefined && matches(ts, op.node, name)
  let undecided = false
  for (const exitId of graph.exitIds) {
    const res = await queryFactDominates<boolean>({
      graph,
      sinkBlockId: exitId,
      initialFact: false,
      transferOp: async (fact, op) => fact || isUpdate(op),
      join: (a, b) => a && b,
      equals: (a, b) => a === b,
      factHolds: async (fact) => fact,
      isUnmodeledRelevant: (reason) => !/destructuring|spread|delete expression/.test(reason),
    })
    if (res.status === "refuted") return false
    if (res.status === "inconclusive") undecided = true
  }
  return undecided ? undefined : true
}

const declaresName = (ts: TsModule, n: TsNode, name: string): boolean =>
  (ts.isVariableDeclaration(n) || ts.isParameter(n) || ts.isFunctionDeclaration(n)) && n.name !== undefined && ts.isIdentifier(n.name) && n.name.text === name

/** Return the innermost enclosing function whose own scope (parameters or body, excluding nested functions) declares `name`. */
export const enclosingFunctionDeclaring = (ts: TsModule, node: TsNode, name: string): TsNode | undefined => {
  let cur: TsNode | undefined = node.parent
  while (cur !== undefined && !ts.isSourceFile(cur)) {
    if (isFunctionLike(ts, cur)) {
      const fn = cur
      let hit = false
      const walk = (n: TsNode): void => {
        if (hit) return
        if (n !== fn && isFunctionLike(ts, n)) {
          if (ts.isFunctionDeclaration(n) && declaresName(ts, n, name)) hit = true
          return
        }
        if (n !== fn && declaresName(ts, n, name)) {
          hit = true
          return
        }
        ts.forEachChild(n, walk)
      }
      fn.parameters.forEach(walk)
      if (fn.body !== undefined) walk(fn.body)
      if (hit) return fn
    }
    cur = cur.parent
  }
  return undefined
}

const isFreshInit = (ts: TsModule, init: tsModule.Expression | undefined): boolean =>
  init === undefined ||
  ts.isNewExpression(init) ||
  ts.isObjectLiteralExpression(init) ||
  ts.isArrayLiteralExpression(init) ||
  ts.isLiteralExpression(init) ||
  init.kind === ts.SyntaxKind.NullKeyword ||
  init.kind === ts.SyntaxKind.TrueKeyword ||
  init.kind === ts.SyntaxKind.FalseKeyword

/** True when every declaration of `name` in `fn` starts from a fresh allocation or literal (not an alias of outer state or a parameter). */
const holdsFreshValue = (ts: TsModule, fn: TsNode, name: string): boolean => {
  let fresh = true
  const walk = (n: TsNode): void => {
    if (!fresh) return
    if (ts.isParameter(n) && ts.isIdentifier(n.name) && n.name.text === name) fresh = false
    else if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name) && n.name.text === name && !isFreshInit(ts, n.initializer)) fresh = false
    else if (ts.isBinaryExpression(n) && n.operatorToken.kind === ts.SyntaxKind.EqualsToken && ts.isIdentifier(n.left) && n.left.text === name && !isFreshInit(ts, n.right))
      fresh = false
    ts.forEachChild(n, walk)
  }
  walk(fn)
  return fresh
}

const STORING_METHODS = new Set(["push", "unshift", "set", "add", "setItem", "put", "addEventListener", "postMessage", "register", "subscribe"])

const mentionsAny = (ts: TsModule, root: TsNode, names: ReadonlySet<string>, crossFunctions: boolean): boolean => {
  let hit = false
  if (!crossFunctions && isFunctionLike(ts, root)) return false
  const walk = (n: TsNode): void => {
    if (hit) return
    if (n !== root && !crossFunctions && isFunctionLike(ts, n)) return
    if (ts.isIdentifier(n) && names.has(n.text) && !(ts.isPropertyAccessExpression(n.parent) && n.parent.name === n)) {
      hit = true
      return
    }
    ts.forEachChild(n, walk)
  }
  walk(root)
  return hit
}

const collectLocalAliases = (ts: TsModule, fn: TsNode, name: string): ReadonlySet<string> => {
  const aliases = new Set<string>([name])
  let changed = true
  while (changed) {
    changed = false
    const walk = (n: TsNode): void => {
      if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name) && n.initializer !== undefined && !aliases.has(n.name.text) && mentionsAny(ts, n.initializer, aliases, false)) {
        aliases.add(n.name.text)
        changed = true
      }
      ts.forEachChild(n, walk)
    }
    walk(fn)
  }
  return aliases
}

const rootIdent = (ts: TsModule, e: tsModule.Expression): string | undefined => {
  let cur: tsModule.Expression = e
  while (ts.isPropertyAccessExpression(cur) || ts.isElementAccessExpression(cur) || ts.isParenthesizedExpression(cur) || ts.isNonNullExpression(cur)) cur = cur.expression
  return ts.isIdentifier(cur) ? cur.text : undefined
}

/**
 * True when `name` at `node` binds to a function-local declaration that never escapes its function: it is not
 * stored into a non-local binding or property, not passed directly as a call argument, and not captured by a
 * callback handed to a storing API. Returning a fresh local (a helper's `new Map()`) is a per-call value, not
 * shared cross-tenant state.
 */
export const isNonEscapingLocal = (ts: TsModule, node: TsNode, name: string, requireFreshValue = false): boolean => {
  const fn = enclosingFunctionDeclaring(ts, node, name)
  if (fn === undefined || (requireFreshValue && !holdsFreshValue(ts, fn, name))) return false
  const tracked = collectLocalAliases(ts, fn, name)
  let escapes = false
  const walk = (n: TsNode): void => {
    if (escapes) return
    if (ts.isBinaryExpression(n) && n.operatorToken.kind === ts.SyntaxKind.EqualsToken && mentionsAny(ts, n.right, tracked, true)) {
      const lhs = rootIdent(ts, n.left)
      if (lhs === undefined || !tracked.has(lhs)) escapes = true
    }
    if (ts.isCallExpression(n) || ts.isNewExpression(n)) {
      const method = ts.isPropertyAccessExpression(n.expression) ? n.expression.name.text : undefined
      const storing = method !== undefined && STORING_METHODS.has(method)
      const recv = ts.isPropertyAccessExpression(n.expression) ? rootIdent(ts, n.expression.expression) : undefined
      if ((n.arguments ?? []).some((a) => !(a.pos <= fn.pos && a.end >= fn.end) && mentionsAny(ts, a, tracked, storing)) && (recv === undefined || !tracked.has(recv)))
        escapes = true
    }
    if (ts.isShorthandPropertyAssignment(n) && tracked.has(n.name.text) && !ts.isReturnStatement(n.parent.parent)) escapes = true
    ts.forEachChild(n, walk)
  }
  walk(fn)
  return !escapes
}
