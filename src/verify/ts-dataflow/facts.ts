// Forward fixed-point reaching definitions, may-aliases, mutation kills, and fail-closed dominance queries.
import { everyAsync } from "../../lang/ts/async"
import { unwrapExpr, type TsExpression, type TsNode } from "../ast-utils"
import type { CfgEdge, CfgGraph, CfgOp } from "./cfg"
import type { DataflowProgram } from "./program"

export interface DefSite {
  readonly blockId: number
  readonly opIndex: number
  readonly symbolId: string
  readonly name: string
  readonly node: TsNode
  readonly expr: TsExpression | undefined
  readonly awaited: boolean
  readonly fromCall: boolean
  readonly literalBool?: boolean
  readonly literalNum?: number
  readonly literalStr?: string
  readonly isAssign: boolean
}

export interface AliasState {
  readonly pairs: ReadonlyMap<string, ReadonlySet<string>>
}

export interface MutationKill {
  readonly blockId: number
  readonly opIndex: number
  readonly symbolId: string
  readonly reason: string
  readonly node: TsNode
}

export interface DataflowState {
  readonly defs: ReadonlyMap<string, readonly DefSite[]>
  readonly aliases: AliasState
  readonly killed: ReadonlyMap<string, readonly MutationKill[]>
  readonly unmodeled: readonly string[]
}

export interface DataflowResult {
  readonly inStates: ReadonlyMap<number, DataflowState>
  readonly outStates: ReadonlyMap<number, DataflowState>
  readonly reachable: ReadonlySet<number>
}

export interface DominanceQuery<F> {
  readonly graph: CfgGraph
  readonly sinkBlockId: number
  readonly sinkOpIndex?: number
  readonly initialFact: F
  readonly transferOp: (fact: F, op: CfgOp, blockId: number, opIndex: number) => Promise<F>
  readonly transferEdge?: (fact: F, edge: CfgEdge) => Promise<F>
  readonly join: (a: F, b: F) => F
  readonly equals: (a: F, b: F) => boolean
  readonly factHolds: (fact: F) => Promise<boolean>
  readonly isUnmodeledRelevant?: (reason: string) => boolean
  readonly killedBy?: (fact: F) => Promise<string | undefined>
}

export interface DominanceResult {
  readonly status: "proved" | "refuted" | "inconclusive"
  readonly unmodeledReasons: readonly string[]
  readonly witnessBlockId?: number
  readonly killedBy?: string
}

const MUTATING_METHODS = new Set("add delete clear set push pop shift unshift splice sort reverse assign".split(" "))
const SAFE_READ_METHODS = new Set("has get includes indexOf slice map filter reduce forEach find some every join keys values entries toString valueOf at concat".split(" "))

export const emptyDataflowState = (): DataflowState => ({
  defs: new Map(),
  aliases: { pairs: new Map() },
  killed: new Map(),
  unmodeled: [],
})

/** Compute the transitive may-alias closure containing `symbolId`. */
export const mayAliases = (state: DataflowState, symbolId: string): ReadonlySet<string> => {
  const seen = new Set<string>([symbolId])
  const queue = [symbolId]
  while (queue.length > 0) {
    const cur = queue.shift()!
    for (const next of state.aliases.pairs.get(cur) ?? []) {
      if (!seen.has(next)) {
        seen.add(next)
        queue.push(next)
      }
    }
  }
  return seen
}

const addAliasLink = (aliases: AliasState, a: string, b: string): AliasState => {
  if (a === b) return aliases
  const pairs = new Map<string, Set<string>>()
  for (const [k, v] of aliases.pairs) pairs.set(k, new Set(v))
  const sa = pairs.get(a) ?? new Set<string>()
  sa.add(b)
  pairs.set(a, sa)
  const sb = pairs.get(b) ?? new Set<string>()
  sb.add(a)
  pairs.set(b, sb)
  return { pairs }
}

const recordKill = (state: DataflowState, symbolId: string, blockId: number, opIndex: number, reason: string, node: TsNode): DataflowState => {
  const targets = mayAliases(state, symbolId)
  const killed = new Map<string, MutationKill[]>()
  for (const [k, v] of state.killed) killed.set(k, [...v])
  for (const sym of targets) {
    const existing = killed.get(sym) ?? []
    const already = existing.some((m) => m.blockId === blockId && m.opIndex === opIndex && m.symbolId === sym && m.reason === reason)
    if (!already) existing.push({ blockId, opIndex, symbolId: sym, reason, node })
    killed.set(sym, existing)
  }
  return { ...state, killed }
}

const removeAliasLinks = (aliases: AliasState, sym: string): AliasState => {
  if (!aliases.pairs.has(sym)) return aliases
  const pairs = new Map<string, Set<string>>()
  for (const [k, v] of aliases.pairs) {
    if (k === sym) continue
    const next = new Set(v)
    next.delete(sym)
    if (next.size > 0) pairs.set(k, next)
  }
  return { pairs }
}

const killKey = (k: MutationKill): string => `${k.blockId}:${k.opIndex}:${k.symbolId}:${k.reason}`
const defKey = (d: DefSite): string => `${d.blockId}:${d.opIndex}:${d.symbolId}`

const mergeList = <T>(a: ReadonlyMap<string, readonly T[]>, b: ReadonlyMap<string, readonly T[]>, keyFn: (x: T) => string): Map<string, T[]> => {
  const out = new Map<string, T[]>()
  for (const [sym, list] of a) out.set(sym, [...list])
  for (const [sym, list] of b) {
    const cur = out.get(sym) ?? []
    const seen = new Set(cur.map(keyFn))
    for (const item of list) {
      const k = keyFn(item)
      if (!seen.has(k)) {
        cur.push(item)
        seen.add(k)
      }
    }
    out.set(sym, cur)
  }
  return out
}

const listMapEq = <T>(a: ReadonlyMap<string, readonly T[]>, b: ReadonlyMap<string, readonly T[]>, keyFn: (x: T) => string): boolean => {
  if (a.size !== b.size) return false
  for (const [sym, list] of a) {
    const bl = b.get(sym)
    if (!bl || bl.length !== list.length) return false
    const sk = new Set(bl.map(keyFn))
    for (const item of list) if (!sk.has(keyFn(item))) return false
  }
  return true
}

const joinStates = (a: DataflowState, b: DataflowState): DataflowState => {
  const pairs = new Map<string, Set<string>>()
  for (const [k, v] of a.aliases.pairs) pairs.set(k, new Set(v))
  for (const [k, v] of b.aliases.pairs) {
    const cur = pairs.get(k) ?? new Set<string>()
    for (const x of v) cur.add(x)
    pairs.set(k, cur)
  }
  return {
    defs: mergeList(a.defs, b.defs, defKey),
    aliases: { pairs },
    killed: mergeList(a.killed, b.killed, killKey),
    unmodeled: [...new Set<string>([...a.unmodeled, ...b.unmodeled])],
  }
}

const statesEqual = (a: DataflowState, b: DataflowState): boolean => {
  if (a.unmodeled.length !== b.unmodeled.length || a.aliases.pairs.size !== b.aliases.pairs.size) return false
  const au = new Set(a.unmodeled)
  for (const r of b.unmodeled) if (!au.has(r)) return false
  for (const [sym, set] of a.aliases.pairs) {
    const bs = b.aliases.pairs.get(sym)
    if (!bs || bs.size !== set.size) return false
    for (const x of set) if (!bs.has(x)) return false
  }
  return listMapEq(a.defs, b.defs, defKey) && listMapEq(a.killed, b.killed, killKey)
}

const transferDataflowOp = async (prog: DataflowProgram, state: DataflowState, op: CfgOp, blockId: number, opIndex: number): Promise<DataflowState> => {
  const { ts } = prog
  switch (op.kind) {
    case "def": {
      const site: DefSite = {
        blockId,
        opIndex,
        symbolId: op.symbolId,
        name: op.name,
        node: op.node,
        expr: op.expr,
        awaited: op.awaited,
        fromCall: op.fromCall ?? false,
        literalBool: op.literalBool,
        literalNum: op.literalNum,
        literalStr: op.literalStr,
        isAssign: false,
      }
      const defs = new Map(state.defs)
      defs.set(op.symbolId, [site])
      let aliases = state.aliases
      if (op.expr && !op.awaited && !op.fromCall) {
        const rhs = unwrapExpr(ts, op.expr)
        const targetSym = ts.isIdentifier(rhs) ? await prog.symbolId(rhs) : undefined
        if (targetSym) aliases = addAliasLink(aliases, op.symbolId, targetSym)
      }
      return { ...state, defs, aliases }
    }
    case "assign": {
      if (op.propPath !== undefined) {
        const reason = op.propPath.length > 0 ? `property write .${op.propPath.join(".")}` : "element write"
        return recordKill(state, op.symbolId, blockId, opIndex, reason, op.node)
      }
      let next = recordKill(state, op.symbolId, blockId, opIndex, `reassignment of ${op.name}`, op.node)
      const site: DefSite = {
        blockId,
        opIndex,
        symbolId: op.symbolId,
        name: op.name,
        node: op.node,
        expr: op.expr,
        awaited: op.awaited,
        fromCall: op.fromCall ?? false,
        isAssign: true,
      }
      const defs = new Map(next.defs)
      defs.set(op.symbolId, [site])
      let aliases = op.isCompound ? next.aliases : removeAliasLinks(next.aliases, op.symbolId)
      if (!op.isCompound && !op.awaited && !op.fromCall) {
        const rhs = unwrapExpr(ts, op.expr)
        const targetSym = ts.isIdentifier(rhs) ? await prog.symbolId(rhs) : undefined
        if (targetSym) aliases = addAliasLink(aliases, op.symbolId, targetSym)
      }
      return { ...next, defs, aliases }
    }
    case "call": {
      let next = state
      const callee = unwrapExpr(ts, op.calleeExpr)
      if (ts.isPropertyAccessExpression(callee)) {
        const method = callee.name.text
        if (op.targetSymbolId && MUTATING_METHODS.has(method)) {
          next = recordKill(next, op.targetSymbolId, blockId, opIndex, `mutating method .${method}()`, op.node)
        }
        if (SAFE_READ_METHODS.has(method) && op.targetSymbolId) {
          return next
        }
      }
      if (ts.isCallExpression(op.node)) {
        const calleeDecl = await prog.resolveCalleeDecl(op.node)
        if (!calleeDecl || !calleeDecl.body) {
          for (const arg of op.args) {
            const argU = unwrapExpr(ts, ts.isSpreadElement(arg) ? arg.expression : arg)
            const argSym = await prog.symbolId(argU)
            if (argSym && (await prog.isMutableCollection(argU))) {
              next = recordKill(next, argSym, blockId, opIndex, "passed mutable collection to unknown function", op.node)
            }
          }
        }
      }
      return next
    }
    case "concurrent": {
      let merged: DataflowState | undefined
      for (const branch of op.branches) {
        let bs = state
        for (let i = 0; i < branch.length; i++) {
          bs = await transferDataflowOp(prog, bs, branch[i]!, blockId, opIndex)
        }
        merged = merged ? joinStates(merged, bs) : bs
      }
      return merged ?? state
    }
    case "unmodeled": {
      if (state.unmodeled.includes(op.reason)) return state
      return { ...state, unmodeled: [...state.unmodeled, op.reason] }
    }
    case "assume":
    case "return":
    case "throw":
      return state
  }
}

/** Run forward fixed-point reaching-def, alias, mutation-kill, and unmodeled analysis over a CFG. */
export const runDataflow = async (prog: DataflowProgram, graph: CfgGraph): Promise<DataflowResult> => {
  const inStates = new Map<number, DataflowState>()
  const outStates = new Map<number, DataflowState>()
  const reachable = new Set<number>()
  const worklist: number[] = [graph.entryId]
  const inQueue = new Set<number>([graph.entryId])
  inStates.set(graph.entryId, emptyDataflowState())

  const maxSteps = Math.max(64, graph.blocks.length * 32)
  let steps = 0
  while (worklist.length > 0 && steps < maxSteps) {
    steps++
    const bid = worklist.shift()!
    inQueue.delete(bid)
    const block = graph.blocks[bid]
    if (!block) continue
    reachable.add(bid)
    const inS = inStates.get(bid) ?? emptyDataflowState()
    let cur = inS
    for (let i = 0; i < block.ops.length; i++) {
      cur = await transferDataflowOp(prog, cur, block.ops[i]!, bid, i)
    }
    const prevOut = outStates.get(bid)
    if (!prevOut || !statesEqual(prevOut, cur)) {
      outStates.set(bid, cur)
      for (const e of block.succs) {
        const prevSuccIn = inStates.get(e.to)
        const nextSuccIn = prevSuccIn ? joinStates(prevSuccIn, cur) : cur
        if (!prevSuccIn || !statesEqual(prevSuccIn, nextSuccIn)) {
          inStates.set(e.to, nextSuccIn)
          if (!inQueue.has(e.to)) {
            worklist.push(e.to)
            inQueue.add(e.to)
          }
        }
      }
    }
  }
  return { inStates, outStates, reachable }
}

/** Compute the data-flow state immediately BEFORE `opIndex` within `blockId`. */
export const stateAtOp = async (prog: DataflowProgram, df: DataflowResult, graph: CfgGraph, blockId: number, opIndex: number): Promise<DataflowState> => {
  const block = graph.blocks[blockId]
  let cur = df.inStates.get(blockId) ?? emptyDataflowState()
  if (!block) return cur
  const limit = Math.min(opIndex, block.ops.length)
  for (let i = 0; i < limit; i++) {
    cur = await transferDataflowOp(prog, cur, block.ops[i]!, blockId, i)
  }
  return cur
}

/** Check whether ALL reaching definitions of `symbolId` are awaited and satisfy `pred`. */
export const isAwaitedResultOf = async (state: DataflowState, symbolId: string, pred: (def: DefSite) => boolean | Promise<boolean>): Promise<boolean> => {
  const defs = state.defs.get(symbolId)
  if (!defs || defs.length === 0) return false
  return await everyAsync(defs, async (d) => d.awaited && (await pred(d)))
}

/** Check whether neither `symbolId` nor any symbol in `mayAliases(state, symbolId)` has been mutated. */
export const isUnmutatedAlias = (state: DataflowState, symbolId: string): boolean => {
  for (const sym of mayAliases(state, symbolId)) {
    const kills = state.killed.get(sym)
    if (kills && kills.length > 0) return false
  }
  return true
}

const collectUnmodeledFromOp = (op: CfgOp, isRelevant: (r: string) => boolean, out: Set<string>): void => {
  if (op.kind === "unmodeled") {
    if (isRelevant(op.reason)) out.add(op.reason)
  } else if (op.kind === "concurrent") {
    for (const branch of op.branches) {
      for (const bOp of branch) collectUnmodeledFromOp(bOp, isRelevant, out)
    }
  }
}

/** Fail-closed forward fixed-point dominance query across all reachable paths from entry to `sinkBlockId`. */
export const queryFactDominates = async <F>(query: DominanceQuery<F>): Promise<DominanceResult> => {
  const { graph, sinkBlockId, sinkOpIndex, initialFact, transferOp, transferEdge, join, equals, factHolds, killedBy } = query
  const isRelevant = query.isUnmodeledRelevant ?? (() => true)
  const inFacts = new Map<number, { value: F }>()
  const outFacts = new Map<number, { value: F }>()
  const inUnmod = new Map<number, Set<string>>()
  const outUnmod = new Map<number, Set<string>>()
  const reachable = new Set<number>()
  const worklist: number[] = [graph.entryId]
  const inQueue = new Set<number>([graph.entryId])
  inFacts.set(graph.entryId, { value: initialFact })
  inUnmod.set(graph.entryId, new Set())

  const maxSteps = Math.max(64, graph.blocks.length * 32)
  let steps = 0
  while (worklist.length > 0 && steps < maxSteps) {
    steps++
    const bid = worklist.shift()!
    inQueue.delete(bid)
    const block = graph.blocks[bid]
    const inBox = inFacts.get(bid)
    if (!block || !inBox) continue
    reachable.add(bid)
    let curFact = inBox.value
    const curUnmod = new Set<string>(inUnmod.get(bid) ?? [])
    for (let i = 0; i < block.ops.length; i++) {
      const op = block.ops[i]!
      curFact = await transferOp(curFact, op, bid, i)
      collectUnmodeledFromOp(op, isRelevant, curUnmod)
    }
    const prevOut = outFacts.get(bid)
    const prevU = outUnmod.get(bid)
    const uChanged = !prevU || prevU.size !== curUnmod.size || [...curUnmod].some((r) => !prevU.has(r))
    if (!prevOut || !equals(prevOut.value, curFact) || uChanged) {
      outFacts.set(bid, { value: curFact })
      outUnmod.set(bid, curUnmod)
      for (const e of block.succs) {
        const edgeFact = transferEdge ? await transferEdge(curFact, e) : curFact
        const prevSuccF = inFacts.get(e.to)
        const nextSuccF = !prevSuccF ? edgeFact : join(prevSuccF.value, edgeFact)
        const succU = inUnmod.get(e.to) ?? new Set<string>()
        const beforeSize = succU.size
        for (const r of curUnmod) succU.add(r)
        inUnmod.set(e.to, succU)
        if (!prevSuccF || !equals(prevSuccF.value, nextSuccF) || succU.size !== beforeSize) {
          inFacts.set(e.to, { value: nextSuccF })
          if (!inQueue.has(e.to)) {
            worklist.push(e.to)
            inQueue.add(e.to)
          }
        }
      }
    }
  }

  if (!reachable.has(sinkBlockId)) {
    return { status: "proved", unmodeledReasons: [] }
  }
  const sinkBlock = graph.blocks[sinkBlockId]!
  let factAtSink = inFacts.get(sinkBlockId)!.value
  const unmodAtSink = new Set<string>(inUnmod.get(sinkBlockId) ?? [])
  const limit = sinkOpIndex !== undefined ? Math.min(sinkOpIndex, sinkBlock.ops.length) : 0
  for (let i = 0; i < limit; i++) {
    const op = sinkBlock.ops[i]!
    factAtSink = await transferOp(factAtSink, op, sinkBlockId, i)
    collectUnmodeledFromOp(op, isRelevant, unmodAtSink)
  }
  const unmodeledReasons = [...unmodAtSink]
  const holds = await factHolds(factAtSink)
  if (unmodeledReasons.length > 0) {
    const kb = !holds && killedBy ? await killedBy(factAtSink) : undefined
    return { status: "inconclusive", unmodeledReasons, witnessBlockId: holds ? undefined : sinkBlockId, killedBy: kb }
  }
  if (!holds) {
    let witnessBlockId = sinkBlockId
    for (const p of sinkBlock.preds) {
      if (!reachable.has(p)) continue
      const pf = outFacts.get(p)
      if (pf && !(await factHolds(pf.value))) {
        witnessBlockId = p
        break
      }
    }
    return { status: "refuted", unmodeledReasons: [], witnessBlockId, killedBy: await killedBy?.(factAtSink) }
  }
  return { status: "proved", unmodeledReasons: [] }
}
