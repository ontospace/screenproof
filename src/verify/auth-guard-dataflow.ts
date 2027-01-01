// Auth-guard dominance over the shared ts-dataflow CFG: every write or exit sink must be dominated by an awaited auth guard on all paths.
import { reduceAsync, someAsync } from "../lang/ts/async"
import type * as tsModule from "../lang/ts"
import { unwrapExpr, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "./ast-utils"
import {
  buildCfg,
  createDataflowProgramCache,
  isAwaitedResultOf,
  isUnmutatedAlias,
  queryFactDominates,
  runDataflow,
  stateAtOp,
  type CfgEdge,
  type CfgGraph,
  type CfgOp,
  type DataflowProgram,
  type DataflowState,
} from "./ts-dataflow"
import {
  INITIAL_AUTH_FACT,
  authFactsEqual,
  catchEntryFact,
  condImplies,
  implOf,
  joinAuthFacts,
  noteThrowPoint,
  raiseAuth,
  type AuthCallInfo,
  type AuthFact,
  type AuthImpl,
  type CondEnv,
  type SymAuth,
} from "./auth-guard-conds"

export type { AuthCallInfo, AuthSourceKind } from "./auth-guard-conds"

export interface AuthDataflowSpec {
  readonly classifyCall: (call: tsModule.CallExpression) => Promise<AuthCallInfo>
  /** Synchronous auth values that are not calls to auth sources (for example an `authorization` header read). */
  readonly classifyValue?: (expr: TsExpression) => AuthCallInfo | undefined
  readonly isSink: (node: TsNode) => boolean
  /** Framework calls that never return normally (for example Next.js `redirect()`). `never`-typed calls are detected from the checker. */
  readonly isTerminatingCall?: (call: tsModule.CallExpression) => boolean
  /** Exit-mode returns that are explicit rejections rather than successful exits. */
  readonly isRejectReturn?: (expr: TsExpression | undefined) => boolean
  /** Calls known to execute synchronously when the checker type is unresolved (`any`/`unknown`). Never overrides `Promise<T>`. */
  readonly isSyncCall?: (call: tsModule.CallExpression) => boolean
}

export type AuthVerdictStatus = "proved" | "inconclusive" | "error"
export interface AuthSinkResult {
  readonly node: TsNode
  readonly status: AuthVerdictStatus
  readonly unknownSources: readonly string[]
  readonly reasons: readonly string[]
}
export interface AuthFnAnalysis {
  readonly status: AuthVerdictStatus
  readonly sinks: readonly AuthSinkResult[]
  readonly unknownSources: readonly string[]
  readonly reasons: readonly string[]
  /** Position keys of guard calls, and of branch conditions with the polarity that authenticates. */
  readonly guardCalls: ReadonlySet<string>
  readonly guardConds: ReadonlyMap<string, boolean>
}

/** Stable position key shared by every parse of identical source text. */
export const posKey = (n: TsNode): string => `${n.pos}:${n.end}:${n.kind}`

const programCache = createDataflowProgramCache(32)

/** Checker-backed program for one source file plus the node in it at the same position as `node`. */
export const dataflowNodeFor = async <T extends TsNode>(ts: TsModule, sf: TsSourceFile, node: T): Promise<{ readonly prog: DataflowProgram; readonly node: T | undefined }> => {
  const prog = await programCache.get(ts, [{ path: sf.fileName, code: sf.text }])
  const psf = prog.getSourceFile(sf.fileName)
  let hit: TsNode | undefined
  const visit = (n: TsNode): void => {
    if (hit !== undefined || n.pos > node.pos || n.end < node.end) return
    if (n.pos === node.pos && n.end === node.end && n.kind === node.kind) hit = n
    else ts.forEachChild(n, visit)
  }
  if (psf !== undefined) visit(psf)
  return { prog, node: hit as T | undefined }
}

interface SinkLoc {
  readonly blockId: number
  readonly opIndex: number
  readonly prefix: readonly CfgOp[]
  readonly node: TsNode
}

const isAwaitedNode = (ts: TsModule, node: TsNode): boolean => {
  let p = node.parent
  while (p !== undefined && (ts.isParenthesizedExpression(p) || ts.isAsExpression(p) || ts.isNonNullExpression(p) || ts.isSatisfiesExpression(p))) p = p.parent
  return p !== undefined && ts.isAwaitExpression(p)
}

const combinatorOf = (ts: TsModule, node: TsNode): string | undefined =>
  ts.isCallExpression(node) && ts.isPropertyAccessExpression(node.expression) ? node.expression.name.text : undefined

const isInsideFinally = (ts: TsModule, node: TsNode, fn: TsNode): boolean => {
  for (let cur: TsNode = node; cur.parent !== undefined && cur !== fn; cur = cur.parent) {
    if (ts.isTryStatement(cur.parent) && cur.parent.finallyBlock === cur) return true
  }
  return false
}

const isInPrunedBranch = async (prog: DataflowProgram, node: TsNode, fn: TsNode): Promise<boolean> => {
  const { ts } = prog
  for (let cur: TsNode = node; cur.parent !== undefined && cur !== fn; cur = cur.parent) {
    const p = cur.parent
    if (ts.isIfStatement(p)) {
      const c = await prog.isKnownConstantBool(p.expression)
      if ((c === false && p.thenStatement === cur) || (c === true && p.elseStatement === cur)) return true
    } else if (ts.isConditionalExpression(p)) {
      const c = await prog.isKnownConstantBool(p.condition)
      if ((c === false && p.whenTrue === cur) || (c === true && p.whenFalse === cur)) return true
    }
  }
  return false
}

const collectSinks = (ts: TsModule, graph: CfgGraph, spec: AuthDataflowSpec, mode: "ops" | "exits"): SinkLoc[] => {
  const out: SinkLoc[] = []
  if (mode === "exits") {
    for (const exitId of graph.exitIds) {
      for (const p of graph.blocks[exitId]?.preds ?? []) {
        const ops = graph.blocks[p]?.ops ?? []
        const last = ops[ops.length - 1]
        if (last?.kind === "return") {
          if (spec.isRejectReturn?.(last.expr) !== true) out.push({ blockId: p, opIndex: ops.length - 1, prefix: [], node: last.node })
        } else out.push({ blockId: p, opIndex: ops.length, prefix: [], node: graph.fnNode })
      }
    }
    return out
  }
  for (const b of graph.blocks) {
    b.ops.forEach((op, i) => {
      if (op.kind === "call" && spec.isSink(op.node)) out.push({ blockId: b.id, opIndex: i, prefix: [], node: op.node })
      if (op.kind !== "concurrent") return
      for (const branch of op.branches) {
        branch.forEach((bop, j) => {
          if (bop.kind === "call" && spec.isSink(bop.node)) out.push({ blockId: b.id, opIndex: i, prefix: branch.slice(0, j), node: bop.node })
        })
      }
    })
  }
  void ts
  return out
}

const worst = (a: AuthVerdictStatus, b: AuthVerdictStatus): AuthVerdictStatus =>
  a === "error" || b === "error" ? "error" : a === "inconclusive" || b === "inconclusive" ? "inconclusive" : "proved"

/** Analyze `fn` (a node of `prog`) and decide, per sink, whether a known auth guard dominates it on every path. */
export const analyzeAuthFn = async (
  prog: DataflowProgram,
  fn: tsModule.FunctionLikeDeclaration,
  spec: AuthDataflowSpec,
  mode: "ops" | "exits",
  expectedSinks: readonly TsNode[] = []
): Promise<AuthFnAnalysis> => {
  const { ts } = prog
  const graph = await buildCfg(prog, fn)
  const df = await runDataflow(prog, graph)
  const guardCalls = new Set<string>()
  const guardConds = new Map<string, boolean>()
  const abruptEdges = new Set<CfgEdge>()
  const edgeSource = new Map<CfgEdge, number>()
  for (const b of graph.blocks) {
    const last = b.ops[b.ops.length - 1]
    const hasNonFinallySucc = b.succs.some((s) => s.kind !== "finally")
    for (const e of b.succs) {
      edgeSource.set(e, b.id)
      if (e.kind === "finally" && (last?.kind === "return" || last?.kind === "throw" || hasNonFinallySucc)) abruptEdges.add(e)
    }
  }

  const resultStatus = async (call: tsModule.CallExpression): Promise<"promise" | "sync" | "unresolved"> => {
    const t = await prog.checker.getTypeAtLocation(call)
    if ((t.flags & (ts.TypeFlags.Any | ts.TypeFlags.Unknown)) !== 0) return spec.isSyncCall?.(call) === true ? "sync" : "unresolved"
    return (await prog.isPromiseType(t)) ? "promise" : "sync"
  }
  const unawaitedImpl = async (call: tsModule.CallExpression, imp: AuthImpl): Promise<AuthImpl | undefined> => {
    const st = await resultStatus(call)
    if (st === "promise") return undefined
    if (st === "sync" || imp.level === 0) return imp
    return { level: 1, labels: [`${call.expression.getText().replace(/\s+/g, "")} (result not awaited and its type is unresolved)`] }
  }
  const valueAuth = async (raw: TsExpression, fact: AuthFact, awaitedIn = false): Promise<AuthImpl | undefined> => {
    let e = unwrapExpr(ts, raw)
    let awaited = awaitedIn
    while (ts.isAwaitExpression(e)) {
      awaited = true
      e = unwrapExpr(ts, e.expression)
    }
    const v = spec.classifyValue?.(e)
    if (v !== undefined && v.kind !== "non-auth") return implOf(v)
    if (!ts.isCallExpression(e)) return undefined
    const info = await spec.classifyCall(e)
    if (info.kind === "non-auth") return undefined
    void fact
    return awaited ? implOf(info) : await unawaitedImpl(e, implOf(info))
  }
  const isAuthDefExpr = async (expr: TsExpression | undefined, awaited: boolean): Promise<boolean> => {
    if (expr === undefined) return false
    const e = unwrapExpr(ts, expr)
    if (spec.classifyValue?.(e)?.kind === "known") return true
    const inner = ts.isAwaitExpression(e) ? unwrapExpr(ts, e.expression) : e
    if (spec.classifyValue?.(inner)?.kind === "known") return true
    if (!ts.isCallExpression(inner)) return false
    const info = await spec.classifyCall(inner)
    if (info.kind === "non-auth") return false
    return awaited || (await resultStatus(inner)) === "sync"
  }
  const hasNonReassignKill = (dfState: DataflowState, symId: string): boolean => {
    const kills = dfState.killed.get(symId)
    return kills !== undefined && kills.some((k) => !k.reason.startsWith("reassignment of "))
  }
  let curDfState: DataflowState | undefined
  const symAuth = async (node: TsNode, fact: AuthFact): Promise<SymAuth | undefined> => {
    const id = await prog.symbolId(node)
    if (id === undefined) return undefined
    const hit = fact.syms.get(id)
    if (hit === undefined || curDfState === undefined) return hit
    // Reject bindings mutated through any alias (property write, mutating method, or unknown callee).
    if (!isUnmutatedAlias(curDfState, id) && hasNonReassignKill(curDfState, id)) return undefined
    // Enforce via shared data-flow that reaching call defs are awaited (or confirmed sync) auth sources.
    const defs = curDfState.defs.get(id)
    if (defs !== undefined && defs.length > 0 && (await someAsync(defs, async (d) => d.fromCall && (d.expr === undefined || !(await isAuthDefExpr(d.expr, d.awaited)))))) {
      if (!(await isAwaitedResultOf(curDfState, id, async (d) => await isAuthDefExpr(d.expr, true)))) return undefined
    }
    return hit
  }
  const aliasAuth = async (raw: TsExpression, fact: AuthFact): Promise<SymAuth | undefined> => {
    let cur = unwrapExpr(ts, raw)
    while (ts.isPropertyAccessExpression(cur) || ts.isElementAccessExpression(cur)) cur = unwrapExpr(ts, cur.expression)
    return ts.isIdentifier(cur) ? await symAuth(cur, fact) : undefined
  }
  const env: CondEnv = { prog, valueAuth: async (e, f) => await valueAuth(e, f), symAuth }

  const killOrigins = (fact: AuthFact, symbolId: string): AuthFact => {
    const hit = fact.syms.get(symbolId)
    const origins = new Set(hit?.origins ?? [])
    const syms = new Map([...fact.syms].filter(([k, v]) => k !== symbolId && !v.origins.some((o) => origins.has(o))))
    return { ...fact, syms }
  }
  const callTransfer = async (fact: AuthFact, node: TsNode, awaited: boolean): Promise<AuthFact> => {
    if (!ts.isCallExpression(node)) return fact
    const never = ((await prog.checker.getTypeAtLocation(node)).flags & ts.TypeFlags.Never) !== 0
    if (never || spec.isTerminatingCall?.(node) === true) return { ...fact, dead: true }
    const info = await spec.classifyCall(node)
    if (!info.throwing || info.kind === "non-auth") return fact
    const imp = awaited ? implOf(info) : await unawaitedImpl(node, implOf(info))
    if (imp === undefined || imp.level === 0) return fact
    if (imp.level === 2) guardCalls.add(posKey(node))
    return raiseAuth(fact, imp)
  }
  const opTransfer = async (fact: AuthFact, op: CfgOp, forceAwaited: boolean): Promise<AuthFact> => {
    if (fact.dead) return fact
    switch (op.kind) {
      case "def":
      case "assign": {
        if (op.kind === "assign" && op.propPath !== undefined) return killOrigins(fact, op.symbolId)
        const compound = op.kind === "assign" && op.isCompound === true
        const direct = op.expr !== undefined && !compound ? await valueAuth(op.expr, fact, op.awaited) : undefined
        const alias = direct === undefined && op.expr !== undefined && !compound && !op.awaited ? await aliasAuth(op.expr, fact) : undefined
        const syms = new Map(fact.syms)
        if (direct !== undefined && direct.level > 0) syms.set(op.symbolId, { ...direct, origins: [posKey(op.node)] })
        else if (alias !== undefined) syms.set(op.symbolId, alias)
        else syms.delete(op.symbolId)
        return { ...fact, syms }
      }
      case "call":
        return await callTransfer(fact, op.node, op.awaited || forceAwaited)
      case "concurrent": {
        const awaitedAll = combinatorOf(ts, op.node) === "all" && isAwaitedNode(ts, op.node)
        let cur = fact
        for (const branch of op.branches) for (const bop of branch) cur = await opTransfer(cur, bop, awaitedAll)
        if (awaitedAll) return cur
        return { ...fact, syms: new Map([...fact.syms].filter(([k, v]) => cur.syms.get(k) === v)) }
      }
      default:
        return fact
    }
  }
  const transferOp = async (fact: AuthFact, op: CfgOp, blockId: number, opIndex: number): Promise<AuthFact> => {
    curDfState = await stateAtOp(prog, df, graph, blockId, opIndex)
    return await opTransfer(noteThrowPoint(fact, graph.blocks[blockId]?.inTry === true), op, false)
  }
  const transferEdge = async (fact: AuthFact, edge: CfgEdge): Promise<AuthFact> => {
    let f = edge.kind === "catch" ? catchEntryFact(fact) : fact
    if (abruptEdges.has(edge)) return { ...f, dead: true }
    if (f.dead || edge.assume === undefined) return f
    const fromId = edgeSource.get(edge)
    curDfState = fromId !== undefined ? df.outStates.get(fromId) : undefined
    const imp = await condImplies(env, edge.assume.condExpr, !edge.assume.negated, f)
    if (imp.level === 2 && (await prog.isKnownConstantBool(edge.assume.condExpr)) === undefined) guardConds.set(posKey(edge.assume.condExpr), !edge.assume.negated)
    f = raiseAuth(f, imp)
    return f
  }

  const sinks = collectSinks(ts, graph, spec, mode)
  const results: AuthSinkResult[] = []
  for (const s of sinks) {
    const preSinkState = await stateAtOp(prog, df, graph, s.blockId, s.opIndex)
    const applyPrefix = async (f: AuthFact): Promise<AuthFact> => {
      curDfState = preSinkState
      return await reduceAsync(s.prefix, async (acc, op) => await opTransfer(acc, op, false), f)
    }
    let sinkFact: AuthFact | undefined
    const r = await queryFactDominates<AuthFact>({
      graph,
      sinkBlockId: s.blockId,
      sinkOpIndex: s.opIndex,
      initialFact: INITIAL_AUTH_FACT,
      transferOp,
      transferEdge,
      join: joinAuthFacts,
      equals: authFactsEqual,
      factHolds: async (f) => {
        const g = await applyPrefix(f)
        return g.dead || g.level === 2
      },
      killedBy: async (f) => {
        sinkFact = await applyPrefix(f)
        return sinkFact.level === 1 ? "unrecognized auth source" : "no auth guard"
      },
    })
    const unknownSources = sinkFact?.level === 1 ? sinkFact.labels : []
    const finallyReason = isInsideFinally(ts, s.node, fn) ? ["write inside a finally block also runs on abrupt exits"] : []
    const status: AuthVerdictStatus =
      r.status === "proved" && finallyReason.length === 0
        ? "proved"
        : r.status === "refuted" && sinkFact?.level !== 1
          ? "error"
          : r.status === "proved"
            ? "inconclusive"
            : "inconclusive"
    results.push({ node: s.node, status, unknownSources, reasons: [...r.unmodeledReasons, ...finallyReason] })
  }
  const found = new Set(sinks.map((s) => posKey(s.node)))
  for (const n of expectedSinks) {
    if (!found.has(posKey(n)) && !(await isInPrunedBranch(prog, n, fn))) {
      results.push({ node: n, status: "inconclusive", unknownSources: [], reasons: ["write is not modelled in the control-flow graph"] })
    }
  }
  const status = results.reduce<AuthVerdictStatus>((acc, r) => worst(acc, r.status), "proved")
  return {
    status,
    sinks: results,
    unknownSources: [...new Set(results.flatMap((r) => r.unknownSources))].sort(),
    reasons: [...new Set(results.flatMap((r) => r.reasons))],
    guardCalls,
    guardConds,
  }
}
