// CFG-backed DB TOCTOU extraction: read -> must-hold check -> write triples lowered from ts-dataflow symbols, callee summaries, and SQL.
import { flatMapAsync, forEachAsync, someAsync } from "../../lang/ts/async"
import { unwrapExpr, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "../../verify/ast-utils"
import { buildCfg, createDataflowProgram, queryFactDominates, type CfgGraph, type DataflowProgram } from "../../verify/ts-dataflow"
import {
  createToctouAnalysis,
  flipOp,
  type Atom,
  type CallNode,
  type FnDecl,
  type ReadVar,
  type Term,
  type ToctouAnalysis,
  type ToctouCmpOp,
  type WriteHit,
} from "./toctou-classify"
import type { SqlComparison } from "./sql-ir"
import { isPooledReceiver, nodeKey, stableAccess } from "./source-identity"
import { compare, identityOfReceiver, lowerReadWhere, lowerRowUpdate, rowTerm, UnmodeledRow, type RelationalSpend, type RowPredicate } from "./toctou-relational"
import { dialectOf, rowLockConflict } from "./sql-dialect"
import { isSerializableOptsExpr, sqlOperationsOf } from "./toctou-sql"
import { extractWhereGuard, extractWrite, hasOptimisticCas, type ToctouOperand, type ToctouWhereGuard, type ToctouWriteOp, type WriteFactCtx } from "./toctou-write"
import { calleeName } from "./webhook-cfg"
import { comparisonCandidates, lowerRouteGuard, routesToWrite } from "./toctou-paths"

export { isSerializableOptsExpr, type ToctouCmpOp, type ToctouOperand, type ToctouWhereGuard }

export type DbGuardMode = "Unguarded" | "AtomicConditional" | "RowLockForUpdate" | "OptimisticVersion" | "SerializableTx"
export interface ToctouFacts {
  readonly readField: string
  readonly checkOp?: ToctouCmpOp
  readonly checkRhs?: ToctouOperand
  readonly checkNegated?: boolean
  readonly writeOp?: ToctouWriteOp
  readonly writeOperand?: ToctouOperand
  readonly whereGuard?: ToctouWhereGuard
  readonly hasRowLockSqlLiteral: boolean
  readonly hasSerializableTx: boolean
  readonly hasOptimisticVersionWhere: boolean
  readonly relation?: RelationalSpend
}
export interface ToctouMatch {
  readonly field: string
  readonly guardMode: DbGuardMode
  readonly writeNode: TsNode
  readonly facts: ToctouFacts
  /** Unmodeled CFG constructs on the read -> check -> write path; non-empty means the verdict must be inconclusive. */
  readonly unmodeled: readonly string[]
}
/** `conflict` names a transaction command whose meaning depends on an unconfirmed dialect. */
type TxState = { readonly epoch?: number; readonly ser: boolean; readonly conflict?: string }

const TX_WRAP_NAMES = new Set(["transaction", "$transaction"])
const TX_START_NAMES = new Set(["startTransaction", "beginTransaction"])
const TX_END_NAMES = new Set(["commit", "rollback", "commitTransaction", "abortTransaction"])

const sameNode = <T extends TsNode>(ts: TsModule, root: TsNode | undefined, target: T): T | undefined => {
  let hit: T | undefined
  const visit = (n: TsNode): void => {
    if (hit !== undefined) return
    if (n.kind === target.kind && n.pos === target.pos && n.end === target.end) hit = n as T
    else if (n.pos <= target.pos && n.end >= target.end) ts.forEachChild(n, visit)
  }
  if (root !== undefined) visit(root)
  return hit
}

const txWrap = async (an: ToctouAnalysis, fn: FnDecl, receiver: string | undefined): Promise<TxState> => {
  const { ts } = an.prog
  let p: TsNode | undefined = fn.parent
  while (p !== undefined && ts.isParenthesizedExpression(p)) p = p.parent
  const firstParam = fn.parameters[0]?.name
  if (
    p === undefined ||
    !ts.isCallExpression(p) ||
    !TX_WRAP_NAMES.has(calleeName(ts, p) ?? "") ||
    firstParam === undefined ||
    !ts.isIdentifier(firstParam) ||
    receiver === undefined ||
    (await stableAccess(an.prog, firstParam)) !== receiver
  )
    return { ser: false }
  return { epoch: p.getStart(), ser: await someAsync(p.arguments.slice(1), async (a) => await isSerializableOptsExpr(ts, a, p, an.prog)) }
}

const conflictOf = (a: TxState, b: TxState): Pick<TxState, "conflict"> => {
  const conflict = a.conflict ?? b.conflict
  return conflict !== undefined ? { conflict } : {}
}

const txStateAt = async (
  an: ToctouAnalysis,
  cfg: CfgGraph,
  fn: FnDecl,
  receiver: string | undefined,
  blockId: number,
  opIndex: number
): Promise<TxState & { readonly unmodeled: readonly string[] }> => {
  const { ts } = an.prog
  let captured: TxState | undefined
  if (receiver === undefined) return { ser: false, unmodeled: [] }
  const res = await queryFactDominates<TxState>({
    graph: cfg,
    sinkBlockId: blockId,
    sinkOpIndex: opIndex,
    initialFact: await txWrap(an, fn, receiver),
    transferOp: async (f, op) => {
      if (op.kind !== "call" || !op.awaited || !ts.isCallExpression(op.node) || (await identityOfReceiver(an, op.node, false)) !== receiver) return f
      const name = calleeName(ts, op.node) ?? ""
      const sql = sqlOperationsOf(ts, op.node, await dialectOf(an.prog, op.node)).find(({ call }) => call.node === op.node)?.lowering
      if (sql?.status === "unsupported" && sql.ambiguous === true && !sql.selects && sql.writes.length === 0)
        return { ...(f.epoch !== undefined && !sql.control ? { epoch: f.epoch } : {}), ser: false, conflict: sql.reason }
      // Rejected text and unmodeled commands can end the transaction, so they drop the isolation fact.
      if (sql?.status === "unparsed" || (sql?.status === "unsupported" && sql.control)) return { ser: false }
      const stmt = sql?.status === "statement" ? sql.statement : undefined
      if (TX_END_NAMES.has(name) || stmt?.kind === "commit" || stmt?.kind === "rollback") return { ser: false }
      if (TX_START_NAMES.has(name) || stmt?.kind === "begin") return { epoch: op.node.getStart(), ser: false }
      return f.epoch !== undefined && stmt?.kind === "serializable" ? { ...f, ser: true } : f
    },
    join: (a, b) => (a.epoch === b.epoch && a.epoch !== undefined ? { epoch: a.epoch, ser: a.ser && b.ser, ...conflictOf(a, b) } : { ser: false, ...conflictOf(a, b) }),
    equals: (a, b) => a.epoch === b.epoch && a.ser === b.ser && a.conflict === b.conflict,
    factHolds: async (f) => {
      captured = f
      return true
    },
  })
  const state = captured as TxState | undefined
  return { ...(state ?? { ser: false }), unmodeled: [...res.unmodeledReasons, ...(state?.conflict !== undefined ? [state.conflict] : [])] }
}

const readReceiver = async (an: ToctouAnalysis, read: ReadVar): Promise<string | undefined> => {
  const last = an.callChain(read.node).at(-1)?.call
  if (last === undefined) return undefined
  const { ts } = an.prog
  const expr = unwrapExpr(ts, last.expression)
  if (!ts.isPropertyAccessExpression(expr)) return undefined
  const base = unwrapExpr(ts, expr.expression)
  const recv =
    read.sqlCalls.length === 0 && ts.isPropertyAccessExpression(base) && !an.callChain(read.node).some((link) => link.name === "from") ? unwrapExpr(ts, base.expression) : base
  const id = ts.isIdentifier(recv) ? await an.prog.symbolId(recv) : undefined
  const target = id !== undefined ? read.substitutions?.get(id) : undefined
  return (await isPooledReceiver(an.prog, target ?? recv)) ? nodeKey(read.site) : await stableAccess(an.prog, target ?? recv)
}

const comparison = (op: ToctouCmpOp): SqlComparison => (op === "==" || op === "===" ? "=" : op === "!==" ? "!=" : op)

const lowerRelation = async (
  an: ToctouAnalysis,
  rf: { readonly read: ReadVar; readonly field: string },
  vars: ReadonlyMap<string, ReadVar>,
  hit: WriteHit,
  atom: Atom & { readonly kind: "cmp" },
  other: Term & { readonly kind: "expr" },
  op: ToctouCmpOp,
  lockRead: boolean,
  serializable: boolean,
  graph: CfgGraph,
  site: WriteSite,
  requireAtom: boolean
): Promise<RelationalSpend> => {
  const ctx = { an, reads: vars, read: rf.read }
  if (other.path.length > 0) throw new UnmodeledRow("comparison uses an unresolved helper parameter property")
  const observed = { kind: "observed" as const, column: rf.field }
  const rhs = await rowTerm(ctx, other.node)
  const actual = compare(comparison(op), observed, rhs)
  const chosen: RowPredicate = atom.negated ? { kind: "not", inner: actual } : actual
  const route = await lowerRouteGuard(ctx, routesToWrite(graph, site.blockId, site.opIndex))
  const check: RowPredicate = requireAtom ? { kind: "and", left: chosen, right: route } : route
  const readWhere = await lowerReadWhere({ ...ctx, substitutions: rf.read.substitutions })
  const update = await lowerRowUpdate(ctx, hit, rf.field)
  const write = update.assignments.find(([field]) => field === rf.field)?.[1]
  if (write === undefined) throw new UnmodeledRow("resource deletion has no quantity update")
  const addition = write.kind === "arithmetic" && write.op === "+"
  const debit =
    write.kind === "arithmetic" && write.op === "-" && (write.left.kind === "column" || write.left.kind === "observed") && write.left.column === rf.field ? write.right : undefined
  return {
    ...(readWhere !== undefined ? { readWhere } : {}),
    ...(readWhere !== undefined && rf.read.singleResult ? { singleResult: true } : {}),
    check,
    update,
    lockRead,
    serializable,
    field: rf.field,
    ...(addition ? { limit: rhs } : {}),
    ...(debit !== undefined ? { debit } : {}),
  }
}

const numLit = async (an: ToctouAnalysis, e: TsExpression): Promise<number | undefined> => {
  const { ts } = an.prog
  const v = await an.constValue(e)
  if (ts.isNumericLiteral(v)) return Number(v.text)
  return ts.isPrefixUnaryExpression(v) && v.operator === ts.SyntaxKind.MinusToken && ts.isNumericLiteral(v.operand) ? -Number(v.operand.text) : undefined
}
const isNonNumLit = async (an: ToctouAnalysis, e: TsExpression): Promise<boolean> => {
  const { ts } = an.prog
  const v = await an.constValue(e)
  const k = v.kind
  return (
    ts.isStringLiteralLike(v) ||
    k === ts.SyntaxKind.NullKeyword ||
    k === ts.SyntaxKind.TrueKeyword ||
    k === ts.SyntaxKind.FalseKeyword ||
    (ts.isIdentifier(v) && v.text === "undefined")
  )
}
const isOrdOp = (op: ToctouCmpOp): boolean => op === "<" || op === "<=" || op === ">" || op === ">="
const validRhs = async (an: ToctouAnalysis, t: Term, op: ToctouCmpOp): Promise<boolean> =>
  t.kind === "expr" && !(await isNonNumLit(an, t.node)) && (isOrdOp(op) || (await numLit(an, t.node)) !== undefined)

const operandKey = async (an: ToctouAnalysis, e: TsExpression): Promise<string> => {
  const { ts } = an.prog
  const sym = await an.rootSymbol(e)
  let cur = unwrapExpr(ts, e)
  const path: string[] = []
  while (ts.isPropertyAccessExpression(cur)) {
    path.unshift(cur.name.text)
    cur = unwrapExpr(ts, cur.expression)
  }
  return sym !== undefined ? `sym:${sym}${path.length > 0 ? `.${path.join(".")}` : ""}` : `expr:${unwrapExpr(ts, e).getText()}`
}
const toOperand = async (an: ToctouAnalysis, vars: ReadonlyMap<string, ReadVar>, read: ReadVar, e: TsExpression, path: readonly string[] = []): Promise<ToctouOperand> => {
  const { ts } = an.prog
  const lit = path.length === 0 ? await numLit(an, e) : undefined
  if (lit !== undefined) return { kind: "literal", value: lit }
  const u = unwrapExpr(ts, e)
  const rf = await an.readFieldOf({ kind: "expr", node: u, path }, vars)
  if (rf !== undefined && rf.read.symbolId === read.symbolId) return { kind: "field", name: rf.field }
  const base = ts.isIdentifier(u) ? u.text : u.getText()
  return { kind: "param", name: [base, ...path].join("."), key: [await operandKey(an, u), ...path].join(".") }
}

const pickMode = (f: ToctouFacts, atomic: boolean): DbGuardMode =>
  f.hasRowLockSqlLiteral
    ? "RowLockForUpdate"
    : f.hasOptimisticVersionWhere
      ? "OptimisticVersion"
      : atomic
        ? "AtomicConditional"
        : f.hasSerializableTx
          ? "SerializableTx"
          : "Unguarded"
const sameOperand = (g: ToctouWhereGuard, o: ToctouOperand | undefined): boolean =>
  o?.kind === "param" && (g.rhsKey !== undefined && o.key !== undefined ? g.rhsKey === o.key : g.rhsName !== undefined && g.rhsName === o.name)
const validAtomic = (g: ToctouWhereGuard | undefined, wOp: ToctouWriteOp | undefined, opd: ToctouOperand | undefined): boolean =>
  g !== undefined &&
  (g.rhsKind !== "literal" || (g.rhsValue ?? 0) > 0) &&
  (wOp === "sub" && opd !== undefined ? (g.rhsKind === "literal" ? opd.kind === "literal" && g.rhsValue === opd.value : sameOperand(g, opd)) : g.rhsKind !== "literal")

interface WriteSite {
  readonly blockId: number
  readonly opIndex: number
  readonly hit: WriteHit
}
const collectWrites = async (an: ToctouAnalysis, cfg: CfgGraph): Promise<readonly WriteSite[]> => {
  const out: WriteSite[] = []
  for (const b of cfg.blocks) {
    await forEachAsync(b.ops, async (op, i) => {
      const hit = op.kind === "call" && an.prog.ts.isCallExpression(op.node) ? await an.classifyWrite(op.node) : undefined
      if (hit !== undefined) out.push({ blockId: b.id, opIndex: i, hit })
    })
  }
  return out.sort((a, b) => a.hit.node.pos - b.hit.node.pos)
}

const matchAtom = async (
  an: ToctouAnalysis,
  cfg: CfgGraph,
  fn: FnDecl,
  vars: ReadonlyMap<string, ReadVar>,
  site: WriteSite,
  atom: Atom & { readonly kind: "cmp" },
  unmodeled: readonly string[],
  requireAtom: boolean
): Promise<ToctouMatch | undefined> => {
  for (const [side, other, op] of [
    [atom.lhs, atom.rhs, atom.op],
    [atom.rhs, atom.lhs, flipOp(atom.op)],
  ] as const) {
    const rf = await an.readFieldOf(side, vars)
    if (rf === undefined || !(await validRhs(an, other, op)) || other.kind !== "expr") continue
    if (rf.read.model !== "" && site.hit.model !== "" && rf.read.model !== site.hit.model) continue
    const ctx: WriteFactCtx = { an, opnd: async (e) => await toOperand(an, vars, rf.read, e) }
    const wi = await extractWrite(ctx, site.hit, rf.field)
    if (!wi.matched) continue
    const whereGuard = await extractWhereGuard(ctx, site.hit, rf.field)
    const receiver = await readReceiver(an, rf.read)
    const writeReceiver = await identityOfReceiver(an, site.hit.node, site.hit.sqlCalls.length === 0 && !an.callChain(site.hit.node).some((link) => link.name === "set"))
    const actualRead = cfg.blocks
      .flatMap((b) => b.ops.map((op, i) => ({ op, blockId: b.id, opIndex: i })))
      .find(({ op: entry }) => entry.kind === "call" && entry.node === rf.read.site)
    const txRead = await txStateAt(an, cfg, fn, receiver, actualRead?.blockId ?? rf.read.blockId, actualRead?.opIndex ?? rf.read.opIndex)
    const txWrite = await txStateAt(an, cfg, fn, writeReceiver, site.blockId, site.opIndex)
    const sameTransaction = receiver !== undefined && receiver === writeReceiver && txRead.epoch !== undefined && txRead.epoch === txWrite.epoch
    const lockRead = sameTransaction && rf.read.lock
    const serializable = sameTransaction && txRead.ser
    const reasons = new Set([...unmodeled, ...txRead.unmodeled, ...txWrite.unmodeled])
    const lockConflict = lockRead && rf.read.sqlCalls.length > 0 ? rowLockConflict(await dialectOf(an.prog, rf.read.node)) : undefined
    if (lockConflict !== undefined) reasons.add(lockConflict)
    if (sameTransaction && (await dialectOf(an.prog, site.hit.node)) === "sqlite")
      reasons.add("SQLite transactions are serializable without row locks, and the model uses PostgreSQL isolation")
    let relation: RelationalSpend | undefined
    try {
      relation = await lowerRelation(an, rf, vars, site.hit, atom, other, op, lockRead, serializable, cfg, site, requireAtom)
      if (actualRead?.op.kind === "call" && !actualRead.op.awaited) reasons.add("database read result is not awaited")
    } catch (error) {
      if (!(error instanceof UnmodeledRow)) throw error
      reasons.add(error.message)
    }
    const facts: ToctouFacts = {
      readField: rf.field,
      checkOp: op,
      checkRhs: await toOperand(an, vars, rf.read, other.node, other.path),
      checkNegated: atom.negated,
      ...(wi.writeOp !== undefined ? { writeOp: wi.writeOp } : {}),
      ...(wi.writeOperand !== undefined ? { writeOperand: wi.writeOperand } : {}),
      ...(whereGuard !== undefined ? { whereGuard } : {}),
      hasRowLockSqlLiteral: lockRead,
      hasSerializableTx: serializable,
      ...(relation !== undefined ? { relation } : {}),
      hasOptimisticVersionWhere: await hasOptimisticCas(ctx, site.hit),
    }
    return {
      field: rf.field,
      guardMode: pickMode(facts, validAtomic(whereGuard, wi.writeOp, wi.writeOperand)),
      writeNode: site.hit.node,
      facts,
      unmodeled: [...reasons],
    }
  }
  return undefined
}

/** Find a read -> must-hold compare(field) -> write(same model & field) TOCTOU triple in `fn` using the shared ts-dataflow CFG. */
export const findToctouMatches = async (ts: TsModule, sf: TsSourceFile, fn: FnDecl, isCtrl: (c: CallNode) => boolean, prog?: DataflowProgram): Promise<readonly ToctouMatch[]> => {
  const p = prog ?? (await createDataflowProgram(ts, [{ path: sf.fileName, code: sf.text }]))
  const fnP = prog !== undefined ? fn : sameNode(ts, p.getSourceFile(sf.fileName), fn)
  if (fnP?.body === undefined) return []
  const an = createToctouAnalysis(p, isCtrl)
  const cfg = await buildCfg(p, fnP)
  const vars = await an.readVars(cfg)
  if (vars.size === 0) return []
  const matches: ToctouMatch[] = []
  for (const site of await collectWrites(an, cfg)) {
    const mf = await an.mustFactsAt(cfg, site.blockId, site.opIndex)
    if (mf === undefined) continue
    for (const atom of mf.atoms) {
      if (atom.kind !== "cmp") continue
      const m = await matchAtom(an, cfg, fnP, vars, site, atom, mf.unmodeled, true)
      if (m !== undefined && !matches.some((other) => other.writeNode === m.writeNode && other.field === m.field)) matches.push(m)
    }
    try {
      const candidates = await flatMapAsync(
        routesToWrite(cfg, site.blockId, site.opIndex),
        async (route) => await flatMapAsync(route.conditions, async (condition) => await comparisonCandidates(an, condition.condExpr, condition.negated))
      )
      for (const candidate of candidates) {
        const match = await matchAtom(an, cfg, fnP, vars, site, candidate, mf.unmodeled, false)
        if (match !== undefined && !matches.some((previous) => previous.writeNode === match.writeNode && previous.field === match.field)) matches.push(match)
      }
    } catch (error) {
      if (!(error instanceof UnmodeledRow)) throw error
    }
  }
  return matches
}

export const findToctouMatch = async (ts: TsModule, sf: TsSourceFile, fn: FnDecl, isCtrl: (c: CallNode) => boolean, prog?: DataflowProgram): Promise<ToctouMatch | undefined> =>
  (await findToctouMatches(ts, sf, fn, isCtrl, prog))[0]
