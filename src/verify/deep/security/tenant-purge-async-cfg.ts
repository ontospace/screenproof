// Real async-callback CFG-to-SMT2 lowering and Z3 model witness extraction for tenant-purge.
import type * as tsModule from "../../../lang/ts"
import { lineOf } from "../../ast-utils"
import { emitBoundaryVarConstraint } from "./tenant-purge-boundary-smt"
import { isLoopNode, isLoopStatement, lower, unwrapExpr, type BoundaryVarFacts, type TenantKeySite } from "./tenant-purge-paths"
import { collectTakenSteps, emitKeyBinding, parseSmtModelValues, type SmtBuildResult, type TraceDecision } from "./tenant-purge-cfg"

type TsModule = typeof tsModule
type TsNode = tsModule.Node
type TsSourceFile = tsModule.SourceFile
type TsStatement = tsModule.Statement

export interface AsyncCfgInput {
  readonly location: string
  readonly source: "fetch" | "websocket" | "await"
  readonly targetName: string
  readonly keySite?: TenantKeySite
  readonly callbackStatements: readonly TsStatement[]
  readonly callbackExpr?: tsModule.Expression
  readonly enclosingBeforeStatements: readonly TsStatement[]
  readonly mutationNode: TsNode
  readonly sourceFile: TsSourceFile
  readonly hasSignalOpt: boolean
  readonly boundaryFacts?: BoundaryVarFacts
}

export interface AsyncSmtMeta {
  readonly decisions: readonly TraceDecision[]
  readonly usesAbort: boolean
  readonly usesCancelled: boolean
  readonly usesEpoch: boolean
  readonly usesTenant: boolean
  readonly hasTenantKeyBinding: boolean
}

const START_EPOCH_RE = /(?:req|request|start|my|init|initial|saved|captured|expected|prev).*?(?:epoch|gen|generation|seq|reqid|requestid|nonce)|epoch_?start/i
const NOW_EPOCH_RE =
  /(?:curr|current|active|latest|global|session|live).*?(?:epoch|gen|generation|seq|reqid|requestid|nonce)|^(?:epoch|generation|seq|nonce)$|epoch_?(?:now|after)/i
const START_TENANT_RE = /(?:req|request|start|my|init|initial|saved|captured|expected|prev).*?(?:tenant|org|workspace|account|user)|tenant_?start/i
const NOW_TENANT_RE = /(?:curr|current|active|latest|live).*?(?:tenant|org|workspace|account|user)|tenant_?now/i
const ABORT_RE = /(?:^|\.)aborted$/i
const CANCEL_RE = /^(?:cancelled|canceled|isstale|stale)$/i

interface AsyncCtx {
  readonly ts: TsModule
  readonly sf: TsSourceFile
  readonly targetNode: TsNode
  readonly lines: string[]
  readonly aliases: Map<string, string>
  readonly boolAliases: Map<string, string>
  readonly symMap: Map<string, "epoch_start" | "epoch_now" | "tenant_start" | "tenant_now">
  readonly boundaryFacts?: BoundaryVarFacts
  readonly liveEpochVars: Set<string>
  readonly liveTenantVars: Set<string>
  counter: number
  usesAbort: boolean
  usesCancelled: boolean
  usesEpoch: boolean
  usesTenant: boolean
  targetLowered: boolean
  unsupported?: string
}

interface AsyncState {
  readonly ex: string
  readonly mut: string
  readonly brk?: string
}

const toBlockStmts = (ts: TsModule, s: TsStatement): readonly TsStatement[] => (ts.isBlock(s) ? s.statements : [s])
const locOf = (sf: TsSourceFile, n: TsNode): string => `${sf.fileName}:${lineOf(sf, n)}`
const shortText = (sf: TsSourceFile, n: TsNode): string => n.getText(sf).replaceAll(/\s+/g, " ").trim().slice(0, 48)
const freshA = (ctx: AsyncCtx, tag: string): string => `${tag}_${ctx.counter++}`
const emitABool = (ctx: AsyncCtx, expr: string, tag = "ax"): string => {
  const v = freshA(ctx, tag)
  ctx.lines.push(`(declare-const ${v} Bool)`, `(assert (= ${v} ${expr}))`)
  return v
}
const nodeContains = (outer: TsNode, inner: TsNode): boolean => inner.pos >= outer.pos && inner.end <= outer.end
const inactiveA = (st: AsyncState): string => (st.brk !== undefined ? `(or ${st.ex} ${st.brk})` : st.ex)

const resolveIntSym = (ctx: AsyncCtx, expr: tsModule.Expression): string | undefined => {
  const e = unwrapExpr(ctx.ts, expr)
  const raw = e.getText(ctx.sf).trim()
  const mapped = ctx.symMap.get(raw) ?? ctx.symMap.get(raw.replace(/\.current$/, ""))
  if (mapped !== undefined) {
    if (mapped.startsWith("epoch")) ctx.usesEpoch = true
    else ctx.usesTenant = true
    return mapped
  }
  const bf = ctx.boundaryFacts
  if (bf !== undefined && bf.moduleLets.has(raw)) {
    if (START_EPOCH_RE.test(lower(raw)) || NOW_EPOCH_RE.test(lower(raw)) || bf.incremented.has(raw) || rawMentionsIncrement(bf, raw)) {
      ctx.usesEpoch = true
      ctx.liveEpochVars.add(raw)
      return "epoch_now"
    }
    if (START_TENANT_RE.test(lower(raw)) || NOW_TENANT_RE.test(lower(raw)) || bf.assigned.has(raw)) {
      ctx.usesTenant = true
      ctx.liveTenantVars.add(raw)
      return "tenant_now"
    }
  }
  const lo = lower(raw)
  if (ctx.ts.isPropertyAccessExpression(e) && lower(e.name.text) === "current") {
    const base = lower(e.expression.getText(ctx.sf))
    if (/epoch|gen|seq|reqid|nonce/.test(base)) {
      ctx.usesEpoch = true
      return "epoch_now"
    }
    if (/tenant|org|user|workspace/.test(base)) {
      ctx.usesTenant = true
      return "tenant_now"
    }
  }
  if (START_EPOCH_RE.test(lo)) {
    ctx.usesEpoch = true
    return "epoch_start"
  }
  if (NOW_EPOCH_RE.test(lo)) {
    ctx.usesEpoch = true
    ctx.liveEpochVars.add(raw)
    return "epoch_now"
  }
  if (START_TENANT_RE.test(lo)) {
    ctx.usesTenant = true
    return "tenant_start"
  }
  if (NOW_TENANT_RE.test(lo)) {
    ctx.usesTenant = true
    ctx.liveTenantVars.add(raw)
    return "tenant_now"
  }
  if (/^(?:tenantid|orgid|userid|workspaceid|accountid)$/.test(lo)) {
    ctx.usesTenant = true
    return "tenant_start"
  }
  return ctx.ts.isNumericLiteral(e) ? e.text : undefined
}

const lowerCmp = (ts: TsModule, kind: tsModule.SyntaxKind, l: string, r: string): string | undefined => {
  if (kind === ts.SyntaxKind.EqualsEqualsEqualsToken || kind === ts.SyntaxKind.EqualsEqualsToken) return `(= ${l} ${r})`
  if (kind === ts.SyntaxKind.ExclamationEqualsEqualsToken || kind === ts.SyntaxKind.ExclamationEqualsToken) return `(not (= ${l} ${r}))`
  if (kind === ts.SyntaxKind.LessThanToken) return `(< ${l} ${r})`
  if (kind === ts.SyntaxKind.LessThanEqualsToken) return `(<= ${l} ${r})`
  if (kind === ts.SyntaxKind.GreaterThanToken) return `(> ${l} ${r})`
  if (kind === ts.SyntaxKind.GreaterThanEqualsToken) return `(>= ${l} ${r})`
  return undefined
}

const lowerAsyncCond = (ctx: AsyncCtx, expr: tsModule.Expression): string => {
  const e = unwrapExpr(ctx.ts, expr)
  if (e.kind === ctx.ts.SyntaxKind.TrueKeyword) return "true"
  if (e.kind === ctx.ts.SyntaxKind.FalseKeyword) return "false"
  if (ctx.ts.isPrefixUnaryExpression(e) && e.operator === ctx.ts.SyntaxKind.ExclamationToken) return `(not ${lowerAsyncCond(ctx, e.operand)})`
  if (ctx.ts.isBinaryExpression(e)) {
    const k = e.operatorToken.kind
    if (k === ctx.ts.SyntaxKind.AmpersandAmpersandToken) return `(and ${lowerAsyncCond(ctx, e.left)} ${lowerAsyncCond(ctx, e.right)})`
    if (k === ctx.ts.SyntaxKind.BarBarToken) return `(or ${lowerAsyncCond(ctx, e.left)} ${lowerAsyncCond(ctx, e.right)})`
    const l = resolveIntSym(ctx, e.left)
    const r = resolveIntSym(ctx, e.right)
    if (l !== undefined && r !== undefined) {
      const cmp = lowerCmp(ctx.ts, k, l, r)
      if (cmp !== undefined) return cmp
    }
  }
  const raw = e.getText(ctx.sf).trim()
  const alias = ctx.boolAliases.get(raw)
  if (alias !== undefined) return alias
  if (ABORT_RE.test(raw)) {
    ctx.usesAbort = true
    return "aborted"
  }
  if (CANCEL_RE.test(lower(raw))) {
    ctx.usesCancelled = true
    return "cancelled"
  }
  const prev = ctx.aliases.get(raw)
  if (prev !== undefined) return prev
  const v = freshA(ctx, "abr")
  ctx.lines.push(`(declare-const ${v} Bool) ; ${shortText(ctx.sf, e)}`)
  ctx.aliases.set(raw, v)
  return v
}

const recordAliasDecl = (ctx: AsyncCtx, stmt: TsStatement): void => {
  if (!ctx.ts.isVariableStatement(stmt)) return
  const isConst = (stmt.declarationList.flags & ctx.ts.NodeFlags.Const) !== 0
  for (const d of stmt.declarationList.declarations) {
    if (!ctx.ts.isIdentifier(d.name) || d.initializer === undefined) continue
    const lhs = d.name.text
    const rhs = unwrapExpr(ctx.ts, d.initializer)
    const rhsText = rhs.getText(ctx.sf).trim()
    const rhsSym = resolveIntSym(ctx, rhs)
    if (rhsSym === "epoch_now" || rhsSym === "epoch_start") ctx.symMap.set(lhs, "epoch_start")
    else if (rhsSym === "tenant_now" || rhsSym === "tenant_start") ctx.symMap.set(lhs, "tenant_start")
    else if (isConst && (rhs.kind === ctx.ts.SyntaxKind.TrueKeyword || rhs.kind === ctx.ts.SyntaxKind.FalseKeyword))
      ctx.boolAliases.set(lhs, rhs.kind === ctx.ts.SyntaxKind.TrueKeyword ? "true" : "false")
    else if (isConst && (ctx.ts.isBinaryExpression(rhs) || ctx.ts.isPrefixUnaryExpression(rhs) || ABORT_RE.test(rhsText))) ctx.boolAliases.set(lhs, lowerAsyncCond(ctx, rhs))
  }
}

const lowerAsyncExprTarget = (ctx: AsyncCtx, expr: tsModule.Expression, st: AsyncState, dec: TraceDecision[]): AsyncState => {
  const e = unwrapExpr(ctx.ts, expr)
  if (!nodeContains(e, ctx.targetNode)) return st
  if (ctx.ts.isBinaryExpression(e) && (e.operatorToken.kind === ctx.ts.SyntaxKind.AmpersandAmpersandToken || e.operatorToken.kind === ctx.ts.SyntaxKind.BarBarToken)) {
    const cond = lowerAsyncCond(ctx, e.left)
    const br = freshA(ctx, "asc")
    ctx.lines.push(`(declare-const ${br} Bool)`, `(assert (= ${br} ${cond}))`)
    const isAnd = e.operatorToken.kind === ctx.ts.SyntaxKind.AmpersandAmpersandToken
    const rhsDec: TraceDecision[] = []
    const rhsSt = lowerAsyncExprTarget(ctx, e.right, st, rhsDec)
    dec.push({ varName: br, kind: "short-circuit", label: shortText(ctx.sf, e.left), location: locOf(ctx.sf, e), ...(isAnd ? { thenNode: rhsDec } : { elseNode: rhsDec }) })
    return { ex: st.ex, mut: emitABool(ctx, isAnd ? `(ite ${br} ${rhsSt.mut} ${st.mut})` : `(ite ${br} ${st.mut} ${rhsSt.mut})`, "mut") }
  }
  if (ctx.ts.isConditionalExpression(e)) {
    const cond = lowerAsyncCond(ctx, e.condition)
    const br = freshA(ctx, "atern")
    ctx.lines.push(`(declare-const ${br} Bool)`, `(assert (= ${br} ${cond}))`)
    const tDec: TraceDecision[] = []
    const fDec: TraceDecision[] = []
    const tSt = lowerAsyncExprTarget(ctx, e.whenTrue, st, tDec)
    const fSt = lowerAsyncExprTarget(ctx, e.whenFalse, st, fDec)
    dec.push({ varName: br, kind: "short-circuit", label: shortText(ctx.sf, e.condition), location: locOf(ctx.sf, e), thenNode: tDec, elseNode: fDec })
    return { ex: st.ex, mut: emitABool(ctx, `(ite ${br} ${tSt.mut} ${fSt.mut})`, "mut") }
  }
  ctx.targetLowered = true
  return { ex: st.ex, mut: emitABool(ctx, `(or ${st.mut} (not ${st.ex}))`, "mut") }
}

const lowerAsyncSwitch = (ctx: AsyncCtx, stmt: tsModule.SwitchStatement, st: AsyncState, dec: TraceDecision[]): AsyncState => {
  const clauses = stmt.caseBlock.clauses
  if (clauses.length > 16) {
    ctx.unsupported = `switch statement with ${clauses.length} clauses at ${locOf(ctx.sf, stmt)} exceeds CFG lowering limit`
    return st
  }
  const swVar = freshA(ctx, "asw")
  const hasDefault = clauses.some((c) => ctx.ts.isDefaultClause(c))
  ctx.lines.push(`(declare-const ${swVar} Int)`, `(assert (and (>= ${swVar} ${hasDefault ? 0 : -1}) (< ${swVar} ${clauses.length})))`)
  const entries: AsyncState[] = []
  const caseDecs: { readonly idx: number; readonly label: string; readonly children: TraceDecision[] }[] = []
  for (let i = 0; i < clauses.length; i++) {
    const c = clauses[i]!
    const label = ctx.ts.isDefaultClause(c) ? "default" : `case ${shortText(ctx.sf, c.expression)}`
    const children: TraceDecision[] = []
    let runSt: AsyncState = { ex: st.ex, mut: st.mut, brk: "false" }
    for (let j = i; j < clauses.length; j++) {
      runSt = lowerAsyncStmts(ctx, clauses[j]!.statements, runSt, children)
      if (ctx.unsupported !== undefined) return st
      if (clauses[j]!.statements.some((s) => ctx.ts.isBreakStatement(s) || ctx.ts.isReturnStatement(s) || ctx.ts.isThrowStatement(s))) break
    }
    entries.push(runSt)
    caseDecs.push({ idx: i, label, children })
  }
  dec.push({ varName: swVar, kind: "switch", label: `switch (${shortText(ctx.sf, stmt.expression)})`, location: locOf(ctx.sf, stmt), cases: caseDecs })
  let exExpr = st.ex
  let mutExpr = st.mut
  for (let i = clauses.length - 1; i >= 0; i--) {
    const cs = entries[i]!
    exExpr = `(ite (= ${swVar} ${i}) ${cs.ex} ${exExpr})`
    mutExpr = `(ite (= ${swVar} ${i}) ${cs.mut} ${mutExpr})`
  }
  return { ...st, ex: emitABool(ctx, `(ite ${inactiveA(st)} ${st.ex} ${exExpr})`, "aex"), mut: emitABool(ctx, `(ite ${inactiveA(st)} ${st.mut} ${mutExpr})`, "mut") }
}

const lowerAsyncStmt = (ctx: AsyncCtx, stmt: TsStatement, st: AsyncState, dec: TraceDecision[]): AsyncState => {
  if (ctx.unsupported !== undefined) return st
  const { ts, sf } = ctx
  const hasMut = nodeContains(stmt, ctx.targetNode)
  if (isLoopStatement(ts, stmt)) {
    if (hasMut) ctx.unsupported = `async mutation inside loop at ${locOf(sf, stmt)} cannot be lowered cleanly to QF_LIA`
    return st
  }
  if (ts.isBlock(stmt)) return lowerAsyncStmts(ctx, stmt.statements, st, dec)
  if (ts.isBreakStatement(stmt)) return st.brk !== undefined ? { ...st, brk: emitABool(ctx, "true", "abrk") } : st
  if (ts.isSwitchStatement(stmt)) return lowerAsyncSwitch(ctx, stmt, st, dec)
  if (ts.isIfStatement(stmt)) {
    const cond = lowerAsyncCond(ctx, stmt.expression)
    const br = freshA(ctx, "agr")
    ctx.lines.push(`(declare-const ${br} Bool)`, `(assert (= ${br} ${cond}))`)
    const tDec: TraceDecision[] = []
    const fDec: TraceDecision[] = []
    const tSt = lowerAsyncStmts(ctx, toBlockStmts(ts, stmt.thenStatement), st, tDec)
    const fSt = stmt.elseStatement !== undefined ? lowerAsyncStmts(ctx, toBlockStmts(ts, stmt.elseStatement), st, fDec) : st
    dec.push({ varName: br, kind: "if", label: `if (${shortText(sf, stmt.expression)})`, location: locOf(sf, stmt), thenNode: tDec, elseNode: fDec })
    return {
      ex: emitABool(ctx, `(ite ${inactiveA(st)} ${st.ex} (ite ${br} ${tSt.ex} ${fSt.ex}))`, "aex"),
      mut: emitABool(ctx, `(ite ${inactiveA(st)} ${st.mut} (ite ${br} ${tSt.mut} ${fSt.mut}))`, "mut"),
      ...(st.brk !== undefined ? { brk: emitABool(ctx, `(ite ${inactiveA(st)} ${st.brk} (ite ${br} ${tSt.brk ?? "false"} ${fSt.brk ?? "false"}))`, "abrk") } : {}),
    }
  }
  if (ts.isTryStatement(stmt)) {
    const tSt = lowerAsyncStmts(ctx, stmt.tryBlock.statements, st, dec)
    let merged = tSt
    if (stmt.catchClause !== undefined && nodeContains(stmt.catchClause, ctx.targetNode)) {
      const cSt = lowerAsyncStmts(ctx, stmt.catchClause.block.statements, st, dec)
      merged = { ex: emitABool(ctx, `(and ${tSt.ex} ${cSt.ex})`, "aex"), mut: emitABool(ctx, `(or ${tSt.mut} ${cSt.mut})`, "mut") }
    }
    if (stmt.finallyBlock !== undefined) {
      const fSt = lowerAsyncStmts(ctx, stmt.finallyBlock.statements, { ex: "false", mut: merged.mut }, dec)
      return { ex: emitABool(ctx, `(or ${merged.ex} ${fSt.ex})`, "aex"), mut: fSt.mut }
    }
    return merged
  }
  if (ts.isReturnStatement(stmt) || ts.isThrowStatement(stmt)) {
    const next = hasMut && stmt.expression !== undefined ? lowerAsyncExprTarget(ctx, stmt.expression, st, dec) : st
    return { ...next, ex: emitABool(ctx, "true", "aex") }
  }
  if (hasMut) {
    if (ts.isExpressionStatement(stmt)) return lowerAsyncExprTarget(ctx, stmt.expression, st, dec)
    ctx.targetLowered = true
    return { ...st, mut: emitABool(ctx, `(or ${st.mut} (not ${inactiveA(st)}))`, "mut") }
  }
  recordAliasDecl(ctx, stmt)
  return st
}

const lowerAsyncStmts = (ctx: AsyncCtx, stmts: readonly TsStatement[], init: AsyncState, dec: TraceDecision[]): AsyncState => {
  let st = init
  for (const stmt of stmts) {
    st = lowerAsyncStmt(ctx, stmt, st, dec)
    if (ctx.unsupported !== undefined) return st
  }
  return st
}

const rawMentionsIncrement = (bf: BoundaryVarFacts, name: string): boolean => bf.incremented.has(name) || bf.assigned.has(name)

/** Lower an async callback's actual CFG guards and mutation reachability into QF_LIA SMT2. */
export const buildAsyncCfgSmt2 = (ts: TsModule, site: AsyncCfgInput): SmtBuildResult<AsyncSmtMeta> => {
  let cur: TsNode | undefined = site.mutationNode.parent
  while (cur !== undefined && cur !== site.sourceFile) {
    if (isLoopNode(ts, cur) && cur.pos >= (site.callbackStatements[0]?.pos ?? site.callbackExpr?.pos ?? 0)) {
      return { kind: "unsupported", reason: `async mutation inside loop at ${site.location} cannot be lowered cleanly to QF_LIA` }
    }
    cur = cur.parent
  }
  const header: string[] = [
    "(set-logic QF_LIA)",
    "(declare-const tenant_a_payload Int)",
    "(declare-const epoch_start Int)",
    "(declare-const epoch_now Int)",
    "(declare-const tenant_start Int)",
    "(declare-const tenant_now Int)",
    "(declare-const key_write_a Int)",
    "(declare-const key_read_b Int)",
    "(declare-const tenant_b_obs Int)",
    "(assert (> tenant_a_payload 0))",
    "(assert (> epoch_start 0))",
    "(assert (> tenant_start 0))",
    "(assert (> tenant_now 0))",
  ]
  const bodyLines: string[] = []
  const ctx: AsyncCtx = {
    ts,
    sf: site.sourceFile,
    targetNode: site.mutationNode,
    lines: bodyLines,
    aliases: new Map(),
    boolAliases: new Map(),
    symMap: new Map(),
    ...(site.boundaryFacts !== undefined ? { boundaryFacts: site.boundaryFacts } : {}),
    liveEpochVars: new Set(),
    liveTenantVars: new Set(),
    counter: 0,
    usesAbort: false,
    usesCancelled: false,
    usesEpoch: false,
    usesTenant: false,
    targetLowered: false,
  }
  for (const pre of site.enclosingBeforeStatements) recordAliasDecl(ctx, pre)
  const dec: TraceDecision[] = []
  let endSt: AsyncState = { ex: "false", mut: "false" }
  if (site.callbackStatements.length > 0) endSt = lowerAsyncStmts(ctx, site.callbackStatements, endSt, dec)
  else if (site.callbackExpr !== undefined) endSt = lowerAsyncExprTarget(ctx, site.callbackExpr, endSt, dec)
  if (ctx.unsupported !== undefined) return { kind: "unsupported", reason: ctx.unsupported }
  if (!ctx.targetLowered) return { kind: "unsupported", reason: `could not locate mutation node in async CFG at ${site.location}` }
  const bf = site.boundaryFacts
  const epLet = bf !== undefined && bf.boundaryCount > 0 ? [...ctx.liveEpochVars].find((v) => bf.moduleLets.has(v)) : undefined
  if (bf !== undefined && epLet !== undefined) emitBoundaryVarConstraint(ts, site.sourceFile, bf, epLet, "epoch", header, "bep")
  else header.push("(assert (> epoch_now epoch_start))")
  const tnLet = bf !== undefined && bf.boundaryCount > 0 ? [...ctx.liveTenantVars].find((v) => bf.moduleLets.has(v)) : undefined
  if (bf !== undefined && tnLet !== undefined) emitBoundaryVarConstraint(ts, site.sourceFile, bf, tnLet, "tenant", header, "btn")
  else header.push("(assert (not (= tenant_start tenant_now)))")
  if (ctx.usesAbort) header.push("(declare-const aborted Bool)", "(assert (= aborted true))")
  if (ctx.usesCancelled) header.push("(declare-const cancelled Bool)", "(assert (= cancelled true))")
  const keyInfo = emitKeyBinding(bodyLines, site.keySite !== undefined ? [site.keySite] : [], "key_write_a", "key_read_b", "tenant_start", "tenant_now")
  bodyLines.push(
    `(assert (= tenant_b_obs (ite (and ${endSt.mut} (= key_write_a key_read_b)) tenant_a_payload 0)))`,
    "; @goal",
    "(assert (> tenant_b_obs 0))",
    "(check-sat)",
    "(get-model)"
  )
  return {
    kind: "ok",
    smt2: [...header, ...bodyLines].join("\n"),
    meta: {
      decisions: dec,
      usesAbort: ctx.usesAbort,
      usesCancelled: ctx.usesCancelled,
      usesEpoch: ctx.usesEpoch,
      usesTenant: ctx.usesTenant,
      hasTenantKeyBinding: keyInfo.hasTenant,
    },
  }
}

/** Extract concrete 4-step witness from a Z3 `sat` model for an async stale-write violation. */
export const extractAsyncModelWitness = (
  model: string | undefined,
  meta: AsyncSmtMeta,
  site: { readonly source: string; readonly targetName: string; readonly location: string },
  boundaryLabel: string
): readonly string[] => {
  const vals = parseSmtModelValues(model)
  const taken: string[] = []
  collectTakenSteps(meta.decisions, vals, taken)
  const epA = vals.get("epoch_start")
  const epB = vals.get("epoch_now")
  const epochNote = epA !== undefined && epB !== undefined ? `epoch ${epA} -> ${epB}` : "session boundary crossed"
  const guardNote = taken.length > 0 ? taken.join("; ") : "no AbortSignal, epoch, or tenant guard before write"
  return [
    `1. Tenant A: starts ${site.source} request at ${site.location} (${epochNote})`,
    `2. Switch A->B: invokes '${boundaryLabel}()' while request is in flight`,
    `3. Async Resolve: callback reaches '${site.targetName}' via ${guardNote}`,
    `4. Tenant B Observes: callback overwrites '${site.targetName}' with Tenant A data`,
  ]
}
