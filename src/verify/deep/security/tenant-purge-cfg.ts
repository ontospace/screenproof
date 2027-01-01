// Real boundary CFG-to-SMT2 lowering and Z3 model witness extraction for tenant-purge state cells.
import type tsModule from "typescript"
import { lineOf } from "../../ast-utils"
import { findResetInNode, hasDynamicStorageResetInNode, isLoopStatement, unwrapExpr, type TenantCellTarget, type TenantKeySite } from "./tenant-purge-paths"

type TsModule = typeof tsModule
type TsNode = tsModule.Node
type TsSourceFile = tsModule.SourceFile
type TsStatement = tsModule.Statement

export interface BoundaryCfgInput {
  readonly name: string
  readonly location: string
  readonly statements: readonly TsStatement[]
  readonly sourceFile: TsSourceFile
}

export interface TraceDecision {
  readonly varName: string
  readonly kind: "if" | "switch" | "try" | "loop-exit" | "short-circuit" | "guard"
  readonly label: string
  readonly location: string
  readonly thenNode?: TraceDecision[]
  readonly elseNode?: TraceDecision[]
  readonly cases?: readonly { readonly idx: number; readonly label: string; readonly children: TraceDecision[] }[]
  readonly resetLabel?: string
}

export interface CfgSmtMeta {
  readonly sawAnyClear: boolean
  readonly boundaryNames: readonly string[]
  readonly boundaryTrees: readonly { readonly name: string; readonly decisions: readonly TraceDecision[] }[]
  readonly hasTenantKeyBinding: boolean
  readonly keySiteLabel: string
}

export type SmtBuildResult<M> = { readonly kind: "ok"; readonly smt2: string; readonly meta: M } | { readonly kind: "unsupported"; readonly reason: string }

interface CfgState {
  readonly s: string
  readonly ex: string
  readonly brk?: string
}

interface EmitCtx {
  readonly ts: TsModule
  readonly sf: TsSourceFile
  readonly cell: TenantCellTarget
  readonly prefix: string
  readonly lines: string[]
  readonly condVars: Map<string, string>
  counter: number
  sawAnyClear: boolean
  unsupported?: string
}

const fresh = (ctx: EmitCtx, tag: string): string => `${ctx.prefix}_${tag}_${ctx.counter++}`
const canonCond = (text: string): string => text.replaceAll(/\s+/g, "").replace(/^\((.*)\)$/, "$1")
const toBlockStmts = (ts: TsModule, s: TsStatement): readonly TsStatement[] => (ts.isBlock(s) ? s.statements : [s])
const locOf = (sf: TsSourceFile, n: TsNode): string => `${sf.fileName}:${lineOf(sf, n)}`
const shortText = (sf: TsSourceFile, n: TsNode): string => n.getText(sf).replaceAll(/\s+/g, " ").trim().slice(0, 48)
const emitState = (ctx: EmitCtx, expr: string): string => {
  const v = fresh(ctx, "s")
  ctx.lines.push(`(declare-const ${v} Int)`, `(assert (= ${v} ${expr}))`)
  return v
}
const emitBool = (ctx: EmitCtx, expr: string, tag = "ex"): string => {
  const v = fresh(ctx, tag)
  ctx.lines.push(`(declare-const ${v} Bool)`, `(assert (= ${v} ${expr}))`)
  return v
}
const notActive = (st: CfgState): string => (st.brk !== undefined ? `(or ${st.ex} ${st.brk})` : st.ex)

const lowerCellCondExpr = (ctx: EmitCtx, expr: tsModule.Expression): string => {
  const e = unwrapExpr(ctx.ts, expr)
  if (e.kind === ctx.ts.SyntaxKind.TrueKeyword) return "true"
  if (e.kind === ctx.ts.SyntaxKind.FalseKeyword) return "false"
  if (ctx.ts.isPrefixUnaryExpression(e) && e.operator === ctx.ts.SyntaxKind.ExclamationToken) return `(not ${lowerCellCondExpr(ctx, e.operand)})`
  if (ctx.ts.isBinaryExpression(e) && e.operatorToken.kind === ctx.ts.SyntaxKind.AmpersandAmpersandToken)
    return `(and ${lowerCellCondExpr(ctx, e.left)} ${lowerCellCondExpr(ctx, e.right)})`
  if (ctx.ts.isBinaryExpression(e) && e.operatorToken.kind === ctx.ts.SyntaxKind.BarBarToken) return `(or ${lowerCellCondExpr(ctx, e.left)} ${lowerCellCondExpr(ctx, e.right)})`
  if (
    ctx.ts.isBinaryExpression(e) &&
    (e.operatorToken.kind === ctx.ts.SyntaxKind.ExclamationEqualsEqualsToken || e.operatorToken.kind === ctx.ts.SyntaxKind.ExclamationEqualsToken)
  ) {
    const eqOp = e.operatorToken.kind === ctx.ts.SyntaxKind.ExclamationEqualsEqualsToken ? "===" : "=="
    const key = canonCond(`${e.left.getText(ctx.sf)}${eqOp}${e.right.getText(ctx.sf)}`)
    const existing = ctx.condVars.get(key)
    if (existing !== undefined) return `(not ${existing})`
    const v = fresh(ctx, "cond")
    ctx.lines.push(`(declare-const ${v} Bool) ; ${key.slice(0, 48).replaceAll(/\r?\n/g, " ")}`)
    ctx.condVars.set(key, v)
    return `(not ${v})`
  }
  const key = canonCond(e.getText(ctx.sf))
  const existing = ctx.condVars.get(key)
  if (existing !== undefined) return existing
  const v = fresh(ctx, "cond")
  ctx.lines.push(`(declare-const ${v} Bool) ; ${key.slice(0, 48).replaceAll(/\r?\n/g, " ")}`)
  ctx.condVars.set(key, v)
  return v
}

const lowerExprReset = (ctx: EmitCtx, expr: tsModule.Expression, st: CfgState, decisions: TraceDecision[]): CfgState => {
  const e = unwrapExpr(ctx.ts, expr)
  if (ctx.ts.isBinaryExpression(e) && (e.operatorToken.kind === ctx.ts.SyntaxKind.AmpersandAmpersandToken || e.operatorToken.kind === ctx.ts.SyntaxKind.BarBarToken)) {
    const condSmt = lowerCellCondExpr(ctx, e.left)
    const br = fresh(ctx, "sc")
    ctx.lines.push(`(declare-const ${br} Bool)`, `(assert (= ${br} ${condSmt}))`)
    const isAnd = e.operatorToken.kind === ctx.ts.SyntaxKind.AmpersandAmpersandToken
    const rhsDec: TraceDecision[] = []
    const afterRhs = lowerExprReset(ctx, e.right, st, rhsDec)
    decisions.push({ varName: br, kind: "short-circuit", label: shortText(ctx.sf, e.left), location: locOf(ctx.sf, e), ...(isAnd ? { thenNode: rhsDec } : { elseNode: rhsDec }) })
    const sNext = emitState(ctx, isAnd ? `(ite ${notActive(st)} ${st.s} (ite ${br} ${afterRhs.s} ${st.s}))` : `(ite ${notActive(st)} ${st.s} (ite ${br} ${st.s} ${afterRhs.s}))`)
    return { ...st, s: sNext }
  }
  if (ctx.ts.isConditionalExpression(e)) {
    const condSmt = lowerCellCondExpr(ctx, e.condition)
    const br = fresh(ctx, "tern")
    ctx.lines.push(`(declare-const ${br} Bool)`, `(assert (= ${br} ${condSmt}))`)
    const thenDec: TraceDecision[] = []
    const elseDec: TraceDecision[] = []
    const tSt = lowerExprReset(ctx, e.whenTrue, st, thenDec)
    const fSt = lowerExprReset(ctx, e.whenFalse, st, elseDec)
    decisions.push({ varName: br, kind: "short-circuit", label: shortText(ctx.sf, e.condition), location: locOf(ctx.sf, e), thenNode: thenDec, elseNode: elseDec })
    return { ...st, s: emitState(ctx, `(ite ${notActive(st)} ${st.s} (ite ${br} ${tSt.s} ${fSt.s}))`) }
  }
  const hit = findResetInNode(ctx.ts, ctx.sf, e, ctx.cell)
  if (hit === undefined) return st
  ctx.sawAnyClear = true
  decisions.push({ varName: "", kind: "guard", label: `reset ${hit}`, location: locOf(ctx.sf, e), resetLabel: hit })
  return { ...st, s: emitState(ctx, `(ite ${notActive(st)} ${st.s} 0)`) }
}

const lowerSwitchStmt = (ctx: EmitCtx, stmt: tsModule.SwitchStatement, st: CfgState, decisions: TraceDecision[]): CfgState => {
  const clauses = stmt.caseBlock.clauses
  if (clauses.length > 16) {
    ctx.unsupported = `switch statement with ${clauses.length} clauses at ${locOf(ctx.sf, stmt)} exceeds CFG lowering limit`
    return st
  }
  const swVar = fresh(ctx, "sw")
  const hasDefault = clauses.some((c) => ctx.ts.isDefaultClause(c))
  const minVal = hasDefault ? 0 : -1
  ctx.lines.push(`(declare-const ${swVar} Int)`, `(assert (and (>= ${swVar} ${minVal}) (< ${swVar} ${clauses.length})))`)
  const entryStates: CfgState[] = []
  const caseEntries: { readonly idx: number; readonly label: string; readonly children: TraceDecision[] }[] = []
  for (let i = 0; i < clauses.length; i++) {
    const clause = clauses[i]!
    const label = ctx.ts.isDefaultClause(clause) ? "default" : `case ${shortText(ctx.sf, clause.expression)}`
    const children: TraceDecision[] = []
    let runSt: CfgState = { s: st.s, ex: st.ex, brk: "false" }
    for (let j = i; j < clauses.length; j++) {
      runSt = lowerCellStmts(ctx, clauses[j]!.statements, runSt, children)
      if (ctx.unsupported !== undefined) return st
      if (clauses[j]!.statements.some((s) => ctx.ts.isBreakStatement(s) || ctx.ts.isReturnStatement(s) || ctx.ts.isThrowStatement(s))) break
    }
    entryStates.push(runSt)
    caseEntries.push({ idx: i, label, children })
  }
  decisions.push({ varName: swVar, kind: "switch", label: `switch (${shortText(ctx.sf, stmt.expression)})`, location: locOf(ctx.sf, stmt), cases: caseEntries })
  let sExpr = st.s
  let exExpr = st.ex
  for (let i = clauses.length - 1; i >= 0; i--) {
    const cs = entryStates[i]!
    sExpr = `(ite (= ${swVar} ${i}) ${cs.s} ${sExpr})`
    exExpr = `(ite (= ${swVar} ${i}) ${cs.ex} ${exExpr})`
  }
  return { ...st, s: emitState(ctx, `(ite ${notActive(st)} ${st.s} ${sExpr})`), ex: emitBool(ctx, `(ite ${notActive(st)} ${st.ex} ${exExpr})`) }
}

const lowerTryStmt = (ctx: EmitCtx, stmt: tsModule.TryStatement, st: CfgState, decisions: TraceDecision[]): CfgState => {
  const thr = fresh(ctx, "thr")
  ctx.lines.push(`(declare-const ${thr} Bool) ; exception path at ${locOf(ctx.sf, stmt)}`)
  const tryDec: TraceDecision[] = []
  const catchDec: TraceDecision[] = []
  const finDec: TraceDecision[] = []
  const trySt = lowerCellStmts(ctx, stmt.tryBlock.statements, st, tryDec)
  const catchSt = stmt.catchClause !== undefined ? lowerCellStmts(ctx, stmt.catchClause.block.statements, { ...st, ex: st.ex }, catchDec) : { ...st, ex: emitBool(ctx, "true") }
  decisions.push({ varName: thr, kind: "try", label: `try/catch throw`, location: locOf(ctx.sf, stmt), thenNode: catchDec, elseNode: tryDec })
  let merged: CfgState = {
    s: emitState(ctx, `(ite ${notActive(st)} ${st.s} (ite ${thr} ${catchSt.s} ${trySt.s}))`),
    ex: emitBool(ctx, `(ite ${notActive(st)} ${st.ex} (ite ${thr} ${catchSt.ex} ${trySt.ex}))`),
    ...(st.brk !== undefined ? { brk: emitBool(ctx, `(ite ${notActive(st)} ${st.brk} (ite ${thr} ${catchSt.brk ?? "false"} ${trySt.brk ?? "false"}))`, "brk") } : {}),
  }
  if (stmt.finallyBlock !== undefined) {
    const savedEx = merged.ex
    const savedBrk = merged.brk
    const finSt = lowerCellStmts(ctx, stmt.finallyBlock.statements, { s: merged.s, ex: "false", ...(savedBrk !== undefined ? { brk: "false" } : {}) }, finDec)
    decisions.push(...finDec)
    merged = {
      s: finSt.s,
      ex: emitBool(ctx, `(or ${savedEx} ${finSt.ex})`),
      ...(savedBrk !== undefined ? { brk: emitBool(ctx, `(or ${savedBrk} ${finSt.brk ?? "false"})`, "brk") } : {}),
    }
  }
  return merged
}

const stmtMayExit = (ts: TsModule, stmt: TsStatement): boolean => {
  let found = false
  const walk = (n: TsNode): void => {
    if (found) return
    if (n !== stmt && (ts.isFunctionDeclaration(n) || ts.isFunctionExpression(n) || ts.isArrowFunction(n))) return
    if (ts.isReturnStatement(n) || ts.isThrowStatement(n)) found = true
    else ts.forEachChild(n, walk)
  }
  walk(stmt)
  return found
}

const lowerCellStmt = (ctx: EmitCtx, stmt: TsStatement, st: CfgState, decisions: TraceDecision[]): CfgState => {
  if (ctx.unsupported !== undefined) return st
  const { ts, sf } = ctx
  if (ts.isWithStatement(stmt)) {
    ctx.unsupported = `with-statement at ${locOf(sf, stmt)} cannot be lowered cleanly to SMT2`
    return st
  }
  if (ts.isBlock(stmt)) return lowerCellStmts(ctx, stmt.statements, st, decisions)
  if (ts.isLabeledStatement(stmt)) return lowerCellStmt(ctx, stmt.statement, st, decisions)
  if (ts.isBreakStatement(stmt)) return st.brk !== undefined ? { ...st, brk: emitBool(ctx, "true", "brk") } : st
  if (ts.isIfStatement(stmt)) {
    const condSmt = lowerCellCondExpr(ctx, stmt.expression)
    const br = fresh(ctx, "br")
    ctx.lines.push(`(declare-const ${br} Bool)`, `(assert (= ${br} ${condSmt}))`)
    const thenDec: TraceDecision[] = []
    const elseDec: TraceDecision[] = []
    const thenSt = lowerCellStmts(ctx, toBlockStmts(ts, stmt.thenStatement), st, thenDec)
    const elseSt = stmt.elseStatement !== undefined ? lowerCellStmts(ctx, toBlockStmts(ts, stmt.elseStatement), st, elseDec) : st
    decisions.push({ varName: br, kind: "if", label: `if (${shortText(sf, stmt.expression)})`, location: locOf(sf, stmt), thenNode: thenDec, elseNode: elseDec })
    return {
      s: emitState(ctx, `(ite ${notActive(st)} ${st.s} (ite ${br} ${thenSt.s} ${elseSt.s}))`),
      ex: emitBool(ctx, `(ite ${notActive(st)} ${st.ex} (ite ${br} ${thenSt.ex} ${elseSt.ex}))`),
      ...(st.brk !== undefined ? { brk: emitBool(ctx, `(ite ${notActive(st)} ${st.brk} (ite ${br} ${thenSt.brk ?? "false"} ${elseSt.brk ?? "false"}))`, "brk") } : {}),
    }
  }
  if (ts.isSwitchStatement(stmt)) return lowerSwitchStmt(ctx, stmt, st, decisions)
  if (ts.isTryStatement(stmt)) return lowerTryStmt(ctx, stmt, st, decisions)
  if (isLoopStatement(ts, stmt)) {
    if (findResetInNode(ts, sf, stmt, ctx.cell) !== undefined || hasDynamicStorageResetInNode(ts, sf, stmt, ctx.cell)) {
      ctx.unsupported = `loop containing reset for '${ctx.cell.name}' at ${locOf(sf, stmt)} cannot be lowered cleanly to QF_LIA`
      return st
    }
    if (stmtMayExit(ts, stmt)) {
      const lx = fresh(ctx, "loop_ex")
      ctx.lines.push(`(declare-const ${lx} Bool) ; possible exit in loop at ${locOf(sf, stmt)}`)
      decisions.push({ varName: lx, kind: "loop-exit", label: `loop early exit`, location: locOf(sf, stmt) })
      return { ...st, ex: emitBool(ctx, `(or ${st.ex} ${lx})`) }
    }
    return st
  }
  if (ts.isReturnStatement(stmt) || ts.isThrowStatement(stmt)) {
    const afterExpr = stmt.expression !== undefined ? lowerExprReset(ctx, stmt.expression, st, decisions) : st
    return { ...afterExpr, ex: emitBool(ctx, "true") }
  }
  if (ts.isExpressionStatement(stmt)) return lowerExprReset(ctx, stmt.expression, st, decisions)
  const hit = findResetInNode(ts, sf, stmt, ctx.cell)
  if (hit === undefined) return st
  ctx.sawAnyClear = true
  decisions.push({ varName: "", kind: "guard", label: `reset ${hit}`, location: locOf(sf, stmt), resetLabel: hit })
  return { ...st, s: emitState(ctx, `(ite ${notActive(st)} ${st.s} 0)`) }
}

const lowerCellStmts = (ctx: EmitCtx, stmts: readonly TsStatement[], init: CfgState, decisions: TraceDecision[]): CfgState => {
  let st = init
  for (const stmt of stmts) {
    st = lowerCellStmt(ctx, stmt, st, decisions)
    if (ctx.unsupported !== undefined) return st
  }
  return st
}

/** Emit tenant-key partition constraints derived from actual read/write AST key sites. */
export const emitKeyBinding = (
  lines: string[],
  keySites: readonly TenantKeySite[],
  writeVar: string,
  readVar: string,
  tWrite: string,
  tRead: string
): { hasTenant: boolean; label: string } => {
  if (keySites.length === 0) {
    lines.push(`(assert (= ${writeVar} 0))`, `(assert (= ${readVar} 0))`)
    return { hasTenant: false, label: "shared unkeyed cell" }
  }
  const hasScoped = keySites.some((k) => k.kind === "tenant-scoped")
  const hasShared = keySites.some((k) => k.kind === "shared-static")
  if (hasScoped && !hasShared) {
    lines.push(`(assert (= ${writeVar} ${tWrite}))`, `(assert (= ${readVar} ${tRead}))`)
    return { hasTenant: true, label: keySites[0]!.expr }
  }
  if (hasShared && !hasScoped) {
    lines.push(`(assert (= ${writeVar} 0))`, `(assert (= ${readVar} 0))`)
    return { hasTenant: false, label: keySites[0]!.expr }
  }
  lines.push(`(assert (or (= ${writeVar} ${tWrite}) (= ${writeVar} 0)))`, `(assert (or (= ${readVar} ${tRead}) (= ${readVar} 0)))`)
  return { hasTenant: false, label: "mixed tenant-scoped and shared writes" }
}

/** Lower all boundary function CFGs and tenant-key bindings for `cell` into a real QF_LIA SMT2 query. */
export const buildCellCfgSmt2 = (
  ts: TsModule,
  cell: TenantCellTarget & { readonly keySites: readonly TenantKeySite[] },
  boundaries: readonly BoundaryCfgInput[],
  fallbackSf: TsSourceFile
): SmtBuildResult<CfgSmtMeta> => {
  const lines: string[] = [
    "(set-logic QF_LIA)",
    "(declare-const tenant_a Int)",
    "(declare-const tenant_b Int)",
    "(declare-const secret_a Int)",
    "(declare-const key_write_a Int)",
    "(declare-const key_read_b Int)",
    "(declare-const s_final Int)",
    "(declare-const tenant_b_obs Int)",
    "(assert (> tenant_a 0))",
    "(assert (> tenant_b 0))",
    "(assert (not (= tenant_a tenant_b)))",
    "(assert (> secret_a 0))",
  ]
  const keyInfo = emitKeyBinding(lines, cell.keySites, "key_write_a", "key_read_b", "tenant_a", "tenant_b")
  const boundaryTrees: { readonly name: string; readonly decisions: readonly TraceDecision[] }[] = []
  const endVars: string[] = []
  let sawAnyClear = false
  for (let i = 0; i < boundaries.length; i++) {
    const b = boundaries[i]!
    const ctx: EmitCtx = {
      ts,
      sf: b.statements[0]?.getSourceFile() ?? b.sourceFile ?? fallbackSf,
      cell,
      prefix: `b${i}`,
      lines,
      condVars: new Map(),
      counter: 0,
      sawAnyClear: false,
    }
    const init: CfgState = { s: "secret_a", ex: "false" }
    const dec: TraceDecision[] = []
    const endSt = lowerCellStmts(ctx, b.statements, init, dec)
    if (ctx.unsupported !== undefined) return { kind: "unsupported", reason: ctx.unsupported }
    if (ctx.sawAnyClear) sawAnyClear = true
    endVars.push(endSt.s)
    boundaryTrees.push({ name: b.name, decisions: dec })
  }
  if (endVars.length === 0) lines.push("(assert (= s_final secret_a))")
  else if (endVars.length === 1) lines.push(`(assert (= s_final ${endVars[0]}))`)
  else {
    lines.push("(declare-const boundary_sel Int)", `(assert (and (>= boundary_sel 0) (< boundary_sel ${endVars.length})))`)
    let selExpr = endVars[endVars.length - 1]!
    for (let i = endVars.length - 2; i >= 0; i--) selExpr = `(ite (= boundary_sel ${i}) ${endVars[i]} ${selExpr})`
    lines.push(`(assert (= s_final ${selExpr}))`)
  }
  lines.push("(assert (= tenant_b_obs (ite (= key_write_a key_read_b) s_final 0)))", "; @goal", "(assert (> tenant_b_obs 0))", "(check-sat)", "(get-model)")
  return {
    kind: "ok",
    smt2: lines.join("\n"),
    meta: { sawAnyClear, boundaryNames: boundaries.map((b) => b.name), boundaryTrees, hasTenantKeyBinding: keyInfo.hasTenant, keySiteLabel: keyInfo.label },
  }
}

/** Parse `(define-fun name () Type val)` assignments from a Z3 model string. */
export const parseSmtModelValues = (model: string | undefined): Map<string, string> => {
  const out = new Map<string, string>()
  if (model === undefined) return out
  const re = /\(define-fun\s+([A-Za-z0-9_]+)\s+\(\)\s+(?:Int|Bool)\s+(\(-\s*\d+\)|[^\s()]+)\)/g
  let m: RegExpExecArray | null
  while ((m = re.exec(model)) !== null) {
    const k = m[1]
    const v = m[2]
    if (k !== undefined && v !== undefined) out.set(k, v.replaceAll(/\s+/g, ""))
  }
  return out
}

export const collectTakenSteps = (decisions: readonly TraceDecision[], vals: ReadonlyMap<string, string>, out: string[]): void => {
  for (const d of decisions) {
    if (d.kind === "guard") continue
    const raw = vals.get(d.varName)
    if (d.kind === "if" || d.kind === "short-circuit") {
      if (raw === "true") {
        out.push(`true branch of ${d.label} (${d.location})`)
        if (d.thenNode !== undefined) collectTakenSteps(d.thenNode, vals, out)
      } else if (raw === "false") {
        out.push(`false branch of ${d.label} (${d.location})`)
        if (d.elseNode !== undefined) collectTakenSteps(d.elseNode, vals, out)
      }
    } else if (d.kind === "switch" && raw !== undefined) {
      const idx = raw.startsWith("(-") ? -Number(raw.slice(2, -1)) : Number(raw)
      const hit = d.cases?.find((c) => c.idx === idx)
      out.push(`${d.label} matched ${hit?.label ?? "unmatched default"} (${d.location})`)
      if (hit !== undefined) collectTakenSteps(hit.children, vals, out)
    } else if (d.kind === "try" && raw !== undefined) {
      if (raw === "true") {
        out.push(`exception path of ${d.label} (${d.location})`)
        if (d.thenNode !== undefined) collectTakenSteps(d.thenNode, vals, out)
      } else if (d.elseNode !== undefined) collectTakenSteps(d.elseNode, vals, out)
    } else if (d.kind === "loop-exit" && raw === "true") {
      out.push(`early exit inside loop (${d.location})`)
    }
  }
}

/** Extract concrete 4-step witness from a Z3 `sat` model for a state cell boundary violation. */
export const extractCellModelWitness = (
  model: string | undefined,
  meta: CfgSmtMeta,
  cell: { readonly name: string; readonly kind: string; readonly location: string },
  partial: boolean
): readonly string[] => {
  const vals = parseSmtModelValues(model)
  const selRaw = vals.get("boundary_sel")
  const selIdx = selRaw !== undefined ? Number(selRaw) : 0
  const tree = meta.boundaryTrees[selIdx] ?? meta.boundaryTrees[0]
  const boundaryName = tree?.name ?? "switchTenant"
  const taken: string[] = []
  if (tree !== undefined) collectTakenSteps(tree.decisions, vals, taken)
  const pathDetail = taken.length > 0 ? taken.join("; ") : partial ? "path skips clear" : "no reset call on path"
  return [
    `1. Tenant A: writes secret data into '${cell.name}' (${cell.kind}) at ${cell.location}`,
    `2. Switch A->B: '${boundaryName}()' executes ${pathDetail}`,
    `3. Non-Interference Violation: '${cell.name}' survives with matching key (${meta.keySiteLabel})`,
    `4. Tenant B Observes: Tenant B reads Tenant A data from '${cell.name}'`,
  ]
}
