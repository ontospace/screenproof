// Boundary-function epoch and tenant variable lowering into QF_LIA SMT2 for tenant-purge async verification.
import type * as tsModule from "../../../lang/ts"
import { incrementDeltaOf, isLoopStatement, unwrapExpr, type BoundaryVarFacts } from "./tenant-purge-paths"

type TsModule = typeof tsModule
type TsNode = tsModule.Node
type TsSourceFile = tsModule.SourceFile
type TsStatement = tsModule.Statement

const toBlockStmts = (ts: TsModule, s: TsStatement): readonly TsStatement[] => (ts.isBlock(s) ? s.statements : [s])

interface BVarState {
  readonly v: string
  readonly ex: string
  readonly brk?: string
}
const isNestedFn = (ts: TsModule, n: TsNode): boolean => ts.isFunctionDeclaration(n) || ts.isFunctionExpression(n) || ts.isArrowFunction(n) || ts.isMethodDeclaration(n)

const lowerBoundaryCond = (ts: TsModule, sf: TsSourceFile, expr: tsModule.Expression, condVars: Map<string, string>, lines: string[], fresh: (t: string) => string): string => {
  const e = unwrapExpr(ts, expr)
  if (e.kind === ts.SyntaxKind.TrueKeyword) return "true"
  if (e.kind === ts.SyntaxKind.FalseKeyword) return "false"
  if (ts.isPrefixUnaryExpression(e) && e.operator === ts.SyntaxKind.ExclamationToken) return `(not ${lowerBoundaryCond(ts, sf, e.operand, condVars, lines, fresh)})`
  if (ts.isBinaryExpression(e) && e.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken)
    return `(and ${lowerBoundaryCond(ts, sf, e.left, condVars, lines, fresh)} ${lowerBoundaryCond(ts, sf, e.right, condVars, lines, fresh)})`
  if (ts.isBinaryExpression(e) && e.operatorToken.kind === ts.SyntaxKind.BarBarToken)
    return `(or ${lowerBoundaryCond(ts, sf, e.left, condVars, lines, fresh)} ${lowerBoundaryCond(ts, sf, e.right, condVars, lines, fresh)})`
  const neg = ts.isBinaryExpression(e) && (e.operatorToken.kind === ts.SyntaxKind.ExclamationEqualsEqualsToken || e.operatorToken.kind === ts.SyntaxKind.ExclamationEqualsToken)
  const key = (neg ? `${e.left.getText(sf)}===${e.right.getText(sf)}` : e.getText(sf)).replaceAll(/\s+/g, "")
  let v = condVars.get(key)
  if (v === undefined) {
    v = fresh("bc")
    condVars.set(key, v)
    lines.push(`(declare-const ${v} Bool)`)
  }
  return neg ? `(not ${v})` : v
}

const lowerBoundaryExprUpd = (ts: TsModule, n: TsNode, target: string, mode: "epoch" | "tenant", st: BVarState, emitV: (expr: string) => string): BVarState => {
  const inactive = st.brk !== undefined ? `(or ${st.ex} ${st.brk})` : st.ex
  let cur = st
  const walk = (x: TsNode): void => {
    if (isNestedFn(ts, x)) return
    if (mode === "epoch") {
      const delta = incrementDeltaOf(ts, x, target)
      if (delta !== undefined) {
        cur = { ...cur, v: emitV(`(ite ${inactive} ${cur.v} (+ ${cur.v} ${delta}))`) }
        return
      }
      if (ts.isBinaryExpression(x) && ts.isIdentifier(x.left) && x.left.text === target && x.operatorToken.kind === ts.SyntaxKind.EqualsToken) {
        cur = { ...cur, v: emitV(`(ite ${inactive} ${cur.v} epoch_start)`) }
        return
      }
    } else if (ts.isBinaryExpression(x) && ts.isIdentifier(x.left) && x.left.text === target && x.operatorToken.kind === ts.SyntaxKind.EqualsToken) {
      cur = { ...cur, v: emitV(`(ite ${inactive} ${cur.v} tenant_alt)`) }
      return
    }
    ts.forEachChild(x, walk)
  }
  walk(n)
  return cur
}

const lowerBoundaryVarStmts = (
  ts: TsModule,
  sf: TsSourceFile,
  stmts: readonly TsStatement[],
  init: BVarState,
  target: string,
  mode: "epoch" | "tenant",
  condVars: Map<string, string>,
  lines: string[],
  fresh: (t: string) => string
): BVarState => {
  const emitV = (expr: string): string => {
    const v = fresh("bv")
    lines.push(`(declare-const ${v} Int)`, `(assert (= ${v} ${expr}))`)
    return v
  }
  const emitB = (expr: string): string => {
    const v = fresh("be")
    lines.push(`(declare-const ${v} Bool)`, `(assert (= ${v} ${expr}))`)
    return v
  }
  let st = init
  for (const s of stmts) {
    const inact = st.brk !== undefined ? `(or ${st.ex} ${st.brk})` : st.ex
    if (ts.isBlock(s)) st = lowerBoundaryVarStmts(ts, sf, s.statements, st, target, mode, condVars, lines, fresh)
    else if (ts.isBreakStatement(s)) st = st.brk !== undefined ? { ...st, brk: emitB("true") } : st
    else if (ts.isIfStatement(s)) {
      const br = emitB(lowerBoundaryCond(ts, sf, s.expression, condVars, lines, fresh))
      const tSt = lowerBoundaryVarStmts(ts, sf, toBlockStmts(ts, s.thenStatement), st, target, mode, condVars, lines, fresh)
      const fSt = s.elseStatement !== undefined ? lowerBoundaryVarStmts(ts, sf, toBlockStmts(ts, s.elseStatement), st, target, mode, condVars, lines, fresh) : st
      st = {
        v: emitV(`(ite ${inact} ${st.v} (ite ${br} ${tSt.v} ${fSt.v}))`),
        ex: emitB(`(ite ${inact} ${st.ex} (ite ${br} ${tSt.ex} ${fSt.ex}))`),
        ...(st.brk !== undefined ? { brk: emitB(`(ite ${inact} ${st.brk} (ite ${br} ${tSt.brk ?? "false"} ${fSt.brk ?? "false"}))`) } : {}),
      }
    } else if (ts.isSwitchStatement(s)) {
      const cls = s.caseBlock.clauses
      const sw = fresh("bsw")
      lines.push(`(declare-const ${sw} Int)`, `(assert (and (>= ${sw} ${cls.some((c) => ts.isDefaultClause(c)) ? 0 : -1}) (< ${sw} ${cls.length})))`)
      const entries = cls.map((_, i) => {
        let cs: BVarState = { v: st.v, ex: st.ex, brk: "false" }
        for (let j = i; j < cls.length; j++) {
          cs = lowerBoundaryVarStmts(ts, sf, cls[j]!.statements, cs, target, mode, condVars, lines, fresh)
          if (cls[j]!.statements.some((x) => ts.isBreakStatement(x) || ts.isReturnStatement(x) || ts.isThrowStatement(x))) break
        }
        return cs
      })
      let [ve, ee] = [st.v, st.ex]
      for (let i = cls.length - 1; i >= 0; i--) {
        ve = `(ite (= ${sw} ${i}) ${entries[i]!.v} ${ve})`
        ee = `(ite (= ${sw} ${i}) ${entries[i]!.ex} ${ee})`
      }
      st = { ...st, v: emitV(`(ite ${inact} ${st.v} ${ve})`), ex: emitB(`(ite ${inact} ${st.ex} ${ee})`) }
    } else if (ts.isTryStatement(s)) {
      const thr = fresh("bthr")
      lines.push(`(declare-const ${thr} Bool)`)
      const tSt = lowerBoundaryVarStmts(ts, sf, s.tryBlock.statements, st, target, mode, condVars, lines, fresh)
      const cSt =
        s.catchClause !== undefined ? lowerBoundaryVarStmts(ts, sf, s.catchClause.block.statements, st, target, mode, condVars, lines, fresh) : { ...st, ex: emitB("true") }
      let m: BVarState = { v: emitV(`(ite ${inact} ${st.v} (ite ${thr} ${cSt.v} ${tSt.v}))`), ex: emitB(`(ite ${inact} ${st.ex} (ite ${thr} ${cSt.ex} ${tSt.ex}))`) }
      if (s.finallyBlock !== undefined) {
        const fin = lowerBoundaryVarStmts(ts, sf, s.finallyBlock.statements, { v: m.v, ex: "false" }, target, mode, condVars, lines, fresh)
        m = { v: fin.v, ex: emitB(`(or ${m.ex} ${fin.ex})`) }
      }
      st = m
    } else if (isLoopStatement(ts, s)) {
      let mayExit = false
      const chk = (n: TsNode): void => {
        if (mayExit || (n !== s && isNestedFn(ts, n))) return
        if (ts.isReturnStatement(n) || ts.isThrowStatement(n)) mayExit = true
        else ts.forEachChild(n, chk)
      }
      chk(s)
      if (mayExit) {
        const lx = fresh("blx")
        lines.push(`(declare-const ${lx} Bool)`)
        st = { ...st, ex: emitB(`(or ${st.ex} ${lx})`) }
      }
    } else if (ts.isReturnStatement(s) || ts.isThrowStatement(s)) {
      const next = s.expression !== undefined ? lowerBoundaryExprUpd(ts, s.expression, target, mode, st, emitV) : st
      st = { ...next, ex: emitB("true") }
    } else {
      st = lowerBoundaryExprUpd(ts, s, target, mode, st, emitV)
    }
  }
  return st
}

/** Constrain `epoch_now`/`tenant_now` to the value each boundary function leaves in `target` after lowering its CFG. */
export const emitBoundaryVarConstraint = (
  ts: TsModule,
  sf: TsSourceFile,
  bf: BoundaryVarFacts,
  target: string,
  mode: "epoch" | "tenant",
  lines: string[],
  prefix: string
): void => {
  const initVal = mode === "epoch" ? "epoch_start" : "tenant_start"
  const outVal = mode === "epoch" ? "epoch_now" : "tenant_now"
  const bs = bf.boundaries ?? []
  if (bs.length === 0) {
    const unchanged = mode === "epoch" ? !bf.incremented.has(target) : !bf.assigned.has(target)
    lines.push(unchanged ? `(assert (= ${outVal} ${initVal}))` : mode === "epoch" ? `(assert (> ${outVal} ${initVal}))` : `(assert (not (= ${initVal} ${outVal})))`)
    return
  }
  if (mode === "tenant") lines.push("(declare-const tenant_alt Int)", "(assert (> tenant_alt 0))", "(assert (not (= tenant_alt tenant_start)))")
  let ctr = 0
  const fresh = (t: string): string => `${prefix}_${t}_${ctr++}`
  const ends = bs.map((b) => lowerBoundaryVarStmts(ts, b.sourceFile ?? sf, b.statements, { v: initVal, ex: "false" }, target, mode, new Map(), lines, fresh).v)
  if (ends.length === 1) lines.push(`(assert (= ${outVal} ${ends[0]}))`)
  else {
    const sel = fresh("sel")
    lines.push(`(declare-const ${sel} Int)`, `(assert (and (>= ${sel} 0) (< ${sel} ${ends.length})))`)
    let expr = ends[ends.length - 1]!
    for (let i = ends.length - 2; i >= 0; i--) expr = `(ite (= ${sel} ${i}) ${ends[i]} ${expr})`
    lines.push(`(assert (= ${outVal} ${expr}))`)
  }
}
