// Double-response control-flow analysis and CFG simulation helpers for HTTP route handlers.
import { lineOf, unwrapExpr, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "../../verify/ast-utils"
import {
  DEFAULT_MAX_BRANCHES,
  findFailingBranchAssignment,
  formatBranchCounterexample,
  type CfgBranchVar,
  type CfgEvent,
  type CfgLowering,
  type CfgStmt,
} from "../../verify/symbolic-cfg"

export interface DoubleResponseResult {
  readonly safe: boolean
  readonly line: number
  readonly cfg: CfgLowering
  readonly message: string
  readonly counterexample?: string
}

const RESP_SEND_METHODS = new Set(["send", "json", "end", "redirect", "sendStatus", "sendFile"])
const HONO_RESP_METHODS = new Set(["json", "text", "html", "redirect", "body"])
const RES_CHAIN_METHODS = new Set(["status", "set", "setHeader", "type", "header", "cookie", "clearCookie", "append", "vary", "links", "location", "attachment"])

const all = (xs: readonly boolean[]): boolean => xs.every(Boolean)
const any = (xs: readonly boolean[]): boolean => xs.some(Boolean)

/** Return true when a node is an arrow function or function expression handler. */
export const isHandlerFn = (ts: TsModule, node: TsNode): node is import("typescript").ArrowFunction | import("typescript").FunctionExpression =>
  any([ts.isArrowFunction(node), ts.isFunctionExpression(node)])

const isRespReceiver = (ts: TsModule, expr: TsExpression, method: string): boolean => {
  const e = unwrapExpr(ts, expr)
  if (ts.isIdentifier(e)) return (e.text === "res" && RESP_SEND_METHODS.has(method)) || (e.text === "c" && HONO_RESP_METHODS.has(method))
  if (ts.isCallExpression(e) && ts.isPropertyAccessExpression(e.expression) && RES_CHAIN_METHODS.has(e.expression.name.text)) {
    return RESP_SEND_METHODS.has(method) && isRespReceiver(ts, e.expression.expression, "send")
  }
  return false
}

const isResSendCall = (ts: TsModule, raw: TsExpression): boolean => {
  const e = unwrapExpr(ts, raw)
  if (!ts.isCallExpression(e) || !ts.isPropertyAccessExpression(e.expression)) return false
  return isRespReceiver(ts, e.expression.expression, e.expression.name.text)
}

const exprContainsResSend = (ts: TsModule, node: TsNode): boolean => {
  let found = false
  const visit = (n: TsNode): void => {
    if (any([found, isHandlerFn(ts, n)])) return
    if (all([ts.isCallExpression(n), isResSendCall(ts, n as TsExpression)])) {
      found = true
      return
    }
    ts.forEachChild(n, visit)
  }
  visit(node)
  return found
}

interface FlowState {
  readonly sent: "none" | "maybe" | "definitely"
  readonly exited: boolean
  readonly doubleLine?: number
}

const NONE_FLOW: FlowState = { sent: "none", exited: false }
const withLine = (line: number | undefined): { readonly doubleLine?: number } => (line !== undefined ? { doubleLine: line } : {})
const firstLine = (a: FlowState, b: FlowState): number | undefined => (a.doubleLine !== undefined ? a.doubleLine : b.doubleLine)

const combineSeq = (a: FlowState, b: FlowState): FlowState => {
  if (a.exited) return a
  const sent = b.sent === "none" ? a.sent : b.sent
  return { sent, exited: b.exited, ...withLine(firstLine(a, b)) }
}

const mergeBothLive = (a: FlowState, b: FlowState): FlowState => {
  const sent = all([a.sent === "none", b.sent === "none"]) ? "none" : "maybe"
  return { sent, exited: false, ...withLine(firstLine(a, b)) }
}

const mergeBranches = (a: FlowState, b: FlowState): FlowState => {
  const dl = withLine(firstLine(a, b))
  if (all([a.exited, b.exited])) return { sent: "none", exited: true, ...dl }
  if (a.exited) return { sent: b.sent, exited: false, ...dl }
  return b.exited ? { sent: a.sent, exited: false, ...dl } : mergeBothLive(a, b)
}

const nextDoubleLine = (sf: TsSourceFile, stmt: import("typescript").Statement, prior: FlowState): number | undefined => {
  if (prior.doubleLine !== undefined) return prior.doubleLine
  return prior.sent !== "none" ? lineOf(sf, stmt.getStart(sf)) : undefined
}

const checkSimpleStmt = (ts: TsModule, sf: TsSourceFile, stmt: import("typescript").Statement, prior: FlowState): FlowState => {
  if (any([ts.isReturnStatement(stmt), ts.isThrowStatement(stmt)])) return { ...prior, exited: true }
  const isSend = all([ts.isExpressionStatement(stmt), ts.isExpressionStatement(stmt) && exprContainsResSend(ts, stmt.expression)])
  if (!isSend) return prior
  return { sent: "definitely", exited: false, ...withLine(nextDoubleLine(sf, stmt, prior)) }
}

const analyzeIfStmt = (ts: TsModule, sf: TsSourceFile, stmt: import("typescript").IfStatement, prior: FlowState): FlowState => {
  const thenRes = analyzeStmt(ts, sf, stmt.thenStatement, prior)
  const elseRes = stmt.elseStatement !== undefined ? analyzeStmt(ts, sf, stmt.elseStatement, prior) : prior
  return mergeBranches(thenRes, elseRes)
}

const analyzeTryStmt = (ts: TsModule, sf: TsSourceFile, stmt: import("typescript").TryStatement, prior: FlowState): FlowState => {
  const tryRes = analyzeStmts(ts, sf, stmt.tryBlock.statements, prior)
  const merged = stmt.catchClause !== undefined ? mergeBranches(tryRes, analyzeStmts(ts, sf, stmt.catchClause.block.statements, prior)) : tryRes
  if (stmt.finallyBlock === undefined) return merged
  const finRes = analyzeStmts(ts, sf, stmt.finallyBlock.statements, { sent: merged.sent, exited: false, ...withLine(merged.doubleLine) })
  return { sent: finRes.sent, exited: merged.exited || finRes.exited, ...withLine(firstLine(merged, finRes)) }
}

const analyzeStmt = (ts: TsModule, sf: TsSourceFile, stmt: import("typescript").Statement, prior: FlowState): FlowState => {
  if (prior.exited) return prior
  if (ts.isBlock(stmt)) return analyzeStmts(ts, sf, stmt.statements, prior)
  if (ts.isTryStatement(stmt)) return analyzeTryStmt(ts, sf, stmt, prior)
  return ts.isIfStatement(stmt) ? analyzeIfStmt(ts, sf, stmt, prior) : checkSimpleStmt(ts, sf, stmt, prior)
}

const analyzeStmts = (ts: TsModule, sf: TsSourceFile, stmts: readonly import("typescript").Statement[], start: FlowState): FlowState => {
  let state = start
  for (const stmt of stmts) state = combineSeq(state, analyzeStmt(ts, sf, stmt, state))
  return state
}

const countResSends = (ts: TsModule, body: TsNode): number => {
  let n = 0
  const visit = (cur: TsNode): void => {
    if (isHandlerFn(ts, cur)) return
    if (all([ts.isCallExpression(cur), isResSendCall(ts, cur as TsExpression)])) n += 1
    ts.forEachChild(cur, visit)
  }
  visit(body)
  return n
}

const isLoopStmt = (ts: TsModule, s: import("typescript").Statement): s is import("typescript").IterationStatement =>
  ts.isForStatement(s) || ts.isForOfStatement(s) || ts.isForInStatement(s) || ts.isWhileStatement(s) || ts.isDoStatement(s)

const compactCond = (sf: TsSourceFile, node: TsNode): string => {
  const flat = node.getText(sf).replace(/\s+/g, " ").trim()
  return flat.length <= 64 ? flat : `${flat.slice(0, 61)}...`
}

const lowerHttpRespCfg = (ts: TsModule, sf: TsSourceFile, body: import("typescript").Block): CfgLowering => {
  const branches: CfgBranchVar[] = []
  let overBudget = false
  const alloc = (line: number, condText: string): CfgBranchVar => {
    const idx = branches.length
    if (idx >= DEFAULT_MAX_BRANCHES) overBudget = true
    const b: CfgBranchVar = { varName: `b${idx}`, line, condText }
    branches.push(b)
    return b
  }
  const scanEvents = (root: TsNode): CfgEvent[] => {
    const out: CfgEvent[] = []
    const visit = (n: TsNode): void => {
      if (n !== root && isHandlerFn(ts, n)) return
      if (ts.isCallExpression(n) && isResSendCall(ts, n)) {
        out.push({ kind: "event", event: "res-send", line: lineOf(sf, n), label: n.expression.getText(sf).replace(/\s+/g, " ") })
      }
      ts.forEachChild(n, visit)
    }
    visit(root)
    return out
  }
  const lowerStmt = (stmt: import("typescript").Statement): CfgStmt[] => {
    if (ts.isBlock(stmt)) return stmt.statements.flatMap(lowerStmt)
    if (ts.isIfStatement(stmt)) {
      const branch = alloc(lineOf(sf, stmt.expression), compactCond(sf, stmt.expression))
      return [
        ...scanEvents(stmt.expression),
        { kind: "if", branch, thenBody: lowerStmt(stmt.thenStatement), elseBody: stmt.elseStatement !== undefined ? lowerStmt(stmt.elseStatement) : [] },
      ]
    }
    if (isLoopStmt(ts, stmt)) {
      const branch = alloc(lineOf(sf, stmt), "loop enters")
      return [{ kind: "if", branch, thenBody: lowerStmt(stmt.statement), elseBody: [] }]
    }
    if (ts.isSwitchStatement(stmt)) {
      const cases: { branch: CfgBranchVar; body: CfgStmt[] }[] = []
      let defaultBody: CfgStmt[] = []
      for (const clause of stmt.caseBlock.clauses) {
        const cBody = clause.statements.flatMap(lowerStmt)
        if (ts.isDefaultClause(clause)) defaultBody = cBody
        else cases.push({ branch: alloc(lineOf(sf, clause), `case ${compactCond(sf, clause.expression)}`), body: cBody })
      }
      return [...scanEvents(stmt.expression), { kind: "switch", cases, defaultBody }]
    }
    if (ts.isTryStatement(stmt)) {
      const tryBody = stmt.tryBlock.statements.flatMap(lowerStmt)
      const catchBody = stmt.catchClause !== undefined ? stmt.catchClause.block.statements.flatMap(lowerStmt) : []
      const finallyBody = stmt.finallyBlock !== undefined ? stmt.finallyBlock.statements.flatMap(lowerStmt) : []
      const catchBranch = alloc(stmt.catchClause !== undefined ? lineOf(sf, stmt.catchClause) : lineOf(sf, stmt), "exception thrown inside try")
      return [{ kind: "try", tryBody, catchBranch, catchBody, finallyBody }]
    }
    if (ts.isReturnStatement(stmt)) return [...(stmt.expression !== undefined ? scanEvents(stmt.expression) : []), { kind: "return", line: lineOf(sf, stmt), label: "return" }]
    if (ts.isThrowStatement(stmt)) return [...scanEvents(stmt.expression), { kind: "throw", line: lineOf(sf, stmt), label: "throw" }]
    if (ts.isBreakStatement(stmt) || ts.isContinueStatement(stmt)) return []
    return scanEvents(stmt)
  }
  return { stmts: body.statements.flatMap(lowerStmt), branches, overBudget }
}

const simulateDoubleResp = (stmts: readonly CfgStmt[], env: ReadonlyMap<string, boolean>): number | undefined => {
  let sent = 0
  let exited = false
  let secondLine: number | undefined
  const run = (list: readonly CfgStmt[]): void => {
    for (const s of list) {
      if (s.kind === "event") {
        if (exited || s.event !== "res-send") continue
        sent += 1
        if (sent > 1 && secondLine === undefined) secondLine = s.line
      } else if (s.kind === "return" || s.kind === "throw") {
        exited = true
      } else if (s.kind === "if") {
        if (exited) continue
        run(env.get(s.branch.varName) === true ? s.thenBody : s.elseBody)
      } else if (s.kind === "switch") {
        if (exited) continue
        const hit = s.cases.find((c) => env.get(c.branch.varName) === true)
        run(hit !== undefined ? hit.body : s.defaultBody)
      } else if (s.kind === "try") {
        if (exited) continue
        if (env.get(s.catchBranch.varName) === true && s.catchBody.length > 0) run(s.catchBody)
        else run(s.tryBody)
        if (s.finallyBody.length > 0) {
          const saved = exited
          exited = false
          run(s.finallyBody)
          exited = saved || exited
        }
      }
    }
  }
  run(stmts)
  return secondLine
}

/** Check a route handler body for paths that send more than one HTTP response. */
export const analyzeDoubleResponse = (ts: TsModule, sf: TsSourceFile, symbol: string, body: import("typescript").Block): DoubleResponseResult | undefined => {
  if (countResSends(ts, body) < 2) return undefined
  const cfg = lowerHttpRespCfg(ts, sf, body)
  const failingEnv = findFailingBranchAssignment(cfg, (env) => simulateDoubleResp(cfg.stmts, env) !== undefined)
  const res = analyzeStmts(ts, sf, body.statements, NONE_FLOW)
  const isUnsafe = cfg.overBudget ? res.doubleLine !== undefined : failingEnv !== undefined
  if (isUnsafe) {
    const line = (failingEnv !== undefined ? simulateDoubleResp(cfg.stmts, failingEnv) : undefined) ?? res.doubleLine ?? lineOf(sf, body.getStart(sf))
    const summary = `response is sent a second time at line ${line} without returning`
    return {
      line,
      safe: false,
      cfg,
      message: `Handler "${symbol}" may invoke a response-terminating write twice on the same execution path (missing return?).`,
      counterexample: formatBranchCounterexample(cfg, undefined, summary, failingEnv),
    }
  }
  return {
    line: lineOf(sf, body.getStart(sf)),
    safe: true,
    cfg,
    message: `Handler "${symbol}" terminates after sending each response.`,
  }
}
