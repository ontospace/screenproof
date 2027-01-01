// Shared symbolic CFG lowering, Dafny method emitter, and branch counterexample formatter.
import { lineOf, type TsExpression, type TsModule, type TsNode, type TsSourceFile, type TsStatement } from "./ast-utils"

export type CfgEventKind =
  | "auth-check"
  | "db-write"
  | "res-send"
  | "tx-open"
  | "tx-close"
  | "tx-query"
  | "tx-escape"
  | "signal-throw"
  | "catch-swallow"
  | "find-op"
  | "create-op"
  | "upsert-op"
  | "rethrow"

export type CfgBranchRole = "none" | "auth-guard-negated" | "auth-guard-positive"

export interface CfgBranchVar {
  readonly varName: string
  readonly line: number
  readonly condText: string
  readonly role?: CfgBranchRole
}

export interface CfgEvent {
  readonly kind: "event"
  readonly event: CfgEventKind
  readonly line: number
  readonly label: string
}

export interface CfgIf {
  readonly kind: "if"
  readonly branch: CfgBranchVar
  readonly thenBody: readonly CfgStmt[]
  readonly elseBody: readonly CfgStmt[]
}

export interface CfgSwitch {
  readonly kind: "switch"
  readonly cases: readonly { readonly branch: CfgBranchVar; readonly body: readonly CfgStmt[] }[]
  readonly defaultBody: readonly CfgStmt[]
}

export interface CfgTry {
  readonly kind: "try"
  readonly tryBody: readonly CfgStmt[]
  readonly catchBranch: CfgBranchVar
  readonly catchBody: readonly CfgStmt[]
  readonly finallyBody: readonly CfgStmt[]
}

export interface CfgReturn {
  readonly kind: "return"
  readonly line: number
  readonly label: string
}

export interface CfgThrow {
  readonly kind: "throw"
  readonly line: number
  readonly label: string
}

export type CfgStmt = CfgEvent | CfgIf | CfgSwitch | CfgTry | CfgReturn | CfgThrow

export interface CfgLowering {
  readonly stmts: readonly CfgStmt[]
  readonly branches: readonly CfgBranchVar[]
  readonly overBudget: boolean
}

export interface CfgClassifier {
  readonly classifyNode: (ts: TsModule, sf: TsSourceFile, node: TsNode) => readonly CfgEvent[]
  readonly classifyBranchRole?: (ts: TsModule, sf: TsSourceFile, cond: TsExpression) => CfgBranchRole
}

export interface EmitCfgMethodOptions {
  readonly name: string
  readonly lowering: CfgLowering
  readonly extraParams?: readonly string[]
  readonly returns?: readonly string[]
  readonly requires?: readonly string[]
  readonly ensures: readonly string[]
  readonly initStmts?: readonly string[]
  readonly exitVar?: string
  readonly onEvent: (ev: CfgEvent, indent: string, exitVar: string) => string
  readonly onThrow?: (stmt: CfgThrow, indent: string, exitVar: string) => string
  readonly onIf?: (node: CfgIf, emitList: (stmts: readonly CfgStmt[], indent: string) => string, indent: string, exitVar: string) => string
  readonly onTry?: (node: CfgTry, emitList: (stmts: readonly CfgStmt[], indent: string) => string, indent: string, exitVar: string) => string
}

export const DEFAULT_MAX_BRANCHES = 10

const isNestedFn = (ts: TsModule, n: TsNode): boolean => ts.isArrowFunction(n) || ts.isFunctionExpression(n) || ts.isFunctionDeclaration(n) || ts.isMethodDeclaration(n)

const compactText = (sf: TsSourceFile, node: TsNode, maxLen = 64): string => {
  const flat = node.getText(sf).replace(/\s+/g, " ").trim()
  return flat.length <= maxLen ? flat : `${flat.slice(0, maxLen - 3)}...`
}

interface LowerCtx {
  readonly ts: TsModule
  readonly sf: TsSourceFile
  readonly classifier: CfgClassifier
  readonly maxBranches: number
  readonly branches: CfgBranchVar[]
  overBudget: boolean
}

const isOverBranchBudget = (idx: number, maxBranches: number): boolean => {
  //@ ensures \result == (idx >= maxBranches)
  return idx >= maxBranches
}

const canSearchBranches = (overBudget: boolean, branchCount: number, maxBranches: number): boolean => {
  //@ ensures \result == (!overBudget && branchCount <= maxBranches)
  return !overBudget && branchCount <= maxBranches
}

const isValidBranchIndex = (idx: number, branchCount: number): boolean => {
  //@ ensures \result == (idx >= 0 && idx < branchCount)
  return idx >= 0 && idx < branchCount
}

const switchClauseKeyword = (caseIndex: number): string => {
  //@ ensures caseIndex == 0 ==> \result == "if"
  //@ ensures caseIndex != 0 ==> \result == "else if"
  return caseIndex === 0 ? "if" : "else if"
}

const defaultClauseHeader = (caseCount: number): string => {
  //@ ensures caseCount > 0 ==> \result == "else {"
  //@ ensures caseCount <= 0 ==> \result == "{"
  return caseCount > 0 ? "else {" : "{"
}

const allocBranch = (ctx: LowerCtx, line: number, condText: string, role?: CfgBranchRole): CfgBranchVar => {
  const idx = ctx.branches.length
  if (isOverBranchBudget(idx, ctx.maxBranches)) ctx.overBudget = true
  const varName = `b${idx}`
  const b: CfgBranchVar = { varName, line, condText, ...(role !== undefined && role !== "none" ? { role } : {}) }
  ctx.branches.push(b)
  return b
}

const scanExprEvents = (ctx: LowerCtx, root: TsNode): CfgEvent[] => {
  const out: CfgEvent[] = []
  const visit = (n: TsNode): void => {
    if (n !== root && isNestedFn(ctx.ts, n)) return
    const hits = ctx.classifier.classifyNode(ctx.ts, ctx.sf, n)
    if (hits.length > 0) out.push(...hits)
    ctx.ts.forEachChild(n, visit)
  }
  visit(root)
  return out
}

const lowerStmt = (ctx: LowerCtx, stmt: TsStatement): CfgStmt[] => {
  const { ts, sf } = ctx
  if (ts.isBlock(stmt)) return stmt.statements.flatMap((s) => lowerStmt(ctx, s))
  if (ts.isIfStatement(stmt)) {
    const condEvents = scanExprEvents(ctx, stmt.expression)
    const role = ctx.classifier.classifyBranchRole?.(ts, sf, stmt.expression)
    const branch = allocBranch(ctx, lineOf(sf, stmt.expression), compactText(sf, stmt.expression), role)
    const thenBody = lowerStmt(ctx, stmt.thenStatement)
    const elseBody = stmt.elseStatement !== undefined ? lowerStmt(ctx, stmt.elseStatement) : []
    return [...condEvents, { kind: "if", branch, thenBody, elseBody }]
  }
  if (ts.isSwitchStatement(stmt)) {
    const exprEvents = scanExprEvents(ctx, stmt.expression)
    const cases: { branch: CfgBranchVar; body: CfgStmt[] }[] = []
    let defaultBody: CfgStmt[] = []
    for (const clause of stmt.caseBlock.clauses) {
      const body = clause.statements.flatMap((s) => lowerStmt(ctx, s))
      if (ts.isDefaultClause(clause)) defaultBody = body
      else cases.push({ branch: allocBranch(ctx, lineOf(sf, clause), `case ${compactText(sf, clause.expression, 36)}`), body })
    }
    return [...exprEvents, { kind: "switch", cases, defaultBody }]
  }
  if (ts.isTryStatement(stmt)) {
    const tryBody = stmt.tryBlock.statements.flatMap((s) => lowerStmt(ctx, s))
    const catchBody = stmt.catchClause !== undefined ? stmt.catchClause.block.statements.flatMap((s) => lowerStmt(ctx, s)) : []
    const finallyBody = stmt.finallyBlock !== undefined ? stmt.finallyBlock.statements.flatMap((s) => lowerStmt(ctx, s)) : []
    const catchLine = stmt.catchClause !== undefined ? lineOf(sf, stmt.catchClause) : lineOf(sf, stmt)
    const catchBranch = allocBranch(ctx, catchLine, "exception thrown inside try")
    return [{ kind: "try", tryBody, catchBranch, catchBody, finallyBody }]
  }
  if (ts.isReturnStatement(stmt)) {
    const exprEvents = stmt.expression !== undefined ? scanExprEvents(ctx, stmt.expression) : []
    return [...exprEvents, { kind: "return", line: lineOf(sf, stmt), label: "return" }]
  }
  if (ts.isThrowStatement(stmt)) {
    const exprEvents = scanExprEvents(ctx, stmt.expression)
    return [...exprEvents, { kind: "throw", line: lineOf(sf, stmt), label: `throw ${compactText(sf, stmt.expression, 36)}` }]
  }
  if (ts.isBreakStatement(stmt) || ts.isContinueStatement(stmt)) return []
  return scanExprEvents(ctx, stmt)
}

/** Lower a TS block, statement, or expression body into a bounded symbolic CFG IR. */
export const lowerBodyToCfg = (ts: TsModule, sf: TsSourceFile, body: TsNode, classifier: CfgClassifier, maxBranches = DEFAULT_MAX_BRANCHES): CfgLowering => {
  const ctx: LowerCtx = { ts, sf, classifier, maxBranches, branches: [], overBudget: false }
  const stmts = ts.isBlock(body) ? body.statements.flatMap((s) => lowerStmt(ctx, s)) : ts.isStatement(body) ? lowerStmt(ctx, body) : scanExprEvents(ctx, body)
  return { stmts, branches: ctx.branches, overBudget: ctx.overBudget }
}

/** Collect all `CfgEvent` nodes nested anywhere inside a CFG statement sequence. */
export const collectCfgEvents = (stmts: readonly CfgStmt[]): readonly CfgEvent[] => {
  const out: CfgEvent[] = []
  const walk = (list: readonly CfgStmt[]): void => {
    for (const s of list) {
      if (s.kind === "event") out.push(s)
      else if (s.kind === "if") {
        walk(s.thenBody)
        walk(s.elseBody)
      } else if (s.kind === "switch") {
        s.cases.forEach((c) => walk(c.body))
        walk(s.defaultBody)
      } else if (s.kind === "try") {
        walk(s.tryBody)
        walk(s.catchBody)
        walk(s.finallyBody)
      }
    }
  }
  walk(stmts)
  return out
}

const escapeDafnyStr = (s: string): string => s.replace(/\\/g, "\\\\").replace(/"/g, '\\"').replace(/\r?\n/g, " ")
/** Format a JavaScript string array as a Dafny `set<string>` literal. */
export const dafnyStringSet = (items: readonly string[]): string => {
  const unique = [...new Set(items)]
  return unique.length === 0 ? "{}" : `{${unique.map((s) => `"${escapeDafnyStr(s)}"`).join(", ")}}`
}
const indentLines = (text: string, indent: string): string =>
  text
    .split("\n")
    .filter((l) => l.length > 0)
    .map((l) => `${indent}${l}`)
    .join("\n")

const emitDefaultTry = (node: CfgTry, emitList: (s: readonly CfgStmt[], ind: string) => string, indent: string, exitVar: string): string => {
  const lines: string[] =
    node.catchBody.length > 0
      ? [`${indent}if ${node.catchBranch.varName} {`, emitList(node.catchBody, `${indent}  `), `${indent}} else {`, emitList(node.tryBody, `${indent}  `), `${indent}}`]
      : [emitList(node.tryBody, indent)]
  if (node.finallyBody.length > 0) {
    const saved = `saved_${node.catchBranch.varName}`
    lines.push(`${indent}var ${saved}: bool := ${exitVar};`, `${indent}${exitVar} := false;`, emitList(node.finallyBody, indent), `${indent}${exitVar} := ${saved} || ${exitVar};`)
  }
  return lines.filter((l) => l.length > 0).join("\n")
}

const emitSwitch = (node: CfgSwitch, emitList: (s: readonly CfgStmt[], ind: string) => string, indent: string): string => {
  const lines: string[] = []
  node.cases.forEach((c, idx) => {
    lines.push(`${indent}${switchClauseKeyword(idx)} ${c.branch.varName} {`)
    lines.push(emitList(c.body, `${indent}  `))
    lines.push(`${indent}}`)
  })
  if (node.defaultBody.length > 0) {
    lines.push(`${indent}${defaultClauseHeader(node.cases.length)}`)
    lines.push(emitList(node.defaultBody, `${indent}  `))
    lines.push(`${indent}}`)
  }
  return lines.filter((l) => l.length > 0).join("\n")
}

/** Emit a Dafny method whose body executes the lowered symbolic CFG over boolean branch inputs. */
export const emitCfgMethod = (opts: EmitCfgMethodOptions): string => {
  const exitVar = opts.exitVar ?? "exited"
  const branchParams = opts.lowering.branches.map((b) => `${b.varName}: bool`)
  const params = [...branchParams, ...(opts.extraParams ?? [])].join(", ")
  const returnsClause = opts.returns !== undefined && opts.returns.length > 0 ? ` returns (${opts.returns.join(", ")})` : ""
  const reqLines = (opts.requires ?? []).map((r) => `    requires ${r}`)
  const ensLines = opts.ensures.map((e) => `    ensures ${e}`)

  const emitList = (stmts: readonly CfgStmt[], indent: string): string => {
    const out: string[] = []
    for (const s of stmts) {
      if (s.kind === "event") {
        const snippet = opts.onEvent(s, indent, exitVar)
        if (snippet.length > 0) out.push(snippet)
      } else if (s.kind === "return") {
        out.push(`${indent}${exitVar} := true;`)
      } else if (s.kind === "throw") {
        out.push(opts.onThrow !== undefined ? opts.onThrow(s, indent, exitVar) : `${indent}${exitVar} := true;`)
      } else if (s.kind === "if") {
        if (opts.onIf !== undefined) out.push(opts.onIf(s, emitList, indent, exitVar))
        else {
          out.push(`${indent}if ${s.branch.varName} {`, emitList(s.thenBody, `${indent}  `))
          if (s.elseBody.length > 0) out.push(`${indent}} else {`, emitList(s.elseBody, `${indent}  `))
          out.push(`${indent}}`)
        }
      } else if (s.kind === "switch") out.push(emitSwitch(s, emitList, indent))
      else if (s.kind === "try") out.push(opts.onTry !== undefined ? opts.onTry(s, emitList, indent, exitVar) : emitDefaultTry(s, emitList, indent, exitVar))
    }
    return out.filter((l) => l.length > 0).join("\n")
  }

  const initLines = [`    var ${exitVar}: bool := false;`, ...(opts.initStmts ?? []).map((l) => indentLines(l, "    "))]
  const body = emitList(opts.lowering.stmts, "    ")
  return [`  method ${opts.name}(${params})${returnsClause}`, ...reqLines, ...ensLines, "  {", ...initLines, body, "  }"].filter((l) => l.length > 0).join("\n")
}

/** Parse branch boolean assignments from Bayleaf output (named `b0 = true` or `v_0__0 = true`). */
export const parseBranchBindings = (raw: string | undefined, branches: readonly CfgBranchVar[]): ReadonlyMap<string, boolean> => {
  const out = new Map<string, boolean>()
  if (raw === undefined || branches.length === 0) return out
  for (const m of raw.matchAll(/\b(b\d+)\s*=\s*(true|false)\b/g)) {
    if (m[1] !== undefined) out.set(m[1], m[2] === "true")
  }
  for (const m of raw.matchAll(/\bv_(\d+)__0\s*=\s*(true|false)\b/g)) {
    const idx = Number(m[1])
    if (!isValidBranchIndex(idx, branches.length)) continue
    const branch = branches[idx]
    if (branch !== undefined && !out.has(branch.varName)) out.set(branch.varName, m[2] === "true")
  }
  return out
}

/** Search lowered CFG branch assignments (bounded to 10 bools) to recover a failing path witness. */
export const findFailingBranchAssignment = (lowering: CfgLowering, isFailing: (env: ReadonlyMap<string, boolean>) => boolean): ReadonlyMap<string, boolean> | undefined => {
  const n = lowering.branches.length
  if (!canSearchBranches(lowering.overBudget, n, DEFAULT_MAX_BRANCHES)) return undefined
  const total = 1 << n
  const env = new Map<string, boolean>()
  for (let mask = 0; mask < total; mask += 1) {
    env.clear()
    for (let i = 0; i < n; i += 1) env.set(lowering.branches[i]!.varName, ((mask >> i) & 1) === 1)
    if (isFailing(env)) return new Map(env)
  }
  return undefined
}

/** Translate solver branch bindings into a clean English source-line counterexample path. */
export const formatBranchCounterexample = (lowering: CfgLowering, solverRaw: string | undefined, outcomeSummary: string, fallbackEnv?: ReadonlyMap<string, boolean>): string => {
  const parsed = parseBranchBindings(solverRaw, lowering.branches)
  const bindings = parsed.size > 0 ? parsed : (fallbackEnv ?? parsed)
  const steps: string[] = []
  for (const b of lowering.branches) {
    const val = bindings.get(b.varName)
    if (val === undefined) continue
    steps.push(`${b.condText} at line ${b.line} is ${val ? "true" : "false"}`)
  }
  return steps.length === 0 ? outcomeSummary : `when ${steps.join(" and ")} -> ${outcomeSummary}`
}
