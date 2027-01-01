// Symbolic CFG lowering and 2-delivery Bayleaf method emitter for webhook idempotency verification.
import { lineOf, unwrapExpr, type TsExpression, type TsModule, type TsNode, type TsSourceFile, type TsStatement } from "../../verify/ast-utils"

export type WebhookCfgEventKind = "idem-check" | "idem-record" | "side-effect" | "early-return"

export interface WebhookCfgBranch {
  readonly varName: string
  readonly line: number
  readonly condText: string
  readonly seenVar?: string
  readonly negated?: boolean
}

export interface WebhookCfgEvent {
  readonly kind: "event"
  readonly event: WebhookCfgEventKind
  readonly line: number
  readonly label: string
  readonly varName?: string
  readonly atomic?: boolean
}

export interface WebhookCfgIf {
  readonly kind: "if"
  readonly branch: WebhookCfgBranch
  readonly thenBody: readonly WebhookCfgStmt[]
  readonly elseBody: readonly WebhookCfgStmt[]
}

export interface WebhookCfgTry {
  readonly kind: "try"
  readonly tryBody: readonly WebhookCfgStmt[]
  readonly catchBranch: WebhookCfgBranch
  readonly catchBody: readonly WebhookCfgStmt[]
  readonly finallyBody: readonly WebhookCfgStmt[]
}

export type WebhookCfgStmt = WebhookCfgEvent | WebhookCfgIf | WebhookCfgTry

export interface WebhookCfgLowering {
  readonly stmts: readonly WebhookCfgStmt[]
  readonly branches: readonly WebhookCfgBranch[]
  readonly overBudget: boolean
}

const MAX_BRANCHES = 10
const IDEM_STORE_RE =
  /\bidempotenc|\bprocessed_?events?\b|\bprocessed_?jobs?\b|\bwebhook_?events?\b|\bevent_?logs?\b|\bseen_?events?\b|\balready_?processed\b|\bdedup|\bstripeEventId\b/i
const ATOMIC_IDEM_RE = /\bON\s+CONFLICT\b|onConflictDoNothing|skipDuplicates\s*:\s*true/i
const IDEM_LOOKUP_METHOD_RE = /^(?:findUnique|findFirst|exists|get|has)$/
const IDEM_RECORD_METHOD_RE = /^(?:create|upsert|insert|set|add|save)$/
export const WRITE_SQL_RE = /\b(?:UPDATE\s+[\w."]+\s+SET|INSERT\s+INTO|DELETE\s+FROM)\b/i
export const MUTATION_METHODS = new Set([
  "create",
  "createMany",
  "update",
  "updateMany",
  "upsert",
  "delete",
  "deleteMany",
  "insert",
  "save",
  "charge",
  "refund",
  "grantCredits",
  "creditAccount",
  "sendEmail",
  "enqueue",
  "fulfillOrder",
  "provision",
])

const isNestedFn = (ts: TsModule, n: TsNode): boolean => ts.isArrowFunction(n) || ts.isFunctionExpression(n) || ts.isFunctionDeclaration(n) || ts.isMethodDeclaration(n)

export const isStrLit = (ts: TsModule, n: TsNode): n is import("typescript").StringLiteralLike => ts.isStringLiteral(n) || ts.isNoSubstitutionTemplateLiteral(n)

export const calleeName = (ts: TsModule, call: import("typescript").CallExpression): string | undefined => {
  const c = unwrapExpr(ts, call.expression)
  if (ts.isIdentifier(c)) return c.text
  return ts.isPropertyAccessExpression(c) ? c.name.text : undefined
}

const sqlTextOf = (ts: TsModule, call: import("typescript").CallExpression): string | undefined => {
  const name = calleeName(ts, call)
  if (name !== "query" && name !== "execute" && name !== "sql") return undefined
  const arg0 = call.arguments[0] !== undefined ? unwrapExpr(ts, call.arguments[0]) : undefined
  return arg0 !== undefined && isStrLit(ts, arg0) ? arg0.text : undefined
}

const isAtomicSqlIdem = (ts: TsModule, sf: TsSourceFile, call: import("typescript").CallExpression, sql: string): boolean => {
  if (!ATOMIC_IDEM_RE.test(sql)) return false
  const hasStoreOrCol = IDEM_STORE_RE.test(sql) || /\b(?:event|job)_?id\b/i.test(sql)
  const argsText = call.arguments
    .slice(1)
    .map((a) => a.getText(sf))
    .join(" ")
  const hasIdemArg = IDEM_STORE_RE.test(sql) || /\b(?:event|job|idem|dedup|stripe)\w*\b/i.test(argsText)
  return hasStoreOrCol && hasIdemArg && ts.isCallExpression(call)
}

const isRedisNxIdem = (ts: TsModule, sf: TsSourceFile, call: import("typescript").CallExpression): boolean => {
  if (calleeName(ts, call) !== "set") return false
  const hasNx = call.arguments.slice(2).some((a) => {
    const inn = unwrapExpr(ts, a)
    return (isStrLit(ts, inn) && inn.text.toUpperCase() === "NX") || (ts.isObjectLiteralExpression(inn) && /\bnx\s*:\s*true\b/i.test(inn.getText(sf)))
  })
  return hasNx && /\b(?:event|job|idempot)/i.test(call.getText(sf))
}

const enclosingDeclName = (ts: TsModule, n: TsNode): string | undefined => {
  let cur: TsNode | undefined = n.parent
  while (cur !== undefined && !ts.isVariableDeclaration(cur) && !ts.isStatement(cur)) cur = cur.parent
  return cur !== undefined && ts.isVariableDeclaration(cur) && ts.isIdentifier(cur.name) ? cur.name.text : undefined
}

const isIdemText = (text: string): boolean => IDEM_STORE_RE.test(text) || /\b(?:eventId|event_id|jobId|job_id)\b/.test(text)

const classifyCall = (ts: TsModule, sf: TsSourceFile, call: import("typescript").CallExpression): WebhookCfgEvent | undefined => {
  const name = calleeName(ts, call)
  const text = call.getText(sf)
  const sql = sqlTextOf(ts, call)
  const line = lineOf(sf, call)
  if (sql !== undefined && isAtomicSqlIdem(ts, sf, call, sql)) {
    const varName = enclosingDeclName(ts, call)
    return { kind: "event", event: "idem-record", line, label: "atomic idempotency insert", atomic: true, ...(varName !== undefined ? { varName } : {}) }
  }
  if (isRedisNxIdem(ts, sf, call)) {
    const varName = enclosingDeclName(ts, call)
    return { kind: "event", event: "idem-record", line, label: "atomic SET NX idempotency", atomic: true, ...(varName !== undefined ? { varName } : {}) }
  }
  if (name !== undefined && IDEM_LOOKUP_METHOD_RE.test(name) && isIdemText(text)) {
    const varName = enclosingDeclName(ts, call)
    return { kind: "event", event: "idem-check", line, label: `${name}() idempotency check`, ...(varName !== undefined ? { varName } : {}) }
  }
  if (name !== undefined && IDEM_RECORD_METHOD_RE.test(name) && IDEM_STORE_RE.test(text)) {
    const atomic = ATOMIC_IDEM_RE.test(text)
    const varName = atomic ? enclosingDeclName(ts, call) : undefined
    return { kind: "event", event: "idem-record", line, label: `${name}() idempotency record`, ...(atomic ? { atomic: true } : {}), ...(varName !== undefined ? { varName } : {}) }
  }
  if ((name !== undefined && MUTATION_METHODS.has(name)) || (sql !== undefined && WRITE_SQL_RE.test(sql))) {
    return { kind: "event", event: "side-effect", line, label: name ?? "SQL mutation" }
  }
  return undefined
}

const compactText = (sf: TsSourceFile, node: TsNode): string => {
  const flat = node.getText(sf).replace(/\s+/g, " ").trim()
  return flat.length <= 60 ? flat : `${flat.slice(0, 57)}...`
}

const rootVarOfExpr = (ts: TsModule, raw: TsExpression): string | undefined => {
  let cur = unwrapExpr(ts, raw)
  while (ts.isPropertyAccessExpression(cur)) cur = unwrapExpr(ts, cur.expression)
  return ts.isIdentifier(cur) ? cur.text : undefined
}

const isNullishExpr = (ts: TsModule, raw: TsExpression): boolean => {
  const e = unwrapExpr(ts, raw)
  return e.kind === ts.SyntaxKind.NullKeyword || e.kind === ts.SyntaxKind.FalseKeyword || (ts.isIdentifier(e) && e.text === "undefined")
}

const isZeroExpr = (ts: TsModule, raw: TsExpression): boolean => {
  const e = unwrapExpr(ts, raw)
  return ts.isNumericLiteral(e) && Number(e.text) === 0
}

const isTrueExpr = (ts: TsModule, raw: TsExpression): boolean => unwrapExpr(ts, raw).kind === ts.SyntaxKind.TrueKeyword

const isSeenVarMatch = (v: string, seenVars: ReadonlySet<string>, insertedVars: ReadonlySet<string>): "seen" | "inserted" | undefined => {
  if (seenVars.has(v)) return "seen"
  return insertedVars.has(v) ? "inserted" : undefined
}

const parseBinarySeenCond = (
  ts: TsModule,
  bin: import("typescript").BinaryExpression,
  seenVars: ReadonlySet<string>,
  insertedVars: ReadonlySet<string>
): { readonly seenVar: string; readonly negated: boolean } | undefined => {
  const op = bin.operatorToken.kind
  const isEq = op === ts.SyntaxKind.EqualsEqualsEqualsToken || op === ts.SyntaxKind.EqualsEqualsToken
  const isNeq = op === ts.SyntaxKind.ExclamationEqualsEqualsToken || op === ts.SyntaxKind.ExclamationEqualsToken
  const isGt = op === ts.SyntaxKind.GreaterThanToken || op === ts.SyntaxKind.GreaterThanEqualsToken
  const lhsVar = rootVarOfExpr(ts, bin.left)
  const rhsVar = rootVarOfExpr(ts, bin.right)
  const varName = lhsVar !== undefined && isSeenVarMatch(lhsVar, seenVars, insertedVars) !== undefined ? lhsVar : rhsVar
  const kind = varName !== undefined ? isSeenVarMatch(varName, seenVars, insertedVars) : undefined
  if (varName === undefined || kind === undefined) return undefined
  const other = varName === lhsVar ? bin.right : bin.left
  if (isEq && (isNullishExpr(ts, other) || isZeroExpr(ts, other))) return { seenVar: varName, negated: kind === "seen" }
  if (isNeq && (isNullishExpr(ts, other) || isZeroExpr(ts, other))) return { seenVar: varName, negated: kind === "inserted" }
  if (isEq && isTrueExpr(ts, other)) return { seenVar: varName, negated: kind === "inserted" }
  if (isGt && isZeroExpr(ts, other) && kind === "inserted" && varName === lhsVar) return { seenVar: varName, negated: true }
  return undefined
}

const parseSeenCond = (
  ts: TsModule,
  _sf: TsSourceFile,
  cond: TsExpression,
  seenVars: ReadonlySet<string>,
  insertedVars: ReadonlySet<string>
): { readonly seenVar: string; readonly negated: boolean } | undefined => {
  const inner = unwrapExpr(ts, cond)
  if (ts.isPrefixUnaryExpression(inner) && inner.operator === ts.SyntaxKind.ExclamationToken) {
    const v = rootVarOfExpr(ts, inner.operand)
    const kind = v !== undefined ? isSeenVarMatch(v, seenVars, insertedVars) : undefined
    return v !== undefined && kind !== undefined ? { seenVar: v, negated: kind === "seen" } : undefined
  }
  if (ts.isBinaryExpression(inner)) return parseBinarySeenCond(ts, inner, seenVars, insertedVars)
  const v = rootVarOfExpr(ts, inner)
  const kind = v !== undefined ? isSeenVarMatch(v, seenVars, insertedVars) : undefined
  return v !== undefined && kind !== undefined ? { seenVar: v, negated: kind === "inserted" } : undefined
}

interface LowerCtx {
  readonly ts: TsModule
  readonly sf: TsSourceFile
  readonly branches: WebhookCfgBranch[]
  readonly seenVars: Set<string>
  readonly insertedVars: Set<string>
  overBudget: boolean
}

const allocBranch = (ctx: LowerCtx, line: number, condText: string, seen?: { readonly seenVar: string; readonly negated: boolean }): WebhookCfgBranch => {
  const idx = ctx.branches.length
  if (idx >= MAX_BRANCHES) ctx.overBudget = true
  const b: WebhookCfgBranch = {
    varName: `b${idx}`,
    line,
    condText,
    ...(seen !== undefined ? { seenVar: seen.seenVar, negated: seen.negated } : {}),
  }
  ctx.branches.push(b)
  return b
}

const scanExprEvents = (ctx: LowerCtx, root: TsNode): WebhookCfgEvent[] => {
  const out: WebhookCfgEvent[] = []
  const visit = (n: TsNode): void => {
    if (n !== root && isNestedFn(ctx.ts, n)) return
    if (ctx.ts.isCallExpression(n)) {
      const ev = classifyCall(ctx.ts, ctx.sf, n)
      if (ev !== undefined) {
        if (ev.event === "idem-check" && ev.varName !== undefined) ctx.seenVars.add(ev.varName)
        if (ev.event === "idem-record" && ev.atomic === true && ev.varName !== undefined) ctx.insertedVars.add(ev.varName)
        out.push(ev)
        return
      }
    }
    ctx.ts.forEachChild(n, visit)
  }
  visit(root)
  return out
}

const lowerStmt = (ctx: LowerCtx, stmt: TsStatement): WebhookCfgStmt[] => {
  const { ts, sf } = ctx
  if (ts.isBlock(stmt)) return stmt.statements.flatMap((s) => lowerStmt(ctx, s))
  if (ts.isIfStatement(stmt)) {
    const condEvents = scanExprEvents(ctx, stmt.expression)
    const seen = parseSeenCond(ts, sf, stmt.expression, ctx.seenVars, ctx.insertedVars)
    const branch = allocBranch(ctx, lineOf(sf, stmt.expression), compactText(sf, stmt.expression), seen)
    const thenBody = lowerStmt(ctx, stmt.thenStatement)
    const elseBody = stmt.elseStatement !== undefined ? lowerStmt(ctx, stmt.elseStatement) : []
    return [...condEvents, { kind: "if", branch, thenBody, elseBody }]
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
    return [...exprEvents, { kind: "event", event: "early-return", line: lineOf(sf, stmt), label: "return" }]
  }
  if (ts.isThrowStatement(stmt)) {
    const exprEvents = scanExprEvents(ctx, stmt.expression)
    return [...exprEvents, { kind: "event", event: "early-return", line: lineOf(sf, stmt), label: "throw" }]
  }
  if (ts.isBreakStatement(stmt) || ts.isContinueStatement(stmt)) return []
  return scanExprEvents(ctx, stmt)
}

/** Lower a webhook handler body into a bounded symbolic CFG with idempotency and side-effect events. */
export const lowerWebhookBodyCfg = (ts: TsModule, sf: TsSourceFile, body: TsNode): WebhookCfgLowering => {
  const ctx: LowerCtx = { ts, sf, branches: [], seenVars: new Set(), insertedVars: new Set(), overBudget: false }
  const stmts = ts.isBlock(body) ? body.statements.flatMap((s) => lowerStmt(ctx, s)) : ts.isStatement(body) ? lowerStmt(ctx, body) : scanExprEvents(ctx, body)
  return { stmts, branches: ctx.branches, overBudget: ctx.overBudget }
}

const emitWebhookStmts = (stmts: readonly WebhookCfgStmt[], indent: string): string => {
  const out: string[] = []
  for (const s of stmts) {
    if (s.kind === "event") {
      if (s.event === "idem-check") {
        out.push(`${indent}if !exited { seenHit := ev in seen; }`)
      } else if (s.event === "idem-record") {
        const stmt =
          s.atomic === true && s.varName !== undefined
            ? `${indent}if !exited { seenHit := ev in seen; if !seenHit { seen := seen + {ev}; } }`
            : `${indent}if !exited { seen := seen + {ev}; }`
        out.push(stmt)
      } else if (s.event === "side-effect") {
        out.push(`${indent}if !exited { effects := effects + 1; }`)
      } else {
        out.push(`${indent}exited := true;`)
      }
    } else if (s.kind === "if") {
      const cond = s.branch.seenVar !== undefined ? (s.branch.negated ? "!seenHit" : "seenHit") : s.branch.varName
      out.push(`${indent}if ${cond} {`)
      const thenCode = emitWebhookStmts(s.thenBody, `${indent}  `)
      if (thenCode.length > 0) out.push(thenCode)
      if (s.elseBody.length > 0) {
        out.push(`${indent}} else {`)
        const elseCode = emitWebhookStmts(s.elseBody, `${indent}  `)
        if (elseCode.length > 0) out.push(elseCode)
      }
      out.push(`${indent}}`)
    } else if (s.kind === "try") {
      const tryCode = emitWebhookStmts(s.tryBody, `${indent}  `)
      if (s.catchBody.length > 0) {
        out.push(`${indent}if ${s.catchBranch.varName} {`)
        const catchCode = emitWebhookStmts(s.catchBody, `${indent}  `)
        if (catchCode.length > 0) out.push(catchCode)
        out.push(`${indent}} else {`)
        if (tryCode.length > 0) out.push(tryCode)
        out.push(`${indent}}`)
      } else if (tryCode.length > 0) {
        out.push(tryCode)
      }
      if (s.finallyBody.length > 0) {
        const finCode = emitWebhookStmts(s.finallyBody, indent)
        if (finCode.length > 0) out.push(finCode)
      }
    }
  }
  return out.join("\n")
}

/** Emit a 2-delivery Bayleaf method executing the lowered webhook CFG twice with persistent `seen: set<string>`. */
export const emitWebhookCfgMethod = (name: string, lowering: WebhookCfgLowering): string => {
  const params = ["ev: string", "redeliver: bool", ...lowering.branches.filter((b) => b.seenVar === undefined).map((b) => `${b.varName}: bool`)].join(", ")
  const delivery1 = emitWebhookStmts(lowering.stmts, "    ")
  const delivery2 = emitWebhookStmts(lowering.stmts, "      ")
  return [
    `  method ${name}(${params}) returns (effects: int)`,
    `    ensures effects <= 1`,
    `  {`,
    `    var seen: set<string> := {};`,
    `    var seenHit: bool := false;`,
    `    var exited: bool := false;`,
    `    effects := 0;`,
    delivery1,
    `    if redeliver {`,
    `      seenHit := false;`,
    `      exited := false;`,
    delivery2,
    `    }`,
    `  }`,
  ]
    .filter((l) => l.length > 0)
    .join("\n")
}
