// TypeScript AST extractor for database transaction, TOCTOU, webhook idempotency, and distributed lock obligations.
import { getCachedAst, lineOf, unwrapExpr, type SharedAstCache, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "../../verify/ast-utils"
import { lowerBodyToCfg, type CfgClassifier, type CfgLowering } from "../../verify/symbolic-cfg"
import { findToctouMatch, type DbGuardMode } from "./toctou-extract"
import { calleeName, isStrLit as isStringLike, lowerWebhookBodyCfg, MUTATION_METHODS, WRITE_SQL_RE, type WebhookCfgLowering } from "./webhook-cfg"

export type { DbGuardMode }

export type DbRuleId = "db/transaction-leak" | "db/toctou-double-spend" | "db/webhook-non-idempotent" | "db/lock-unreleased"

export const DB_RULE_IDS: readonly DbRuleId[] = ["db/transaction-leak", "db/toctou-double-spend", "db/webhook-non-idempotent", "db/lock-unreleased"]

export interface DbObligation {
  readonly ruleId: DbRuleId
  readonly file: string
  readonly line: number
  readonly subject: string
  readonly safe: boolean
  readonly message: string
  readonly counterexample?: string
  readonly guardMode?: DbGuardMode
  readonly queryAfterEnd?: boolean
  readonly releaseOnNormalOnly?: boolean
  readonly cfg?: CfgLowering
  readonly webhookCfg?: WebhookCfgLowering
}

type FnNode = import("typescript").FunctionLikeDeclaration
type CallNode = import("typescript").CallExpression
type TryNode = import("typescript").TryStatement
type BlockLike = import("typescript").Block | TsSourceFile

interface ExtractCtx {
  readonly ts: TsModule
  readonly sf: TsSourceFile
  readonly file: string
  readonly obs: DbObligation[]
}

const DB_IMPORT_RE = /["'](?:drizzle-orm(?:\/[^"']*)?|@prisma\/client|prisma|pg|mysql2(?:\/[^"']*)?|ioredis|stripe|bullmq)["']/
const BEGIN_SQL_RE = /^\s*BEGIN(?:\s+(?:TRANSACTION|WORK))?\s*;?\s*$/i
const ROLLBACK_SQL_RE = /^\s*ROLLBACK(?:\s+(?:TRANSACTION|WORK))?\s*;?\s*$/i
const COMMIT_SQL_RE = /^\s*COMMIT(?:\s+(?:TRANSACTION|WORK))?\s*;?\s*$/i
const WEBHOOK_NAME_RE = /(?:webhook|processJob|handleJob|handleEvent|onWebhook|consumeJob|stripeHandler)/i
const IDEMPOTENT_RE =
  /\bidempotenc|\bprocessed_?events?\b|\bprocessed_?jobs?\b|\bwebhook_?events?\b|\bevent_?logs?\b|\bseen_?events?\b|\balready_?processed\b|\bdedup|\bstripeEventId\b/i
const IDEMPOTENT_LOOKUP_RE = /\b(?:findUnique|findFirst|exists|get|has)\b[\s\S]{0,120}\b(?:eventId|event_id|jobId|job_id)\b/i
const LOCK_RELEASE_NAMES = new Set(["releaseLock", "unlock", "release", "del", "unlink", "eval"])
const TX_START_NAMES = new Set(["startTransaction", "beginTransaction"])
const TX_TERMINAL_NAMES = new Set(["commit", "rollback"])
const SQL_METHODS = new Set(["query", "execute", "sql"])

/** Fast predicate checking whether source text imports a recognized database, queue, or payment package. */
export const hasDbImportCue = (code: string): boolean => DB_IMPORT_RE.test(code)

const isFn = (ts: TsModule, n: TsNode): n is FnNode => ts.isArrowFunction(n) || ts.isFunctionExpression(n) || ts.isFunctionDeclaration(n) || ts.isMethodDeclaration(n)
const isBlockLike = (ts: TsModule, n: TsNode): n is BlockLike => ts.isBlock(n) || ts.isSourceFile(n)
const isAsyncFn = (ts: TsModule, fn: FnNode): boolean => fn.modifiers?.some((m) => m.kind === ts.SyntaxKind.AsyncKeyword) === true
const nodeText = (ctx: ExtractCtx, n: TsNode): string => n.getText(ctx.sf)
const receiverText = (ctx: ExtractCtx, call: CallNode): string => {
  const c = unwrapExpr(ctx.ts, call.expression)
  return ctx.ts.isPropertyAccessExpression(c) ? nodeText(ctx, c.expression) : ""
}
const callReceiver = (ctx: ExtractCtx, n: TsNode): string => (ctx.ts.isCallExpression(n) ? receiverText(ctx, n) : "")
const unwrapLiteral = (ts: TsModule, inner: TsExpression): string | undefined => (isStringLike(ts, inner) ? inner.text : undefined)
const literalText = (ts: TsModule, arg: TsExpression | undefined): string | undefined => (arg === undefined ? undefined : unwrapLiteral(ts, unwrapExpr(ts, arg)))
const firstSqlText = (ts: TsModule, call: CallNode): string | undefined => {
  const name = calleeName(ts, call)
  return name !== undefined && SQL_METHODS.has(name) ? literalText(ts, call.arguments[0]) : undefined
}
const isTaggedBegin = (ts: TsModule, n: TsNode): boolean => ts.isTaggedTemplateExpression(n) && ts.isNoSubstitutionTemplateLiteral(n.template) && BEGIN_SQL_RE.test(n.template.text)
const isSqlMatch = (ts: TsModule, call: CallNode, re: RegExp): boolean => {
  const sql = firstSqlText(ts, call)
  return sql !== undefined && re.test(sql)
}
const isSqlCall = (ts: TsModule, call: CallNode): boolean => {
  const name = calleeName(ts, call)
  return name !== undefined && SQL_METHODS.has(name)
}
const walkLocal = (ts: TsModule, root: TsNode, visit: (n: TsNode) => void): void => {
  const step = (n: TsNode): void => {
    if (n !== root && isFn(ts, n)) return
    visit(n)
    ts.forEachChild(n, step)
  }
  step(root)
}
const pushOb = (ctx: ExtractCtx, ob: Omit<DbObligation, "file" | "line">, node: TsNode): void => {
  ctx.obs.push({ ...ob, file: ctx.file, line: lineOf(ctx.sf, node) })
}
const containsMatch = (ts: TsModule, root: TsNode | undefined, pred: (n: TsNode) => boolean): boolean => {
  if (root === undefined) return false
  let found = false
  walkLocal(ts, root, (n) => {
    if (pred(n)) found = true
  })
  return found
}
const isNodeInside = (target: TsNode, ancestor: TsNode): boolean => {
  let cur: TsNode | undefined = target
  while (cur !== undefined) {
    if (cur === ancestor) return true
    cur = cur.parent
  }
  return false
}
const hasBlockParent = (ts: TsModule, cur: TsNode): boolean => cur.parent !== undefined && isBlockLike(ts, cur.parent)
const findEnclosingStatement = (ts: TsModule, node: TsNode): TsNode | undefined => {
  let cur: TsNode | undefined = node
  while (cur !== undefined) {
    if (hasBlockParent(ts, cur)) return cur
    cur = cur.parent
  }
  return undefined
}
const findNextTry = (ts: TsModule, parent: BlockLike, stmt: TsNode): TryNode | undefined => {
  const idx = parent.statements.indexOf(stmt as import("typescript").Statement)
  return parent.statements.slice(idx + 1).find((s): s is TryNode => ts.isTryStatement(s))
}
const nextSiblingTry = (ts: TsModule, node: TsNode): TryNode | undefined => {
  const stmt = findEnclosingStatement(ts, node)
  const parent = stmt?.parent
  return stmt !== undefined && parent !== undefined && isBlockLike(ts, parent) ? findNextTry(ts, parent, stmt) : undefined
}
const isEnclosingTryFor = (ts: TsModule, cur: TsNode, node: TsNode): cur is TryNode => ts.isTryStatement(cur) && isNodeInside(node, cur.tryBlock)
const findEnclosingTry = (ts: TsModule, node: TsNode): TryNode | undefined => {
  let cur: TsNode | undefined = node.parent
  while (cur !== undefined) {
    if (isFn(ts, cur)) return undefined
    if (isEnclosingTryFor(ts, cur, node)) return cur
    cur = cur.parent
  }
  return undefined
}
const findPairedTry = (ts: TsModule, node: TsNode): TryNode | undefined => findEnclosingTry(ts, node) ?? nextSiblingTry(ts, node)

// ---- 1. Transaction lifecycle (db/transaction-leak) ----

const isTxStartName = (name: string | undefined): boolean => name !== undefined && TX_START_NAMES.has(name)
const isTxStartCallExpr = (ts: TsModule, call: CallNode): boolean => isTxStartName(calleeName(ts, call)) || isSqlMatch(ts, call, BEGIN_SQL_RE)
const isTxStartCall = (ts: TsModule, n: TsNode): boolean => {
  if (isTaggedBegin(ts, n)) return true
  return ts.isCallExpression(n) && isTxStartCallExpr(ts, n)
}
const isRollbackCall = (ts: TsModule, n: TsNode): boolean => ts.isCallExpression(n) && (calleeName(ts, n) === "rollback" || isSqlMatch(ts, n, ROLLBACK_SQL_RE))
const isTerminalSql = (ts: TsModule, call: CallNode): boolean => isSqlMatch(ts, call, COMMIT_SQL_RE) || isSqlMatch(ts, call, ROLLBACK_SQL_RE)
const isTerminalName = (name: string | undefined): boolean => name !== undefined && TX_TERMINAL_NAMES.has(name)
const isTerminalTxCall = (ts: TsModule, n: TsNode): CallNode | undefined => (ts.isCallExpression(n) && (isTerminalName(calleeName(ts, n)) || isTerminalSql(ts, n)) ? n : undefined)
const isControlSql = (ts: TsModule, call: CallNode): boolean => isSqlMatch(ts, call, BEGIN_SQL_RE) || isTerminalSql(ts, call)
const isFollowupQuery = (ts: TsModule, n: TsNode): CallNode | undefined => (ts.isCallExpression(n) && isSqlCall(ts, n) && !isControlSql(ts, n) ? n : undefined)
const hasRollbackInTry = (ts: TsModule, tryStmt: TryNode | undefined): boolean =>
  containsMatch(ts, tryStmt?.catchClause, (n) => isRollbackCall(ts, n)) || containsMatch(ts, tryStmt?.finallyBlock, (n) => isRollbackCall(ts, n))
const txSubject = (ctx: ExtractCtx, node: TsNode): string => {
  const name = ctx.ts.isCallExpression(node) ? calleeName(ctx.ts, node) : undefined
  return name ?? "BEGIN"
}
const txStartMessage = (subject: string, safe: boolean): string =>
  safe ? `Manual transaction "${subject}" rolls back in catch/finally.` : `Manual transaction "${subject}" is missing ROLLBACK on error paths.`
const txCe = (safe: boolean): { readonly counterexample?: string } =>
  safe ? {} : { counterexample: "If a query throws after BEGIN, the transaction is never rolled back and stays open." }
const txCfgClassifier: CfgClassifier = {
  classifyNode: (ts, sf, n) => {
    if (isTxStartCall(ts, n)) return [{ kind: "event", event: "tx-open", line: lineOf(sf, n), label: "BEGIN" }]
    if (isTerminalTxCall(ts, n) !== undefined) return [{ kind: "event", event: "tx-close", line: lineOf(sf, n), label: "COMMIT/ROLLBACK" }]
    if (isFollowupQuery(ts, n) !== undefined) return [{ kind: "event", event: "tx-query", line: lineOf(sf, n), label: "query" }]
    return []
  },
}
const lockCfgClassifier: CfgClassifier = {
  classifyNode: (ts, sf, n) => {
    if (isLockAcquireCall(ts, n)) return [{ kind: "event", event: "tx-open", line: lineOf(sf, n), label: "acquire lock" }]
    if (isLockReleaseCall(ts, n)) return [{ kind: "event", event: "tx-close", line: lineOf(sf, n), label: "release lock" }]
    return []
  },
}
const enclosingFnBody = (ts: TsModule, sf: TsSourceFile, node: TsNode): TsNode => {
  let cur: TsNode | undefined = node.parent
  while (cur !== undefined) {
    if (isFn(ts, cur) && cur.body !== undefined) return cur.body
    cur = cur.parent
  }
  return sf
}
const lowerForNode = (ctx: ExtractCtx, node: TsNode, classifier: CfgClassifier): CfgLowering => lowerBodyToCfg(ctx.ts, ctx.sf, enclosingFnBody(ctx.ts, ctx.sf, node), classifier)
const emitTxStart = (ctx: ExtractCtx, node: TsNode): void => {
  const safe = hasRollbackInTry(ctx.ts, findPairedTry(ctx.ts, node))
  const subject = txSubject(ctx, node)
  const cfg = lowerForNode(ctx, node, txCfgClassifier)
  pushOb(ctx, { ruleId: "db/transaction-leak", subject, safe, message: txStartMessage(subject, safe), queryAfterEnd: false, cfg, ...txCe(safe) }, node)
}
const updateEndedState = (ctx: ExtractCtx, n: TsNode, ended: Map<string, string>): void => {
  if (isTxStartCall(ctx.ts, n)) ended.delete(callReceiver(ctx, n))
  const term = isTerminalTxCall(ctx.ts, n)
  if (term !== undefined) ended.set(receiverText(ctx, term), calleeName(ctx.ts, term) ?? "COMMIT")
}
const emitQueryAfterEnd = (ctx: ExtractCtx, q: CallNode, qRecv: string, endLabel: string): void => {
  const subject = qRecv || "tx"
  const cfg = lowerForNode(ctx, q, txCfgClassifier)
  pushOb(
    ctx,
    {
      ruleId: "db/transaction-leak",
      subject,
      safe: false,
      queryAfterEnd: true,
      cfg,
      message: `Query executes on "${subject}" after ${endLabel}.`,
      counterexample: `A query runs on "${subject}" after ${endLabel} already ended the transaction.`,
    },
    q
  )
}
const checkFollowupQuery = (ctx: ExtractCtx, n: TsNode, ended: Map<string, string>): void => {
  const q = isFollowupQuery(ctx.ts, n)
  if (q === undefined) return
  const qRecv = receiverText(ctx, q)
  const endLabel = ended.get(qRecv)
  if (endLabel !== undefined) emitQueryAfterEnd(ctx, q, qRecv, endLabel)
}
const checkQueryAfterTerminalInBlock = (ctx: ExtractCtx, block: BlockLike): void => {
  const ended = new Map<string, string>()
  block.statements.forEach((s) =>
    walkLocal(ctx.ts, s, (n) => {
      updateEndedState(ctx, n, ended)
      checkFollowupQuery(ctx, n, ended)
    })
  )
}

// ---- 2. TOCTOU double-spend (db/toctou-double-spend) ----

const enclosingVarName = (ts: TsModule, node: TsNode): string => {
  const p = node.parent
  return p !== undefined && ts.isVariableDeclaration(p) && ts.isIdentifier(p.name) ? p.name.text : ""
}
const toctouMessage = (subject: string, guardMode: DbGuardMode): string =>
  guardMode !== "Unguarded"
    ? `Concurrent spend check on "${subject}" is protected by ${guardMode}.`
    : `TOCTOU double-spend on "${subject}": read, check, and update run without serializable isolation, row lock, or atomic WHERE guard.`
const checkToctouInFn = (ctx: ExtractCtx, fn: FnNode): void => {
  if (!isAsyncFn(ctx.ts, fn) || fn.body === undefined) return
  const match = findToctouMatch(ctx.ts, ctx.sf, fn, (call) => isControlSql(ctx.ts, call))
  if (match === undefined) return
  const safe = match.guardMode !== "Unguarded"
  pushOb(ctx, { ruleId: "db/toctou-double-spend", subject: match.field, safe, guardMode: match.guardMode, message: toctouMessage(match.field, match.guardMode) }, match.writeNode)
}

// ---- 3. Webhook/job idempotency (db/webhook-non-idempotent) ----

const fnDisplayName = (ctx: ExtractCtx, fn: FnNode): string => (fn.name !== undefined ? nodeText(ctx, fn.name) : enclosingVarName(ctx.ts, fn))
const isWorkerNew = (ts: TsModule, p: TsNode): boolean => ts.isNewExpression(p) && ts.isIdentifier(p.expression) && p.expression.text === "Worker"
const isWorkerProcessCall = (ts: TsModule, p: TsNode): boolean => ts.isCallExpression(p) && calleeName(ts, p) === "process"
const isWorkerCallback = (ts: TsModule, fn: FnNode): boolean => {
  const p = fn.parent
  return p !== undefined && (isWorkerNew(ts, p) || isWorkerProcessCall(ts, p))
}
const hasConstructEvent = (ts: TsModule, body: TsNode): boolean => containsMatch(ts, body, (n) => ts.isCallExpression(n) && calleeName(ts, n) === "constructEvent")
const isWebhookHandler = (ctx: ExtractCtx, fn: FnNode, body: TsNode): boolean =>
  WEBHOOK_NAME_RE.test(fnDisplayName(ctx, fn)) || isWorkerCallback(ctx.ts, fn) || hasConstructEvent(ctx.ts, body)
const isMutationName = (name: string | undefined): boolean => name !== undefined && MUTATION_METHODS.has(name)
const isMutationCall = (ctx: ExtractCtx, n: TsNode): boolean => ctx.ts.isCallExpression(n) && (isMutationName(calleeName(ctx.ts, n)) || isSqlMatch(ctx.ts, n, WRITE_SQL_RE))
const hasNxIdempotency = (ctx: ExtractCtx, body: TsNode): boolean =>
  containsMatch(ctx.ts, body, (n) => isRedisNxCall(ctx.ts, n) && /\b(?:event|job|idempot)/i.test(nodeText(ctx, n)))
const stripJsComments = (text: string): string => text.replace(/\/\*[\s\S]*?\*\//g, " ").replace(/\/\/[^\r\n]*/g, " ")
const hasIdempotencyGuard = (ctx: ExtractCtx, body: TsNode): boolean => {
  const text = stripJsComments(nodeText(ctx, body))
  return IDEMPOTENT_RE.test(text) || IDEMPOTENT_LOOKUP_RE.test(text) || hasNxIdempotency(ctx, body)
}
const webhookMessage = (subject: string, safe: boolean): string =>
  safe
    ? `Webhook/job handler "${subject}" checks or records an idempotency/event ID.`
    : `Webhook/job handler "${subject}" mutates state without checking or recording an event/idempotency ID.`
const webhookCe = (safe: boolean): { readonly counterexample?: string } =>
  safe ? {} : { counterexample: "Redelivering the same webhook event runs the state mutation twice because no event or idempotency ID is checked." }
const emitWebhookOb = (ctx: ExtractCtx, fn: FnNode, body: TsNode): void => {
  const safe = hasIdempotencyGuard(ctx, body)
  const subject = fnDisplayName(ctx, fn) || "webhook"
  const webhookCfg = lowerWebhookBodyCfg(ctx.ts, ctx.sf, body)
  pushOb(ctx, { ruleId: "db/webhook-non-idempotent", subject, safe, webhookCfg, message: webhookMessage(subject, safe), ...webhookCe(safe) }, fn)
}
const checkWebhookInFn = (ctx: ExtractCtx, fn: FnNode): void => {
  const body = fn.body
  if (body === undefined || !isWebhookHandler(ctx, fn, body)) return
  if (containsMatch(ctx.ts, body, (n) => isMutationCall(ctx, n))) emitWebhookOb(ctx, fn, body)
}

// ---- 4. Distributed lock release (db/lock-unreleased) ----

const isNxOptionArg = (ts: TsModule, a: TsExpression): boolean =>
  literalText(ts, a)?.toUpperCase() === "NX" || (ts.isObjectLiteralExpression(a) && /\bnx\s*:\s*true\b/i.test(a.getText()))
const hasNxArg = (ts: TsModule, args: readonly TsExpression[]): boolean => args.some((a) => isNxOptionArg(ts, a))
const isRedisNxCall = (ts: TsModule, n: TsNode): boolean => ts.isCallExpression(n) && calleeName(ts, n) === "set" && hasNxArg(ts, n.arguments.slice(2))
const isAcquireName = (name: string | undefined): boolean => name === "acquireLock" || name === "acquire"
const isLockAcquireCall = (ts: TsModule, n: TsNode): boolean => ts.isCallExpression(n) && (isAcquireName(calleeName(ts, n)) || isRedisNxCall(ts, n))
const isLockReleaseCall = (ts: TsModule, n: TsNode): boolean => {
  const name = ts.isCallExpression(n) ? calleeName(ts, n) : undefined
  return name !== undefined && LOCK_RELEASE_NAMES.has(name)
}
const lockSubject = (ctx: ExtractCtx, node: TsNode): string => {
  const name = ctx.ts.isCallExpression(node) ? calleeName(ctx.ts, node) : undefined
  return name ?? "lock"
}
const lockMessage = (subject: string, safe: boolean): string =>
  safe ? `Distributed lock "${subject}" is released inside finally.` : `Distributed lock "${subject}" is not released inside a finally block.`
const lockCe = (safe: boolean): { readonly counterexample?: string } =>
  safe ? {} : { counterexample: "ThrownError inside critical section skips release and leaves distributed lock held." }
const isReturningResult = (ts: TsModule, node: TsNode): boolean => {
  let cur: TsNode | undefined = node.parent
  while (cur !== undefined && !ts.isBlock(cur)) {
    if (ts.isReturnStatement(cur)) return true
    cur = cur.parent
  }
  return false
}
const unwrapParentUp = (ts: TsModule, node: TsNode): TsNode | undefined => {
  let cur: TsNode | undefined = node.parent
  if (cur !== undefined && ts.isAwaitExpression(cur)) cur = cur.parent
  while (cur !== undefined && ts.isParenthesizedExpression(cur)) cur = cur.parent
  return cur
}
const isBooleanGuardAcquire = (ts: TsModule, node: TsNode): boolean => {
  const target = unwrapParentUp(ts, node)
  if (target === undefined) return false
  return ts.isPrefixUnaryExpression(target) || ts.isIfStatement(target) || ts.isArrowFunction(target)
}
const isLockWrapperHelper = (ctx: ExtractCtx, node: TsNode): boolean => {
  let cur: TsNode | undefined = node.parent
  while (cur !== undefined && !isFn(ctx.ts, cur)) cur = cur.parent
  return cur !== undefined && isFn(ctx.ts, cur) && /Lock$/.test(fnDisplayName(ctx, cur)) && /Promise\s*<\s*boolean\s*>|:\s*boolean\b/.test(nodeText(ctx, cur).slice(0, 120))
}
const TTL_ARG_RE = /ttl|seconds|ms|window|cooldown|timeout/i
const isTtlLockAcquire = (ctx: ExtractCtx, node: TsNode): boolean =>
  ctx.ts.isCallExpression(node) && node.arguments.length >= 2 && TTL_ARG_RE.test(nodeText(ctx, node.arguments[1]!))
const shouldSkipLockNode = (ctx: ExtractCtx, node: TsNode): boolean =>
  isReturningResult(ctx.ts, node) || isBooleanGuardAcquire(ctx.ts, node) || isLockWrapperHelper(ctx, node) || isTtlLockAcquire(ctx, node)
const emitLockOb = (ctx: ExtractCtx, node: TsNode): void => {
  if (shouldSkipLockNode(ctx, node)) return
  const tryStmt = findPairedTry(ctx.ts, node)
  const safe = containsMatch(ctx.ts, tryStmt?.finallyBlock, (n) => isLockReleaseCall(ctx.ts, n))
  const releaseOnNormalOnly = !safe && containsMatch(ctx.ts, tryStmt?.tryBlock, (n) => isLockReleaseCall(ctx.ts, n))
  const subject = lockSubject(ctx, node)
  const cfg = lowerForNode(ctx, node, lockCfgClassifier)
  pushOb(ctx, { ruleId: "db/lock-unreleased", subject, safe, releaseOnNormalOnly, cfg, message: lockMessage(subject, safe), ...lockCe(safe) }, node)
}

const visitFn = (ctx: ExtractCtx, node: FnNode): void => {
  checkToctouInFn(ctx, node)
  checkWebhookInFn(ctx, node)
}
const visitTxAndLock = (ctx: ExtractCtx, node: TsNode): void => {
  if (isTxStartCall(ctx.ts, node)) emitTxStart(ctx, node)
  if (isBlockLike(ctx.ts, node)) checkQueryAfterTerminalInBlock(ctx, node)
  if (isLockAcquireCall(ctx.ts, node)) emitLockOb(ctx, node)
}
const visitNode = (ctx: ExtractCtx, node: TsNode): void => {
  visitTxAndLock(ctx, node)
  if (isFn(ctx.ts, node)) visitFn(ctx, node)
}
const runAnalysis = (ctx: ExtractCtx): readonly DbObligation[] => {
  const walk = (n: TsNode): void => {
    visitNode(ctx, n)
    ctx.ts.forEachChild(n, walk)
  }
  walk(ctx.sf)
  return ctx.obs
}

/** Extract database transaction, TOCTOU, webhook idempotency, and distributed lock obligations from a TS/JS source file. */
export const extractDbObligationsFromCodeFile = (
  ts: TsModule,
  astCache: SharedAstCache | undefined,
  filePath: string,
  code: string,
  existingSf?: TsSourceFile
): readonly DbObligation[] => {
  const sf = existingSf ?? getCachedAst(ts, astCache, filePath, code)
  return runAnalysis({ ts, sf, file: filePath, obs: [] })
}
