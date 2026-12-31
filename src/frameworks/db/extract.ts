// lemmascript-exempt(io-adapter): TypeScript AST extractor for database transaction, TOCTOU, webhook idempotency, and distributed lock obligations.
import { getCachedAst, lineOf, unwrapExpr, type SharedAstCache, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "../../verify/ast-utils"

export type DbRuleId = "db/transaction-leak" | "db/toctou-double-spend" | "db/webhook-non-idempotent" | "db/lock-unreleased"

export const DB_RULE_IDS: readonly DbRuleId[] = ["db/transaction-leak", "db/toctou-double-spend", "db/webhook-non-idempotent", "db/lock-unreleased"]

export type DbGuardMode = "Unguarded" | "AtomicConditional" | "RowLockForUpdate" | "OptimisticVersion" | "SerializableTx"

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
}

type FnNode = import("typescript").FunctionLikeDeclaration
type CallNode = import("typescript").CallExpression
type TryNode = import("typescript").TryStatement
type AwaitNode = import("typescript").AwaitExpression
type BlockLike = import("typescript").Block | TsSourceFile
type ReadHit = { readonly varName: string; readonly pos: number; readonly node: TsNode; readonly hasResource: boolean }
type WriteHit = { readonly pos: number; readonly text: string; readonly node: TsNode }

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
const WRITE_SQL_RE = /\b(?:UPDATE\s+[\w."]+\s+SET|INSERT\s+INTO|DELETE\s+FROM)\b/i
const RESOURCE_RE = /\b(?:balance|credits?|stock|quota|seats?|inventory|wallet|funds|allowance|remaining)\b/i
const CMP_OP_RE = /<=|>=|===|!==|==|!=|<|>/
const WEBHOOK_NAME_RE = /(?:webhook|processJob|handleJob|handleEvent|onWebhook|consumeJob|stripeHandler)/i
const IDEMPOTENT_RE =
  /\bidempotenc|\bprocessed_?events?\b|\bprocessed_?jobs?\b|\bwebhook_?events?\b|\bevent_?logs?\b|\bseen_?events?\b|\balready_?processed\b|\bdedup|\bON\s+CONFLICT\b|onConflictDoNothing|skipDuplicates\s*:\s*true|\bstripeEventId\b/i
const IDEMPOTENT_LOOKUP_RE = /\b(?:findUnique|findFirst|exists|get|has)\b[\s\S]{0,120}\b(?:eventId|event_id|jobId|job_id)\b/i
const LOCK_RELEASE_NAMES = new Set(["releaseLock", "unlock", "release", "del", "unlink", "eval"])
const TX_START_NAMES = new Set(["startTransaction", "beginTransaction"])
const TX_TERMINAL_NAMES = new Set(["commit", "rollback"])
const TX_WRAP_NAMES = new Set(["transaction", "$transaction"])
const SQL_METHODS = new Set(["query", "execute", "sql"])
const READ_METHODS = new Set(["findUnique", "findFirst", "findOne", "findById", "select", "get", "query", "execute"])
const WRITE_METHODS = new Set(["update", "updateMany", "upsert", "save", "decrement", "increment", "query", "execute"])
const MUTATION_METHODS = new Set([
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
const GUARD_ATOMIC_RE =
  /\bWHERE\b[\s\S]*\b(?:balance|credits?|stock|quota|seats?|inventory|wallet|funds|allowance|remaining)\s*(?:>=|>)|\b(?:gte|gt)\s*\(\s*[\w.]*(?:balance|credits?|stock|quota|seats?|inventory|wallet|funds|allowance|remaining)\b|(?:balance|credits?|stock|quota|seats?|inventory|wallet|funds|allowance|remaining)\s*:\s*\{\s*(?:gte|gt)\s*:/i
const GUARD_VERSION_RE = /\bwhere\b[\s\S]*\bversion\b|\bAND\s+version\s*=/i

/** Fast predicate checking whether source text imports a recognized database, queue, or payment package. */
export const hasDbImportCue = (code: string): boolean => DB_IMPORT_RE.test(code)

const isFn = (ts: TsModule, n: TsNode): n is FnNode => ts.isArrowFunction(n) || ts.isFunctionExpression(n) || ts.isFunctionDeclaration(n) || ts.isMethodDeclaration(n)
const isBlockLike = (ts: TsModule, n: TsNode): n is BlockLike => ts.isBlock(n) || ts.isSourceFile(n)
const isAsyncFn = (ts: TsModule, fn: FnNode): boolean => fn.modifiers?.some((m) => m.kind === ts.SyntaxKind.AsyncKeyword) === true
const nodeText = (ctx: ExtractCtx, n: TsNode): string => n.getText(ctx.sf)
const isStringLike = (ts: TsModule, n: TsNode): n is import("typescript").StringLiteralLike => ts.isStringLiteral(n) || ts.isNoSubstitutionTemplateLiteral(n)
const calleeName = (ts: TsModule, call: CallNode): string | undefined => {
  const c = unwrapExpr(ts, call.expression)
  if (ts.isIdentifier(c)) return c.text
  return ts.isPropertyAccessExpression(c) ? c.name.text : undefined
}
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
const txCe = (safe: boolean): { readonly counterexample?: string } => (safe ? {} : { counterexample: "BEGIN -> Query -> Throw leaves transaction open (leakedOpen = true)." })
const emitTxStart = (ctx: ExtractCtx, node: TsNode): void => {
  const safe = hasRollbackInTry(ctx.ts, findPairedTry(ctx.ts, node))
  const subject = txSubject(ctx, node)
  pushOb(ctx, { ruleId: "db/transaction-leak", subject, safe, message: txStartMessage(subject, safe), queryAfterEnd: false, ...txCe(safe) }, node)
}
const updateEndedState = (ctx: ExtractCtx, n: TsNode, ended: Map<string, string>): void => {
  if (isTxStartCall(ctx.ts, n)) ended.delete(callReceiver(ctx, n))
  const term = isTerminalTxCall(ctx.ts, n)
  if (term !== undefined) ended.set(receiverText(ctx, term), calleeName(ctx.ts, term) ?? "COMMIT")
}
const emitQueryAfterEnd = (ctx: ExtractCtx, q: CallNode, qRecv: string, endLabel: string): void => {
  const subject = qRecv || "tx"
  pushOb(
    ctx,
    {
      ruleId: "db/transaction-leak",
      subject,
      safe: false,
      queryAfterEnd: true,
      message: `Query executes on "${subject}" after ${endLabel}.`,
      counterexample: `BEGIN -> ${endLabel} -> Query sets queryAfterTerminal = true.`,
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

const isTransactionCallback = (ts: TsModule, fn: FnNode): boolean => {
  const parent = fn.parent
  const name = parent !== undefined && ts.isCallExpression(parent) ? calleeName(ts, parent) : undefined
  return name !== undefined && TX_WRAP_NAMES.has(name)
}
const callNamesIn = (ts: TsModule, root: TsNode): readonly string[] => {
  const names: string[] = []
  walkLocal(ts, root, (n) => {
    const name = ts.isCallExpression(n) ? calleeName(ts, n) : undefined
    if (name !== undefined) names.push(name)
  })
  return names
}
const enclosingVarName = (ts: TsModule, node: TsNode): string => {
  const p = node.parent
  return p !== undefined && ts.isVariableDeclaration(p) && ts.isIdentifier(p.name) ? p.name.text : ""
}
const isControlSqlAwait = (ts: TsModule, aw: AwaitNode): boolean => {
  const inner = unwrapExpr(ts, aw.expression)
  return ts.isCallExpression(inner) && isControlSql(ts, inner)
}
const isReadHit = (ctx: ExtractCtx, aw: AwaitNode, text: string): boolean =>
  !WRITE_SQL_RE.test(text) && !isControlSqlAwait(ctx.ts, aw) && callNamesIn(ctx.ts, aw).some((n) => READ_METHODS.has(n))
const toReadHit = (ctx: ExtractCtx, aw: AwaitNode): ReadHit | undefined => {
  const text = nodeText(ctx, aw)
  if (!isReadHit(ctx, aw, text)) return undefined
  const varName = enclosingVarName(ctx.ts, aw)
  return { varName, pos: aw.getStart(ctx.sf), node: aw, hasResource: RESOURCE_RE.test(text) || RESOURCE_RE.test(varName) }
}
const isWriteCallText = (ts: TsModule, aw: AwaitNode, text: string): boolean => callNamesIn(ts, aw).some((n) => WRITE_METHODS.has(n)) || WRITE_SQL_RE.test(text)
const touchesSpendResource = (text: string): boolean => RESOURCE_RE.test(text) || /\b(?:decrement|increment)\b/.test(text)
const toWriteHit = (ctx: ExtractCtx, aw: AwaitNode): WriteHit | undefined => {
  const text = nodeText(ctx, aw)
  return isWriteCallText(ctx.ts, aw, text) && touchesSpendResource(text) ? { pos: aw.getStart(ctx.sf), text, node: aw } : undefined
}
const condMatchesRead = (cond: string, read: ReadHit): boolean => read.hasResource || (read.varName.length > 0 && cond.includes(read.varName))
const isMatchingIfCond = (cond: string, read: ReadHit): boolean => CMP_OP_RE.test(cond) && RESOURCE_RE.test(cond) && condMatchesRead(cond, read)
const isResourceCheckIf = (ctx: ExtractCtx, n: TsNode, read: ReadHit): number | undefined =>
  ctx.ts.isIfStatement(n) && isMatchingIfCond(nodeText(ctx, n.expression), read) ? n.getStart(ctx.sf) : undefined
const txFallbackGuard = (inTx: boolean): DbGuardMode => (inTx ? "SerializableTx" : "Unguarded")
const detectGuardMode = (readText: string, writeText: string, inTx: boolean): DbGuardMode => {
  if (/\bFOR\s+UPDATE\b/i.test(`${readText}\n${writeText}`)) return "RowLockForUpdate"
  if (GUARD_VERSION_RE.test(writeText)) return "OptimisticVersion"
  return GUARD_ATOMIC_RE.test(writeText) ? "AtomicConditional" : txFallbackGuard(inTx)
}
const collectAwaits = (ctx: ExtractCtx, body: TsNode): readonly AwaitNode[] => {
  const out: AwaitNode[] = []
  walkLocal(ctx.ts, body, (n) => {
    if (ctx.ts.isAwaitExpression(n)) out.push(n)
  })
  return out
}
const updateFirstPos = (cur: number | undefined, pos: number | undefined, minPos: number): number | undefined => {
  if (cur !== undefined || pos === undefined) return cur
  return pos > minPos ? pos : undefined
}
const firstCheckAfter = (ctx: ExtractCtx, body: TsNode, read: ReadHit): number | undefined => {
  let found: number | undefined
  walkLocal(ctx.ts, body, (n) => {
    found = updateFirstPos(found, isResourceCheckIf(ctx, n, read), read.pos)
  })
  return found
}
const toctouMessage = (subject: string, guardMode: DbGuardMode): string =>
  guardMode !== "Unguarded"
    ? `Concurrent spend check on "${subject}" is protected by ${guardMode}.`
    : `TOCTOU double-spend on "${subject}": read, check, and update run without a transaction or atomic WHERE guard.`
const toctouCe = (safe: boolean): { readonly counterexample?: string } =>
  safe ? {} : { counterexample: "Initial balance 100; requests A=70 and B=70 both read 100, pass check, and update balance to -40." }
const emitToctou = (ctx: ExtractCtx, readText: string, write: WriteHit, inTx: boolean): void => {
  const guardMode = detectGuardMode(readText, write.text, inTx)
  const safe = guardMode !== "Unguarded"
  const subject = readText.match(RESOURCE_RE)?.[0] ?? "balance"
  pushOb(ctx, { ruleId: "db/toctou-double-spend", subject, safe, guardMode, message: toctouMessage(subject, guardMode), ...toctouCe(safe) }, write.node)
}
const findToctouWrite = (ctx: ExtractCtx, awaits: readonly AwaitNode[], checkPos: number): WriteHit | undefined =>
  awaits.map((a) => toWriteHit(ctx, a)).find((w) => w !== undefined && w.pos > checkPos)
const findToctouForRead = (ctx: ExtractCtx, body: TsNode, awaits: readonly AwaitNode[], read: ReadHit): { readonly read: ReadHit; readonly write: WriteHit } | undefined => {
  const checkPos = firstCheckAfter(ctx, body, read)
  const write = checkPos === undefined ? undefined : findToctouWrite(ctx, awaits, checkPos)
  return write === undefined ? undefined : { read, write }
}
const matchToctouTriple = (ctx: ExtractCtx, fn: FnNode, body: TsNode): void => {
  const awaits = collectAwaits(ctx, body)
  const reads = awaits.map((a) => toReadHit(ctx, a)).filter((r): r is ReadHit => r !== undefined)
  const hit = reads.map((r) => findToctouForRead(ctx, body, awaits, r)).find((h) => h !== undefined)
  if (hit !== undefined) emitToctou(ctx, nodeText(ctx, hit.read.node), hit.write, isTransactionCallback(ctx.ts, fn))
}
const checkToctouInFn = (ctx: ExtractCtx, fn: FnNode): void => {
  if (isAsyncFn(ctx.ts, fn) && fn.body !== undefined) matchToctouTriple(ctx, fn, fn.body)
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
const hasIdempotencyGuard = (ctx: ExtractCtx, body: TsNode): boolean => {
  const text = nodeText(ctx, body)
  return IDEMPOTENT_RE.test(text) || IDEMPOTENT_LOOKUP_RE.test(text) || hasNxIdempotency(ctx, body)
}
const webhookMessage = (subject: string, safe: boolean): string =>
  safe
    ? `Webhook/job handler "${subject}" checks or records an idempotency/event ID.`
    : `Webhook/job handler "${subject}" mutates state without checking or recording an event/idempotency ID.`
const webhookCe = (safe: boolean): { readonly counterexample?: string } =>
  safe ? {} : { counterexample: "Redelivering the same eventId applies the stateful effect twice (effectsApplied == 2)." }
const emitWebhookOb = (ctx: ExtractCtx, fn: FnNode, body: TsNode): void => {
  const safe = hasIdempotencyGuard(ctx, body)
  const subject = fnDisplayName(ctx, fn) || "webhook"
  pushOb(ctx, { ruleId: "db/webhook-non-idempotent", subject, safe, message: webhookMessage(subject, safe), ...webhookCe(safe) }, fn)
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
  pushOb(ctx, { ruleId: "db/lock-unreleased", subject, safe, releaseOnNormalOnly, message: lockMessage(subject, safe), ...lockCe(safe) }, node)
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
