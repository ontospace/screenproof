// TypeScript AST extractor for database transaction, TOCTOU, webhook idempotency, and distributed lock obligations.
import { forEachChildAsync } from "../../lang/ts/async"
import { getCachedAst, lineOf, unwrapExpr, type SharedAstCache, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "../../verify/ast-utils"
import { createDataflowProgram, type DataflowProgram } from "../../verify/ts-dataflow"
import { enclosingResourceFunction, lowerResourceFlow, type ResourceFlow } from "./resource-flow"
import { nodeKey } from "./source-identity"
import { findToctouMatches, type DbGuardMode, type ToctouFacts } from "./toctou-extract"
import { sqlOperationsOf } from "./toctou-sql"
import { lowerSql } from "./sql-ir"
import { lowerWebhookModel, type HookModel } from "./webhook-model"
import { calleeName, isStrLit as isStringLike, MUTATION_METHODS } from "./webhook-cfg"

export type { DbGuardMode, ToctouFacts }

export type DbRuleId = "db/transaction-leak" | "db/toctou-double-spend" | "db/webhook-non-idempotent" | "db/lock-unreleased"

export const DB_RULE_IDS: readonly DbRuleId[] = ["db/transaction-leak", "db/toctou-double-spend", "db/webhook-non-idempotent", "db/lock-unreleased"]

export interface DbObligation {
  readonly ruleId: DbRuleId
  readonly file: string
  readonly line: number
  readonly subject: string
  readonly guardMode?: DbGuardMode
  readonly toctouFacts?: ToctouFacts
  /** Unmodeled constructs on the read -> check -> write path; the verdict must stay inconclusive. */
  readonly unmodeled?: readonly string[]
  readonly queryAfterEnd?: boolean
  readonly resource?: ResourceFlow
  readonly resourceSite?: string
  readonly webhookModel?: HookModel
}

type FnNode = import("../../lang/ts").FunctionLikeDeclaration
type CallNode = import("../../lang/ts").CallExpression
interface ExtractCtx {
  readonly ts: TsModule
  readonly sf: TsSourceFile
  readonly file: string
  readonly obs: DbObligation[]
  readonly prog?: DataflowProgram
  readonly resources: Map<TsNode, Map<"lock" | "transaction", ResourceFlow | undefined>>
}

const DB_IMPORT_RE = /["'](?:drizzle-orm(?:\/[^"']*)?|@prisma\/client|prisma|pg|mysql2(?:\/[^"']*)?|ioredis|stripe|bullmq)["']/
const DB_SQL_METHOD_CUE_RE = /\.(?:query|execute|\$queryRaw(?:Unsafe)?|\$executeRaw(?:Unsafe)?)\s*(?:<[^>\n]{0,80}>)?\s*[(`]/
const DB_SQL_STMT_CUE_RE = /\b(?:SELECT\s+[^;]{1,120}\bFROM\b|UPDATE\s+["'`]?[a-zA-Z_]\w*(?:\.[a-zA-Z_]\w*)?["'`]?\s+SET\b|INSERT\s+INTO\b|DELETE\s+FROM\b)/i
const DB_DRIZZLE_CUE_RE = /\.\s*select\s*\([^)]*\)\s*\.\s*from\s*\(|\.\s*update\s*\([^)]*\)\s*\.\s*set\s*\(/
const WEBHOOK_NAME_RE = /(?:webhook|processJob|handleJob|handleEvent|onWebhook|consumeJob|stripeHandler)/i
const TX_START_NAMES = new Set(["startTransaction", "beginTransaction", "begin"])
const SQL_METHODS = new Set(["query", "execute", "sql"])

/** Fast predicate checking whether source text imports a database package or performs SQL/Drizzle operations. */
export const hasDbImportCue = (code: string): boolean =>
  DB_IMPORT_RE.test(code) || DB_DRIZZLE_CUE_RE.test(code) || (DB_SQL_METHOD_CUE_RE.test(code) && DB_SQL_STMT_CUE_RE.test(code))

const isFn = (ts: TsModule, n: TsNode): n is FnNode => ts.isArrowFunction(n) || ts.isFunctionExpression(n) || ts.isFunctionDeclaration(n) || ts.isMethodDeclaration(n)
const isAsyncFn = (ts: TsModule, fn: FnNode): boolean => fn.modifiers?.some((m) => m.kind === ts.SyntaxKind.AsyncKeyword) === true
const nodeText = (ctx: ExtractCtx, n: TsNode): string => n.getText(ctx.sf)
const unwrapLiteral = (ts: TsModule, inner: TsExpression): string | undefined => (isStringLike(ts, inner) ? inner.text : undefined)
const literalText = (ts: TsModule, arg: TsExpression | undefined): string | undefined => (arg === undefined ? undefined : unwrapLiteral(ts, unwrapExpr(ts, arg)))
const firstSqlText = (ts: TsModule, call: CallNode): string | undefined => {
  const name = calleeName(ts, call)
  return name !== undefined && SQL_METHODS.has(name) ? literalText(ts, call.arguments[0]) : undefined
}
const isTaggedBegin = (ts: TsModule, n: TsNode): boolean => {
  if (!ts.isTaggedTemplateExpression(n) || !ts.isNoSubstitutionTemplateLiteral(n.template)) return false
  const lowering = lowerSql({ sql: n.template.text, dialect: "postgresql" })
  return lowering.status === "statement" && lowering.statement.kind === "begin"
}
/** A literal SQL call that changes data, or whose text the parser rejects. */
const isSqlMutation = (ts: TsModule, call: CallNode): boolean => {
  const sql = firstSqlText(ts, call)
  if (sql === undefined) return false
  const lowering = lowerSql({ sql, dialect: "postgresql" })
  return lowering.status === "unparsed" || (lowering.status !== "fragment" && lowering.writes.length > 0)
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
// ---- 1. Transaction lifecycle (db/transaction-leak) ----

const isTxStartName = (name: string | undefined): boolean => name !== undefined && TX_START_NAMES.has(name)
// These readers select candidates only. Each model lowers the text again with the dialect of its client.
const command = (ts: TsModule, call: CallNode) => {
  const lowering = sqlOperationsOf(ts, call, "postgresql")[0]?.lowering
  return lowering?.status === "statement" ? lowering.statement.kind : undefined
}
const isTxStartCallExpr = (ts: TsModule, call: CallNode): boolean => isTxStartName(calleeName(ts, call)) || command(ts, call) === "begin"
const isTxStartCall = (ts: TsModule, n: TsNode): boolean => {
  if (isTaggedBegin(ts, n)) return true
  return ts.isCallExpression(n) && isTxStartCallExpr(ts, n)
}
const isTerminalSql = (ts: TsModule, call: CallNode): boolean => {
  const kind = command(ts, call)
  return kind === "commit" || kind === "rollback"
}
const isControlSql = (ts: TsModule, call: CallNode): boolean => command(ts, call) === "begin" || isTerminalSql(ts, call)
const txSubject = (ctx: ExtractCtx, node: TsNode): string => {
  const name = ctx.ts.isCallExpression(node) ? calleeName(ctx.ts, node) : undefined
  return name ?? "BEGIN"
}
const resourceAt = async (ctx: ExtractCtx, node: TsNode, mode: "lock" | "transaction"): Promise<ResourceFlow | undefined> => {
  if (ctx.prog === undefined) return undefined
  const fn = enclosingResourceFunction(ctx.prog, node)
  if (fn === undefined) return undefined
  const existing = ctx.resources.get(fn) ?? new Map<"lock" | "transaction", ResourceFlow | undefined>()
  ctx.resources.set(fn, existing)
  if (!existing.has(mode)) existing.set(mode, await lowerResourceFlow(ctx.prog, fn, mode))
  return existing.get(mode)
}
const enclosingVarName = (ts: TsModule, node: TsNode): string => {
  const p = node.parent
  return p !== undefined && ts.isVariableDeclaration(p) && ts.isIdentifier(p.name) ? p.name.text : ""
}
const checkToctouInFn = async (ctx: ExtractCtx, fn: FnNode): Promise<void> => {
  if (!isAsyncFn(ctx.ts, fn) || fn.body === undefined) return
  for (const match of await findToctouMatches(ctx.ts, ctx.sf, fn, (call) => isControlSql(ctx.ts, call), ctx.prog)) {
    const unmodeled = match.unmodeled.length > 0 ? { unmodeled: match.unmodeled } : {}
    pushOb(
      ctx,
      {
        ruleId: "db/toctou-double-spend",
        subject: match.field,
        guardMode: match.guardMode,
        toctouFacts: match.facts,
        ...unmodeled,
      },
      match.writeNode
    )
  }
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
const isMutationCall = (ctx: ExtractCtx, n: TsNode): boolean => ctx.ts.isCallExpression(n) && (isMutationName(calleeName(ctx.ts, n)) || isSqlMutation(ctx.ts, n))

const emitWebhookOb = async (ctx: ExtractCtx, fn: FnNode): Promise<void> => {
  const subject = fnDisplayName(ctx, fn) || "webhook"
  const webhookModel = ctx.prog !== undefined ? await lowerWebhookModel(ctx.prog, fn) : undefined
  pushOb(ctx, { ruleId: "db/webhook-non-idempotent", subject, webhookModel }, fn)
}
const checkWebhookInFn = async (ctx: ExtractCtx, fn: FnNode): Promise<void> => {
  const body = fn.body
  if (body === undefined || !isWebhookHandler(ctx, fn, body)) return
  const transactionMutates = (n: TsNode): boolean =>
    ctx.ts.isCallExpression(n) &&
    ["transaction", "$transaction"].includes(calleeName(ctx.ts, n) ?? "") &&
    n.arguments.some((arg) => isFn(ctx.ts, arg) && containsMatch(ctx.ts, arg.body, (op) => isMutationCall(ctx, op)))
  if (containsMatch(ctx.ts, body, (n) => isMutationCall(ctx, n) || transactionMutates(n))) await emitWebhookOb(ctx, fn)
}

// ---- 4. Distributed lock release (db/lock-unreleased) ----

const isNxOptionArg = (ts: TsModule, a: TsExpression): boolean =>
  literalText(ts, a)?.toUpperCase() === "NX" || (ts.isObjectLiteralExpression(a) && /\bnx\s*:\s*true\b/i.test(a.getText()))
const hasNxArg = (ts: TsModule, args: readonly TsExpression[]): boolean => args.some((a) => isNxOptionArg(ts, a))
const isRedisNxCall = (ts: TsModule, n: TsNode): boolean => ts.isCallExpression(n) && calleeName(ts, n) === "set" && hasNxArg(ts, n.arguments.slice(2))
const isAcquireName = (name: string | undefined): boolean => name === "acquireLock" || name === "acquire"
const isLockAcquireCall = (ts: TsModule, n: TsNode): boolean => ts.isCallExpression(n) && (isAcquireName(calleeName(ts, n)) || isRedisNxCall(ts, n))
const lockSubject = (ctx: ExtractCtx, node: TsNode): string => {
  const name = ctx.ts.isCallExpression(node) ? calleeName(ctx.ts, node) : undefined
  return name ?? "lock"
}

// A SQL commit ends a transaction, not the physical connection. Follow the
// lowered client identity across scopes, branches and aliases. Generate a
// client-lifetime obligation for later queries on each released connection.
// Path feasibility and ownership are decided in the solver, never here.
const queryLifetimes = (ctx: ExtractCtx): void => {
  const emitted = new Set<string>()
  for (const models of ctx.resources.values()) {
    const resource = models.get("transaction")
    if (!resource) continue
    for (const path of resource.paths) {
      const drops = new Set<string>()
      for (const op of path.ops) {
        if (op.kind === "drop") drops.add(op.key)
        if (op.kind === "query" && drops.has(op.key) && !emitted.has(op.site)) {
          emitted.add(op.site)
          ctx.obs.push({ ruleId: "db/transaction-leak", file: ctx.file, line: op.line, subject: "query", queryAfterEnd: true, resource, resourceSite: op.site })
        }
      }
    }
  }
}
const visitTxAndLock = async (ctx: ExtractCtx, node: TsNode): Promise<void> => {
  if (isTxStartCall(ctx.ts, node)) {
    pushOb(
      ctx,
      { ruleId: "db/transaction-leak", subject: txSubject(ctx, node), queryAfterEnd: false, resource: await resourceAt(ctx, node, "transaction"), resourceSite: nodeKey(node) },
      node
    )
  }
  if (ctx.ts.isCallExpression(node) && calleeName(ctx.ts, node) === "release") await resourceAt(ctx, node, "transaction")
  if (isLockAcquireCall(ctx.ts, node)) {
    pushOb(ctx, { ruleId: "db/lock-unreleased", subject: lockSubject(ctx, node), resource: await resourceAt(ctx, node, "lock"), resourceSite: nodeKey(node) }, node)
  }
}
const visitFn = async (ctx: ExtractCtx, node: FnNode): Promise<void> => {
  await checkToctouInFn(ctx, node)
  await checkWebhookInFn(ctx, node)
}
const visitNode = async (ctx: ExtractCtx, node: TsNode): Promise<void> => {
  await visitTxAndLock(ctx, node)
  if (isFn(ctx.ts, node)) await visitFn(ctx, node)
}
const runAnalysis = async (ctx: ExtractCtx): Promise<readonly DbObligation[]> => {
  const walk = async (n: TsNode): Promise<void> => {
    await visitNode(ctx, n)
    await forEachChildAsync(n, walk)
  }
  await walk(ctx.sf)
  queryLifetimes(ctx)
  return ctx.obs
}

/** Extract database transaction, TOCTOU, webhook idempotency, and distributed lock obligations from a TS/JS source file. */
export const extractDbObligationsFromCodeFile = async (
  ts: TsModule,
  astCache: SharedAstCache | undefined,
  filePath: string,
  code: string,
  existingSf?: TsSourceFile,
  prog?: DataflowProgram
): Promise<readonly DbObligation[]> => {
  const p = prog ?? (await createDataflowProgram(ts, [{ path: filePath, code }]))
  const progSf = p.getSourceFile(filePath)
  const sf = progSf ?? existingSf ?? (await getCachedAst(ts, astCache, filePath, code))
  return await runAnalysis({ ts, sf, file: filePath, obs: [], resources: new Map(), ...(progSf !== undefined ? { prog: p } : {}) })
}
