// Shared types, constants, AST helpers, and transaction-escape checks for Prisma obligation extraction.
import { lineOf, unwrapExpr, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "../../verify/ast-utils"
import { lowerBodyToCfg, type CfgLowering } from "../../verify/symbolic-cfg"
import { isSerializableOptsExpr } from "../db/toctou-extract"
import { lookupPrismaModel, type PrismaModelSchema, type PrismaSchemaInfo } from "./schema"

export type PrismaRuleId = "prisma/tx-client-escape" | "prisma/tenant-scope-missing" | "prisma/find-then-create-race" | "prisma/sensitive-field-leak"
export const PRISMA_RULE_IDS: readonly PrismaRuleId[] = ["prisma/tx-client-escape", "prisma/tenant-scope-missing", "prisma/find-then-create-race", "prisma/sensitive-field-leak"]
export type TenantScopeMode = "UnscopedTenant" | "TenantScopedField" | "CompositeUniqueWithTenant"
export type CreateConcurrencyMode = "UnguardedFindThenCreate" | "AtomicUpsert" | "SerializableTransaction" | "UniqueConstraintRetry"
export type FieldProjectionMode = "FullModelReturn" | "SelectExcludesSensitive" | "OmitExcludesSensitive" | "MappedSafeReturn"
export type ProjectionKind = "select" | "omit" | "destructure" | "full"

export interface PrismaObligation {
  readonly ruleId: PrismaRuleId
  readonly file: string
  readonly line: number
  readonly subject: string
  readonly safe: boolean
  readonly inconclusive?: boolean
  readonly message: string
  readonly counterexample?: string
  readonly tenantScopeMode?: TenantScopeMode
  readonly createMode?: CreateConcurrencyMode
  readonly projectionMode?: FieldProjectionMode
  readonly sensitiveCount?: number
  readonly cfg?: CfgLowering
  readonly whereKeys?: readonly string[]
  readonly tenantFields?: readonly string[]
  readonly compositeKeys?: readonly string[]
  readonly sensitiveFields?: readonly string[]
  readonly projectedFields?: readonly string[]
  readonly projectionKind?: ProjectionKind
}

export type FnNode = import("typescript").FunctionLikeDeclaration
export type CallNode = import("typescript").CallExpression
export type ObjNode = import("typescript").ObjectLiteralExpression
export type PropNode = import("typescript").ObjectLiteralElementLike
export type PatNode = import("typescript").ObjectBindingPattern
type PropAccess = import("typescript").PropertyAccessExpression
export type ExtractCtx = {
  readonly ts: TsModule
  readonly sf: TsSourceFile
  readonly lines: readonly string[]
  readonly file: string
  readonly schema: PrismaSchemaInfo | undefined
  readonly obs: PrismaObligation[]
}
export type PrismaCall = { readonly node: CallNode; readonly clientText: string; readonly model: string; readonly method: string }
export type ModelCall = { readonly call: PrismaCall; readonly model: PrismaModelSchema }
export type FindBinding = { readonly varName: string; readonly call: PrismaCall; readonly pos: number }
type TxInfo = { readonly call: CallNode; readonly outerText: string; readonly cb: FnNode; readonly cbParam: string }
type TxScanState = { usedTx: boolean; escaped: number }

export const PRISMA_CUE_RE =
  /["'](?:@prisma\/client|prisma)(?:\/[^"']*)?["']|\bPrismaClient\b|\.\$transaction\s*\(|\b(?:prisma|db)\.[a-z]\w*\.(?:findUnique|findFirst|findMany|create|update|upsert|delete)/
const PRISMA_MODEL_METHOD_RE = /^(?:find(?:Unique|First)(?:OrThrow)?|findMany|create(?:Many(?:AndReturn)?)?|update(?:Many)?|upsert|delete(?:Many)?|count|aggregate|groupBy)$/
const PRISMA_RAW_METHOD_RE = /^\$(?:executeRaw|queryRaw)(?:Unsafe)?$/
const TX_METHOD_RE = /^\$transaction$/
const KNOWN_OUTER_CLIENTS = new Set(["prisma", "db", "this.prisma", "this.db"])
const IGNORE_COMMENT_RE = /\bscreenproof-ignore\b/i

export const isFn = (ts: TsModule, n: TsNode): n is FnNode => ts.isArrowFunction(n) || ts.isFunctionExpression(n) || ts.isFunctionDeclaration(n) || ts.isMethodDeclaration(n)
const normText = (ctx: ExtractCtx, n: TsNode): string => n.getText(ctx.sf).replace(/\s+/g, "")
export const unwrapAll = (ts: TsModule, e: TsExpression): TsExpression => {
  let cur = unwrapExpr(ts, e)
  while (ts.isAwaitExpression(cur)) cur = unwrapExpr(ts, cur.expression)
  return cur
}
export const pushOb = (ctx: ExtractCtx, ob: Omit<PrismaObligation, "file" | "line">, node: TsNode): void => {
  ctx.obs.push({ ...ob, file: ctx.file, line: lineOf(ctx.sf, node) })
}
export const optCe = (safe: boolean, text: string): { readonly counterexample?: string } => (safe ? {} : { counterexample: text })
export const propKeyName = (ts: TsModule, prop: PropNode): string | undefined => {
  if (prop.name === undefined) return undefined
  if (ts.isIdentifier(prop.name)) return prop.name.text
  return ts.isStringLiteral(prop.name) ? prop.name.text : undefined
}
export const propInitExpr = (ts: TsModule, prop: PropNode): TsExpression | undefined => {
  if (ts.isPropertyAssignment(prop)) return unwrapExpr(ts, prop.initializer)
  return ts.isShorthandPropertyAssignment(prop) ? prop.name : undefined
}
export const objPropExpr = (ts: TsModule, obj: ObjNode, key: string): TsExpression | undefined => {
  const prop = obj.properties.find((p) => propKeyName(ts, p) === key)
  return prop === undefined ? undefined : propInitExpr(ts, prop)
}
export const hasSpreadProp = (ts: TsModule, obj: ObjNode): boolean => obj.properties.some((p) => ts.isSpreadAssignment(p))
export const isKeywordKind = (expr: TsExpression | undefined, kind: import("typescript").SyntaxKind): boolean => expr !== undefined && expr.kind === kind

const lineCommentText = (line: string): string => {
  const slash = line.indexOf("//")
  if (slash !== -1) return line.slice(slash)
  const block = line.indexOf("/*")
  return block !== -1 ? line.slice(block) : ""
}
const commentAtLine = (ctx: ExtractCtx, lineNum: number): string => lineCommentText(ctx.lines[lineNum - 1] ?? "")
const leadingComments = (ctx: ExtractCtx, node: TsNode): string =>
  (ctx.ts.getLeadingCommentRanges(ctx.sf.text, node.getFullStart()) ?? []).map((r) => ctx.sf.text.slice(r.pos, r.end)).join("\n")
export const hasIgnoreComment = (ctx: ExtractCtx, node: TsNode): boolean => {
  const line = lineOf(ctx.sf, node)
  return IGNORE_COMMENT_RE.test(`${commentAtLine(ctx, line)}\n${commentAtLine(ctx, line - 1)}\n${leadingComments(ctx, node)}`)
}
export const eitherIgnored = (ctx: ExtractCtx, a: TsNode, b: TsNode): boolean => hasIgnoreComment(ctx, a) || hasIgnoreComment(ctx, b)
export const findAncestor = (node: TsNode, pred: (n: TsNode) => boolean): TsNode | undefined => {
  let cur: TsNode | undefined = node.parent
  while (cur !== undefined) {
    if (pred(cur)) return cur
    cur = cur.parent
  }
  return undefined
}
export const hasTenantBypass = (ctx: ExtractCtx, node: TsNode): boolean => hasIgnoreComment(ctx, node)
export const walkLocal = (ts: TsModule, root: TsNode, visit: (n: TsNode) => void): void => {
  const step = (n: TsNode): void => {
    if (n !== root && isFn(ts, n)) return
    visit(n)
    ts.forEachChild(n, step)
  }
  step(root)
}

const asPropAccess = (ts: TsModule, expr: TsExpression, re: RegExp): PropAccess | undefined => {
  const inner = unwrapExpr(ts, expr)
  return ts.isPropertyAccessExpression(inner) && re.test(inner.name.text) ? inner : undefined
}
const buildModelCall = (ctx: ExtractCtx, node: CallNode, expr: PropAccess): PrismaCall | undefined => {
  const base = unwrapExpr(ctx.ts, expr.expression)
  if (!ctx.ts.isPropertyAccessExpression(base)) return undefined
  return base.name.text.startsWith("$") ? undefined : { node, clientText: normText(ctx, base.expression), model: base.name.text, method: expr.name.text }
}
export const parsePrismaCall = (ctx: ExtractCtx, node: TsNode): PrismaCall | undefined => {
  if (!ctx.ts.isCallExpression(node)) return undefined
  const expr = asPropAccess(ctx.ts, node.expression, PRISMA_MODEL_METHOD_RE)
  return expr === undefined ? undefined : buildModelCall(ctx, node, expr)
}
const parsePrismaRawCall = (ctx: ExtractCtx, node: TsNode): { readonly node: CallNode; readonly clientText: string; readonly method: string } | undefined => {
  if (!ctx.ts.isCallExpression(node)) return undefined
  const expr = asPropAccess(ctx.ts, node.expression, PRISMA_RAW_METHOD_RE)
  return expr === undefined ? undefined : { node, clientText: normText(ctx, expr.expression), method: expr.name.text }
}

const txParamInfo = (ts: TsModule, cb: FnNode): { readonly cb: FnNode; readonly cbParam: string } | undefined => {
  const param0 = cb.parameters[0]?.name
  return param0 !== undefined && ts.isIdentifier(param0) ? { cb, cbParam: param0.text } : undefined
}
const txCallbackInfo = (ts: TsModule, arg0: TsExpression | undefined): { readonly cb: FnNode; readonly cbParam: string } | undefined =>
  arg0 !== undefined && isFn(ts, arg0) ? txParamInfo(ts, arg0) : undefined
const isTxCall = (ctx: ExtractCtx, node: TsNode): TxInfo | undefined => {
  if (!ctx.ts.isCallExpression(node)) return undefined
  const expr = asPropAccess(ctx.ts, node.expression, TX_METHOD_RE)
  if (expr === undefined) return undefined
  const info = txCallbackInfo(ctx.ts, node.arguments[0])
  return info === undefined ? undefined : { call: node, outerText: normText(ctx, expr.expression), ...info }
}
const isSerializableTxCbNode = (ctx: ExtractCtx, cur: TsNode): boolean => {
  if (!isFn(ctx.ts, cur) || cur.parent === undefined) return false
  const tx = isTxCall(ctx, cur.parent)
  if (tx === undefined || tx.cb !== cur) return false
  return tx.call.arguments.slice(1).some((a) => isSerializableOptsExpr(ctx.ts, a, tx.call))
}
export const isInTxCallback = (ctx: ExtractCtx, node: TsNode): boolean => findAncestor(node, (cur) => isSerializableTxCbNode(ctx, cur)) !== undefined
const isEscapedClient = (clientText: string, outerText: string, cbParam: string): boolean =>
  clientText !== cbParam && (clientText === outerText || KNOWN_OUTER_CLIENTS.has(clientText))

const emitTxEscape = (ctx: ExtractCtx, node: CallNode, label: string, outer: string, cbParam: string, cfg: CfgLowering): void => {
  if (hasIgnoreComment(ctx, node)) return
  const msg = `Operation "${label}" inside $transaction uses outer client "${outer}" instead of "${cbParam}".`
  const ce = `Transaction callback uses "${cbParam}", but "${label}" runs on "${outer}"; on rollback this operation is not undone.`
  pushOb(ctx, { ruleId: "prisma/tx-client-escape", subject: label, safe: false, message: msg, counterexample: ce, cfg }, node)
}
const recordTxTarget = (ctx: ExtractCtx, node: CallNode, clientText: string, label: string, tx: TxInfo, state: TxScanState, cfg: CfgLowering): void => {
  if (clientText === tx.cbParam) state.usedTx = true
  else if (isEscapedClient(clientText, tx.outerText, tx.cbParam)) {
    state.escaped += 1
    emitTxEscape(ctx, node, label, clientText, tx.cbParam, cfg)
  }
}
const checkTxBodyNode = (ctx: ExtractCtx, n: TsNode, tx: TxInfo, state: TxScanState, cfg: CfgLowering): void => {
  const pCall = parsePrismaCall(ctx, n)
  if (pCall !== undefined) return recordTxTarget(ctx, pCall.node, pCall.clientText, `${pCall.clientText}.${pCall.model}.${pCall.method}`, tx, state, cfg)
  const raw = parsePrismaRawCall(ctx, n)
  if (raw !== undefined) recordTxTarget(ctx, raw.node, raw.clientText, `${raw.clientText}.${raw.method}`, tx, state, cfg)
}
const emitTxSafeIfClean = (ctx: ExtractCtx, call: CallNode, tx: TxInfo, state: TxScanState, cfg: CfgLowering): void => {
  if (!state.usedTx || state.escaped !== 0) return
  pushOb(
    ctx,
    {
      ruleId: "prisma/tx-client-escape",
      subject: `${tx.outerText}.$transaction`,
      safe: true,
      message: `All operations inside ${tx.outerText}.$transaction use callback client "${tx.cbParam}".`,
      cfg,
    },
    call
  )
}
const txEscapeClassifier = (ctx: ExtractCtx, tx: TxInfo) => ({
  classifyNode: (ts: TsModule, sf: TsSourceFile, n: TsNode) => {
    const p = parsePrismaCall(ctx, n)
    if (p !== undefined && isEscapedClient(p.clientText, tx.outerText, tx.cbParam))
      return [{ kind: "event" as const, event: "tx-escape" as const, line: lineOf(sf, n), label: `${p.clientText}.${p.model}.${p.method}` }]
    const r = parsePrismaRawCall(ctx, n)
    if (r !== undefined && isEscapedClient(r.clientText, tx.outerText, tx.cbParam))
      return [{ kind: "event" as const, event: "tx-escape" as const, line: lineOf(sf, n), label: `${r.clientText}.${r.method}` }]
    return []
  },
})
export const checkTxClientEscape = (ctx: ExtractCtx, call: CallNode): void => {
  const tx = isTxCall(ctx, call)
  if (tx === undefined || tx.cb.body === undefined) return
  const cfg = lowerBodyToCfg(ctx.ts, ctx.sf, tx.cb.body, txEscapeClassifier(ctx, tx))
  const state: TxScanState = { usedTx: false, escaped: 0 }
  walkLocal(ctx.ts, tx.cb.body, (n) => checkTxBodyNode(ctx, n, tx, state, cfg))
  emitTxSafeIfClean(ctx, call, tx, state, cfg)
}

export const exprMentionsIdent = (ts: TsModule, root: TsNode, ident: string): boolean => {
  const hit = { found: false }
  const visit = (n: TsNode): void => {
    if (hit.found) return
    if (ts.isIdentifier(n) && n.text === ident) hit.found = true
    else ts.forEachChild(n, visit)
  }
  visit(root)
  return hit.found
}
const isIdentVarDecl = (
  ts: TsModule,
  n: TsNode
): n is import("typescript").VariableDeclaration & { readonly name: import("typescript").Identifier; readonly initializer: TsExpression } =>
  ts.isVariableDeclaration(n) && ts.isIdentifier(n.name) && n.initializer !== undefined
export const findVarBinding = (ctx: ExtractCtx, node: TsNode, filter: (p: PrismaCall) => boolean): FindBinding | undefined => {
  if (!isIdentVarDecl(ctx.ts, node)) return undefined
  const call = parsePrismaCall(ctx, unwrapAll(ctx.ts, node.initializer))
  return call !== undefined && filter(call) ? { varName: node.name.text, call, pos: node.getStart(ctx.sf) } : undefined
}
export const resolveModelCall = (ctx: ExtractCtx, call: PrismaCall): ModelCall | undefined => {
  const model = lookupPrismaModel(ctx.schema, call.model)
  return model === undefined || model.sensitiveFields.length === 0 ? undefined : { call, model }
}

const isInvalidScalarValue = (ts: TsModule, e: TsExpression): boolean =>
  e.kind === ts.SyntaxKind.NullKeyword || ts.isVoidExpression(e) || (ts.isIdentifier(e) && e.text === "undefined") || ts.isArrayLiteralExpression(e)

const isTrustedInArray = (ctx: ExtractCtx, expr: TsExpression): boolean => {
  const inner = unwrapExpr(ctx.ts, expr)
  if (!ctx.ts.isArrayLiteralExpression(inner) || inner.elements.length === 0) return false
  return inner.elements.every((el) => !ctx.ts.isSpreadElement(el) && isValidTenantFilterValue(ctx, el))
}

const isValidFilterObject = (ctx: ExtractCtx, obj: ObjNode): boolean => {
  if (hasSpreadProp(ctx.ts, obj) || obj.properties.length === 0) return false
  const keys = obj.properties.map((p) => propKeyName(ctx.ts, p))
  if (keys.some((k) => k === undefined || k === "not" || k === "notIn")) return false
  const eqExpr = objPropExpr(ctx.ts, obj, "equals")
  if (eqExpr !== undefined) return keys.every((k) => k === "equals") && isValidTenantFilterValue(ctx, eqExpr)
  const inExpr = objPropExpr(ctx.ts, obj, "in")
  if (inExpr !== undefined) return keys.every((k) => k === "in") && isTrustedInArray(ctx, inExpr)
  return false
}

/** Validate that a Prisma tenant filter value is neither nullish, negated, spread, nor an untrusted array. */
export const isValidTenantFilterValue = (ctx: ExtractCtx, raw: TsExpression | undefined): boolean => {
  if (raw === undefined) return false
  const e = unwrapExpr(ctx.ts, raw)
  if (isInvalidScalarValue(ctx.ts, e)) return false
  return ctx.ts.isObjectLiteralExpression(e) ? isValidFilterObject(ctx, e) : true
}

/** Validate that a composite unique filter includes valid tenant column values. */
export const isValidCompositeFilter = (ctx: ExtractCtx, raw: TsExpression | undefined, model: PrismaModelSchema, key: string): boolean => {
  if (raw === undefined) return false
  const e = unwrapExpr(ctx.ts, raw)
  if (!ctx.ts.isObjectLiteralExpression(e) || hasSpreadProp(ctx.ts, e)) return false
  const comp = model.compositeUniques.find((c) => c.name === key || c.fields.join("_") === key)
  if (comp === undefined) return false
  const tenantCols = comp.fields.filter((f) => model.tenantFields.includes(f))
  return tenantCols.length > 0 && tenantCols.every((col) => isValidTenantFilterValue(ctx, objPropExpr(ctx.ts, e, col)))
}
