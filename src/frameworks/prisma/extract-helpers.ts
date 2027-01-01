// Shared types, constants, AST helpers, and transaction-escape checks for Prisma obligation extraction.
import { forEachChildAsync, someAsync } from "../../lang/ts/async"
import { lineOf, unwrapExpr, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "../../verify/ast-utils"
import type { DataflowProgram } from "../../verify/ts-dataflow"
import { isSerializableOptsExpr } from "../db/toctou-extract"
import { accessOf, constInitializer, stableAccess } from "../db/source-identity"
import type { RacePlan } from "./race-terms"
import { lowerProjectionFlow, type ProjectionPath } from "./projection-flow"
import type { TenantModel } from "./tenant-model"
import { lookupPrismaModel, type PrismaModelSchema, type PrismaSchemaInfo } from "./schema"

export type PrismaRuleId = "prisma/tx-client-escape" | "prisma/tenant-scope-missing" | "prisma/find-then-create-race" | "prisma/sensitive-field-leak"
export const PRISMA_RULE_IDS: readonly PrismaRuleId[] = ["prisma/tx-client-escape", "prisma/tenant-scope-missing", "prisma/find-then-create-race", "prisma/sensitive-field-leak"]
export type TenantScopeMode = "UnscopedTenant" | "TenantScopedField" | "CompositeUniqueWithTenant"
export type CreateConcurrencyMode = "UnguardedFindThenCreate" | "AtomicUpsert" | "SerializableTransaction" | "UniqueConstraintRetry"
export type FieldProjectionMode = "FullModelReturn" | "SelectExcludesSensitive" | "OmitExcludesSensitive" | "MappedSafeReturn"
export type ProjectionKind = "select" | "omit" | "destructure" | "full"
export type TxIsolationLevel = "none" | "default" | "ReadUncommitted" | "ReadCommitted" | "RepeatableRead" | "Serializable" | "Snapshot"
export type CatchRecoveryAction = "none" | "rethrow" | "return" | "retry-read" | "continue"

export interface PrismaCatchIr {
  readonly present: boolean
  readonly catchParam?: string
  readonly checksCodeEq: boolean
  readonly comparedCode?: string
  readonly recoveryAction: CatchRecoveryAction
  readonly fallsThroughToRethrow: boolean
}
export interface PrismaRaceIr {
  readonly model: string
  readonly findMethod: string
  readonly findVar?: string
  readonly findWhereKeys: readonly string[]
  readonly createDataKeys: readonly string[]
  readonly isUpsert: boolean
  readonly inTransaction: boolean
  readonly txIsolation: TxIsolationLevel
  readonly findUsesTxClient: boolean
  readonly createUsesTxClient: boolean
  readonly guardChecksAbsent: boolean
  readonly catchInfo: PrismaCatchIr
  readonly plan?: RacePlan
}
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
  readonly raceIr?: PrismaRaceIr
  readonly projectionMode?: FieldProjectionMode
  readonly sensitiveCount?: number
  readonly paths?: readonly ProjectionPath[]
  readonly projectionSite?: string
  readonly txClient?: string
  readonly txTarget?: string
  readonly tenantModel?: TenantModel
  readonly incomplete?: string
  readonly whereKeys?: readonly string[]
  readonly tenantFields?: readonly string[]
  readonly compositeKeys?: readonly string[]
  readonly sensitiveFields?: readonly string[]
  readonly projectedFields?: readonly string[]
  readonly projectionKind?: ProjectionKind
}

export type FnNode = import("../../lang/ts").FunctionLikeDeclaration
export type CallNode = import("../../lang/ts").CallExpression
export type ObjNode = import("../../lang/ts").ObjectLiteralExpression
export type PropNode = import("../../lang/ts").ObjectLiteralElementLike
export type PatNode = import("../../lang/ts").ObjectBindingPattern
type PropAccess = import("../../lang/ts").PropertyAccessExpression
export type ExtractCtx = {
  readonly ts: TsModule
  readonly sf: TsSourceFile
  readonly lines: readonly string[]
  readonly file: string
  readonly schema: PrismaSchemaInfo | undefined
  readonly obs: PrismaObligation[]
  readonly prog?: DataflowProgram
}
export type PrismaCall = { readonly node: CallNode; readonly receiver: TsExpression; readonly clientText: string; readonly model: string; readonly method: string }
export type ModelCall = { readonly call: PrismaCall; readonly model: PrismaModelSchema }
export type FindBinding = { readonly varName: string; readonly call: PrismaCall; readonly pos: number }
type TxInfo = { readonly call: CallNode; readonly outerText: string; readonly cb: FnNode; readonly cbParam: string }

export const PRISMA_CUE_RE =
  /["'](?:@prisma\/client|prisma)(?:\/[^"']*)?["']|\bPrismaClient\b|\.\$transaction\s*\(|\b(?:prisma|db)\.[a-z]\w*\.(?:findUnique|findFirst|findMany|create|update|upsert|delete)/
const PRISMA_MODEL_METHOD_RE = /^(?:find(?:Unique|First)(?:OrThrow)?|findMany|create(?:Many(?:AndReturn)?)?|update(?:Many)?|upsert|delete(?:Many)?|count|aggregate|groupBy)$/
const TX_METHOD_RE = /^\$transaction$/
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
export const isKeywordKind = (expr: TsExpression | undefined, kind: import("../../lang/ts").SyntaxKind): boolean => expr !== undefined && expr.kind === kind

export const hasIgnoreComment = (ctx: ExtractCtx, node: TsNode): boolean => {
  const { ts, sf } = ctx
  for (let cur: TsNode | undefined = node; cur !== undefined && !ts.isSourceFile(cur); cur = cur.parent) {
    const ranges = [...(ts.getLeadingCommentRanges(sf.text, cur.getFullStart()) ?? []), ...(ts.getTrailingCommentRanges(sf.text, cur.getEnd()) ?? [])]
    if (ranges.some((range) => IGNORE_COMMENT_RE.test(sf.text.slice(range.pos, range.end)))) return true
    if (ts.isStatement(cur)) return false
  }
  return false
}
export const eitherIgnored = (ctx: ExtractCtx, a: TsNode, b: TsNode): boolean => hasIgnoreComment(ctx, a) || hasIgnoreComment(ctx, b)
export const findAncestor = async (node: TsNode, pred: (n: TsNode) => boolean | Promise<boolean>): Promise<TsNode | undefined> => {
  let cur: TsNode | undefined = node.parent
  while (cur !== undefined) {
    if (await pred(cur)) return cur
    cur = cur.parent
  }
  return undefined
}
export const hasTenantBypass = (ctx: ExtractCtx, node: TsNode): boolean => hasIgnoreComment(ctx, node)
export const walkLocal = async (ts: TsModule, root: TsNode, visit: (n: TsNode) => Promise<unknown>): Promise<void> => {
  const step = async (n: TsNode): Promise<void> => {
    if (n !== root && isFn(ts, n)) return
    await visit(n)
    await forEachChildAsync(n, step)
  }
  await step(root)
}

const asPropAccess = (ts: TsModule, expr: TsExpression, re: RegExp): PropAccess | undefined => {
  const inner = unwrapExpr(ts, expr)
  return ts.isPropertyAccessExpression(inner) && re.test(inner.name.text) ? inner : undefined
}
export const parsePrismaCall = async (ctx: ExtractCtx, node: TsNode): Promise<PrismaCall | undefined> => {
  if (!ctx.ts.isCallExpression(node)) return undefined
  if (ctx.prog === undefined) {
    const expr = asPropAccess(ctx.ts, node.expression, PRISMA_MODEL_METHOD_RE)
    const delegate = expr !== undefined ? unwrapExpr(ctx.ts, expr.expression) : undefined
    return expr !== undefined && delegate !== undefined && ctx.ts.isPropertyAccessExpression(delegate) && !delegate.name.text.startsWith("$")
      ? { node, receiver: delegate.expression, clientText: normText(ctx, delegate.expression), model: delegate.name.text, method: expr.name.text }
      : undefined
  }
  const prog = ctx.prog
  const member = accessOf(prog, node.expression)
  if (member === undefined || !PRISMA_MODEL_METHOD_RE.test(member.key)) return undefined
  const follow = async (raw: TsExpression, seen = new Set<TsExpression>()): Promise<TsExpression> => {
    const expr = unwrapExpr(ctx.ts, raw)
    if (!ctx.ts.isIdentifier(expr) || seen.has(expr)) return expr
    const it = await constInitializer(prog, expr)
    return it !== undefined ? await follow(it, new Set([...seen, expr])) : expr
  }
  const delegate = accessOf(prog, await follow(member.object))
  return delegate !== undefined && !delegate.key.startsWith("$")
    ? { node, receiver: delegate.object, clientText: normText(ctx, delegate.object), model: delegate.key, method: member.key }
    : undefined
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
const parseIsolationName = (raw: string): TxIsolationLevel => {
  const m: Readonly<Record<string, TxIsolationLevel>> = {
    serializable: "Serializable",
    repeatableread: "RepeatableRead",
    readcommitted: "ReadCommitted",
    readuncommitted: "ReadUncommitted",
    snapshot: "Snapshot",
  }
  return m[raw.toLowerCase()] ?? "default"
}
const findConstObjInScope = (ctx: ExtractCtx, name: string, fromNode: TsNode): TsExpression | undefined => {
  for (let cur: TsNode | undefined = fromNode; cur !== undefined; cur = cur.parent) {
    if (!ctx.ts.isBlock(cur) && !ctx.ts.isSourceFile(cur)) continue
    for (const s of cur.statements) {
      if (!ctx.ts.isVariableStatement(s) || (s.declarationList.flags & ctx.ts.NodeFlags.Const) === 0) continue
      const hit = s.declarationList.declarations.find((d) => ctx.ts.isIdentifier(d.name) && d.name.text === name && d.initializer !== undefined)
      if (hit?.initializer !== undefined) return unwrapExpr(ctx.ts, hit.initializer)
    }
  }
  return undefined
}

const readIsolationFromOpts = (ctx: ExtractCtx, opts: TsExpression, scopeNode: TsNode): TxIsolationLevel | undefined => {
  let obj = unwrapExpr(ctx.ts, opts)
  if (ctx.ts.isIdentifier(obj)) obj = findConstObjInScope(ctx, obj.text, scopeNode) ?? obj
  if (!ctx.ts.isObjectLiteralExpression(obj)) return undefined
  const iso = objPropExpr(ctx.ts, obj, "isolationLevel")
  if (iso === undefined) return undefined
  const val = unwrapExpr(ctx.ts, iso)
  if (ctx.ts.isStringLiteral(val) || ctx.ts.isNoSubstitutionTemplateLiteral(val)) return parseIsolationName(val.text)
  return ctx.ts.isPropertyAccessExpression(val) ? parseIsolationName(val.name.text) : "default"
}

export interface EnclosingTxInfo {
  readonly inTransaction: boolean
  readonly txIsolation: TxIsolationLevel
  readonly cbParam?: string
  readonly callbackKey?: string
  readonly callerKey?: string
}

export const enclosingTxInfo = async (ctx: ExtractCtx, node: TsNode): Promise<EnclosingTxInfo> => {
  const hit = await findAncestor(node, async (cur) => {
    if (!isFn(ctx.ts, cur) || cur.parent === undefined) return false
    const tx = isTxCall(ctx, cur.parent)
    return tx !== undefined && tx.cb === cur
  })
  if (hit === undefined || hit.parent === undefined) return { inTransaction: false, txIsolation: "none" }
  const tx = isTxCall(ctx, hit.parent)
  if (tx === undefined) return { inTransaction: false, txIsolation: "none" }
  const param = tx.cb.parameters[0]?.name
  const expression = unwrapExpr(ctx.ts, tx.call.expression)
  const callbackKey = ctx.prog !== undefined && param !== undefined && ctx.ts.isIdentifier(param) ? await stableAccess(ctx.prog, param) : undefined
  const callerKey = ctx.prog !== undefined && ctx.ts.isPropertyAccessExpression(expression) ? await stableAccess(ctx.prog, expression.expression) : undefined
  const fields = { inTransaction: true, cbParam: tx.cbParam, callbackKey, callerKey }
  if (await someAsync(tx.call.arguments.slice(1), async (a) => await isSerializableOptsExpr(ctx.ts, a, tx.call, ctx.prog))) {
    return { ...fields, txIsolation: "Serializable" }
  }
  for (const arg of tx.call.arguments.slice(1)) {
    const iso = readIsolationFromOpts(ctx, arg, tx.call)
    if (iso !== undefined) return { ...fields, txIsolation: iso }
  }
  return { ...fields, txIsolation: "default" }
}

const isSerializableTxCbNode = async (ctx: ExtractCtx, cur: TsNode): Promise<boolean> => {
  if (!isFn(ctx.ts, cur) || cur.parent === undefined) return false
  const tx = isTxCall(ctx, cur.parent)
  if (tx === undefined || tx.cb !== cur) return false
  return await someAsync(tx.call.arguments.slice(1), async (a) => await isSerializableOptsExpr(ctx.ts, a, tx.call, ctx.prog))
}
export const isInTxCallback = async (ctx: ExtractCtx, node: TsNode): Promise<boolean> =>
  (await findAncestor(node, async (cur) => await isSerializableTxCbNode(ctx, cur))) !== undefined

const resolveObjArg = (ctx: ExtractCtx, raw: TsExpression | undefined): ObjNode | undefined => {
  if (raw === undefined) return undefined
  let obj = unwrapExpr(ctx.ts, raw)
  if (ctx.ts.isIdentifier(obj)) obj = findConstObjInScope(ctx, obj.text, raw) ?? obj
  return ctx.ts.isObjectLiteralExpression(obj) ? obj : undefined
}
export const extractCallSubKeys = (ctx: ExtractCtx, call: CallNode, prop: "where" | "data" | "create"): readonly string[] => {
  const a0 = resolveObjArg(ctx, call.arguments[0])
  const obj = a0 !== undefined ? resolveObjArg(ctx, objPropExpr(ctx.ts, a0, prop)) : undefined
  return obj !== undefined ? obj.properties.map((p) => propKeyName(ctx.ts, p)).filter((k): k is string => k !== undefined) : []
}
export const checkTxClientEscape = async (ctx: ExtractCtx, call: CallNode): Promise<void> => {
  const tx = isTxCall(ctx, call)
  const prog = ctx.prog
  if (tx === undefined || prog === undefined) return
  const name = tx.cb.parameters[0]?.name
  const member = unwrapExpr(ctx.ts, call.expression)
  const callback = name !== undefined && ctx.ts.isIdentifier(name) ? await stableAccess(prog, name) : undefined
  const outer = ctx.ts.isPropertyAccessExpression(member) ? await stableAccess(prog, member.expression) : undefined
  if (callback === undefined || outer === undefined) return
  const flow = await lowerProjectionFlow(ctx, tx.cb, { callback, outer })
  if (flow === undefined) return
  const ops = new Map(flow.paths.flatMap((p) => p.operations).map((op) => [op.site, op]))
  const outerOps = [...ops.values()].filter((op) => op.client !== callback)
  for (const op of outerOps) {
    const anchor = (await findAnchor(ctx, tx.cb, op.site)) ?? call
    if (hasIgnoreComment(ctx, anchor)) continue
    pushOb(
      ctx,
      {
        ruleId: "prisma/tx-client-escape",
        subject: op.label,
        safe: false,
        txClient: callback,
        txTarget: op.site,
        paths: flow.paths,
        message: `Operation "${op.label}" can route to an outer Prisma client.`,
      },
      anchor
    )
  }
  if (outerOps.length === 0 && (ops.size > 0 || flow.paths.some((p) => p.reason !== undefined))) {
    pushOb(
      ctx,
      {
        ruleId: "prisma/tx-client-escape",
        subject: `${tx.outerText}.$transaction`,
        safe: true,
        txClient: callback,
        paths: flow.paths,
        message: `Operations inside ${tx.outerText}.$transaction use the callback client.`,
      },
      call
    )
  }
}

const findAnchor = async (ctx: ExtractCtx, scope: TsNode, at: string): Promise<TsNode | undefined> => {
  let node: TsNode | undefined
  await walkLocal(ctx.ts, scope, async (n) => {
    if (`${n.getSourceFile().fileName}:${n.getStart()}:${n.getEnd()}` === at) node = n
  })
  return node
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
): n is import("../../lang/ts").VariableDeclaration & { readonly name: import("../../lang/ts").Identifier; readonly initializer: TsExpression } =>
  ts.isVariableDeclaration(n) && ts.isIdentifier(n.name) && n.initializer !== undefined
export const findVarBinding = async (ctx: ExtractCtx, node: TsNode, filter: (p: PrismaCall) => boolean): Promise<FindBinding | undefined> => {
  if (!isIdentVarDecl(ctx.ts, node)) return undefined
  const call = await parsePrismaCall(ctx, unwrapAll(ctx.ts, node.initializer))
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
