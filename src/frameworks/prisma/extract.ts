// lemmascript-exempt(io-adapter): TypeScript AST extractor for Prisma tx escape, tenant scope, find-then-create race, and sensitive field leaks.
import { getCachedAst, lineOf, unwrapExpr, type SharedAstCache, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "../../verify/ast-utils"
import { isTenantCompositeKey, lookupPrismaModel, type PrismaModelSchema, type PrismaSchemaInfo } from "./schema"

export type PrismaRuleId = "prisma/tx-client-escape" | "prisma/tenant-scope-missing" | "prisma/find-then-create-race" | "prisma/sensitive-field-leak"
export const PRISMA_RULE_IDS: readonly PrismaRuleId[] = ["prisma/tx-client-escape", "prisma/tenant-scope-missing", "prisma/find-then-create-race", "prisma/sensitive-field-leak"]
export type TenantScopeMode = "UnscopedTenant" | "TenantScopedField" | "CompositeUniqueWithTenant"
export type CreateConcurrencyMode = "UnguardedFindThenCreate" | "AtomicUpsert" | "SerializableTransaction" | "UniqueConstraintRetry"
export type FieldProjectionMode = "FullModelReturn" | "SelectExcludesSensitive" | "OmitExcludesSensitive" | "MappedSafeReturn"

export interface PrismaObligation {
  readonly ruleId: PrismaRuleId
  readonly file: string
  readonly line: number
  readonly subject: string
  readonly safe: boolean
  readonly message: string
  readonly counterexample?: string
  readonly tenantScopeMode?: TenantScopeMode
  readonly createMode?: CreateConcurrencyMode
  readonly projectionMode?: FieldProjectionMode
  readonly sensitiveCount?: number
}

type FnNode = import("typescript").FunctionLikeDeclaration
type CallNode = import("typescript").CallExpression
type ObjNode = import("typescript").ObjectLiteralExpression
type PropNode = import("typescript").ObjectLiteralElementLike
type PatNode = import("typescript").ObjectBindingPattern
type PropAccess = import("typescript").PropertyAccessExpression
type ExtractCtx = {
  readonly ts: TsModule
  readonly sf: TsSourceFile
  readonly lines: readonly string[]
  readonly file: string
  readonly schema: PrismaSchemaInfo | undefined
  readonly obs: PrismaObligation[]
}
type PrismaCall = { readonly node: CallNode; readonly clientText: string; readonly model: string; readonly method: string }
type ModelCall = { readonly call: PrismaCall; readonly model: PrismaModelSchema }
type FindBinding = { readonly varName: string; readonly call: PrismaCall; readonly pos: number }
type TxInfo = { readonly outerText: string; readonly cb: FnNode; readonly cbParam: string }
type TxScanState = { usedTx: boolean; escaped: number }

const PRISMA_CUE_RE =
  /["'](?:@prisma\/client|prisma)(?:\/[^"']*)?["']|\bPrismaClient\b|\.\$transaction\s*\(|\b(?:prisma|db)\.[a-z]\w*\.(?:findUnique|findFirst|findMany|create|update|upsert|delete)/
const PRISMA_MODEL_METHOD_RE = /^(?:find(?:Unique|First)(?:OrThrow)?|findMany|create(?:Many(?:AndReturn)?)?|update(?:Many)?|upsert|delete(?:Many)?|count|aggregate|groupBy)$/
const PRISMA_RAW_METHOD_RE = /^\$(?:executeRaw|queryRaw)(?:Unsafe)?$/
const TX_METHOD_RE = /^\$transaction$/
const MUTATION_METHODS = new Set(["update", "updateMany", "delete", "deleteMany", "upsert"])
const FIND_METHODS = new Set(["findUnique", "findUniqueOrThrow", "findFirst", "findFirstOrThrow", "findMany"])
const FIND_ONE_METHODS = new Set(["findUnique", "findFirst"])
const KNOWN_OUTER_CLIENTS = new Set(["prisma", "db", "this.prisma", "this.db"])
const IGNORE_COMMENT_RE = /\bscreenproof-ignore\b/i
const TENANT_BYPASS_RE = /\b(?:screenproof-ignore|admin|system)\b/i
const P2002_RE = /\bP2002\b/

/** Fast predicate checking whether source text contains Prisma imports or client usage cues. */
export const hasPrismaFileCue = (code: string): boolean => PRISMA_CUE_RE.test(code)

const isFn = (ts: TsModule, n: TsNode): n is FnNode => ts.isArrowFunction(n) || ts.isFunctionExpression(n) || ts.isFunctionDeclaration(n) || ts.isMethodDeclaration(n)
const normText = (ctx: ExtractCtx, n: TsNode): string => n.getText(ctx.sf).replace(/\s+/g, "")
const unwrapAll = (ts: TsModule, e: TsExpression): TsExpression => {
  let cur = unwrapExpr(ts, e)
  while (ts.isAwaitExpression(cur)) cur = unwrapExpr(ts, cur.expression)
  return cur
}
const pushOb = (ctx: ExtractCtx, ob: Omit<PrismaObligation, "file" | "line">, node: TsNode): void => {
  ctx.obs.push({ ...ob, file: ctx.file, line: lineOf(ctx.sf, node) })
}
const optCe = (safe: boolean, text: string): { readonly counterexample?: string } => (safe ? {} : { counterexample: text })
const propKeyName = (ts: TsModule, prop: PropNode): string | undefined => {
  if (prop.name === undefined) return undefined
  if (ts.isIdentifier(prop.name)) return prop.name.text
  return ts.isStringLiteral(prop.name) ? prop.name.text : undefined
}
const propInitExpr = (ts: TsModule, prop: PropNode): TsExpression | undefined => {
  if (ts.isPropertyAssignment(prop)) return unwrapExpr(ts, prop.initializer)
  return ts.isShorthandPropertyAssignment(prop) ? prop.name : undefined
}
const objPropExpr = (ts: TsModule, obj: ObjNode, key: string): TsExpression | undefined => {
  const prop = obj.properties.find((p) => propKeyName(ts, p) === key)
  return prop === undefined ? undefined : propInitExpr(ts, prop)
}
const hasSpreadProp = (ts: TsModule, obj: ObjNode): boolean => obj.properties.some((p) => ts.isSpreadAssignment(p))
const isKeywordKind = (expr: TsExpression | undefined, kind: import("typescript").SyntaxKind): boolean => expr !== undefined && expr.kind === kind
const lineCommentText = (line: string): string => {
  const slash = line.indexOf("//")
  if (slash !== -1) return line.slice(slash)
  const block = line.indexOf("/*")
  return block !== -1 ? line.slice(block) : ""
}
const commentAtLine = (ctx: ExtractCtx, lineNum: number): string => lineCommentText(ctx.lines[lineNum - 1] ?? "")
const leadingComments = (ctx: ExtractCtx, node: TsNode): string =>
  (ctx.ts.getLeadingCommentRanges(ctx.sf.text, node.getFullStart()) ?? []).map((r) => ctx.sf.text.slice(r.pos, r.end)).join("\n")
const hasIgnoreComment = (ctx: ExtractCtx, node: TsNode): boolean => {
  const line = lineOf(ctx.sf, node)
  return IGNORE_COMMENT_RE.test(`${commentAtLine(ctx, line)}\n${commentAtLine(ctx, line - 1)}\n${leadingComments(ctx, node)}`)
}
const eitherIgnored = (ctx: ExtractCtx, a: TsNode, b: TsNode): boolean => hasIgnoreComment(ctx, a) || hasIgnoreComment(ctx, b)
const findAncestor = (node: TsNode, pred: (n: TsNode) => boolean): TsNode | undefined => {
  let cur: TsNode | undefined = node.parent
  while (cur !== undefined) {
    if (pred(cur)) return cur
    cur = cur.parent
  }
  return undefined
}
const hasTenantBypass = (ctx: ExtractCtx, node: TsNode): boolean => {
  if (hasIgnoreComment(ctx, node)) return true
  const line = lineOf(ctx.sf, node)
  const fn = findAncestor(node, (n) => isFn(ctx.ts, n))
  return TENANT_BYPASS_RE.test(`${commentAtLine(ctx, line)}\n${commentAtLine(ctx, line - 1)}\n${fn === undefined ? "" : leadingComments(ctx, fn)}`)
}
const walkLocal = (ts: TsModule, root: TsNode, visit: (n: TsNode) => void): void => {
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
const parsePrismaCall = (ctx: ExtractCtx, node: TsNode): PrismaCall | undefined => {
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
  return info === undefined ? undefined : { outerText: normText(ctx, expr.expression), ...info }
}
const isTxCbNode = (ctx: ExtractCtx, cur: TsNode): boolean => isFn(ctx.ts, cur) && cur.parent !== undefined && isTxCall(ctx, cur.parent)?.cb === cur
const isInTxCallback = (ctx: ExtractCtx, node: TsNode): boolean => findAncestor(node, (cur) => isTxCbNode(ctx, cur)) !== undefined
const isEscapedClient = (clientText: string, outerText: string, cbParam: string): boolean =>
  clientText !== cbParam && (clientText === outerText || KNOWN_OUTER_CLIENTS.has(clientText))
const emitTxEscape = (ctx: ExtractCtx, node: CallNode, label: string, outer: string, cbParam: string): void => {
  if (hasIgnoreComment(ctx, node)) return
  const msg = `Operation "${label}" inside $transaction uses outer client "${outer}" instead of "${cbParam}".`
  const ce = `Transaction callback uses "${cbParam}", but "${label}" runs on "${outer}"; on rollback this operation is not undone.`
  pushOb(ctx, { ruleId: "prisma/tx-client-escape", subject: label, safe: false, message: msg, counterexample: ce }, node)
}
const recordTxTarget = (ctx: ExtractCtx, node: CallNode, clientText: string, label: string, tx: TxInfo, state: TxScanState): void => {
  if (clientText === tx.cbParam) {
    state.usedTx = true
    return
  }
  if (isEscapedClient(clientText, tx.outerText, tx.cbParam)) {
    state.escaped += 1
    emitTxEscape(ctx, node, label, clientText, tx.cbParam)
  }
}
const checkTxBodyNode = (ctx: ExtractCtx, n: TsNode, tx: TxInfo, state: TxScanState): void => {
  const pCall = parsePrismaCall(ctx, n)
  if (pCall !== undefined) {
    recordTxTarget(ctx, pCall.node, pCall.clientText, `${pCall.clientText}.${pCall.model}.${pCall.method}`, tx, state)
    return
  }
  const raw = parsePrismaRawCall(ctx, n)
  if (raw !== undefined) recordTxTarget(ctx, raw.node, raw.clientText, `${raw.clientText}.${raw.method}`, tx, state)
}
const emitTxSafeIfClean = (ctx: ExtractCtx, call: CallNode, tx: TxInfo, state: TxScanState): void => {
  if (!state.usedTx || state.escaped !== 0) return
  pushOb(
    ctx,
    {
      ruleId: "prisma/tx-client-escape",
      subject: `${tx.outerText}.$transaction`,
      safe: true,
      message: `All operations inside ${tx.outerText}.$transaction use callback client "${tx.cbParam}".`,
    },
    call
  )
}
const checkTxClientEscape = (ctx: ExtractCtx, call: CallNode): void => {
  const tx = isTxCall(ctx, call)
  if (tx === undefined || tx.cb.body === undefined) return
  const state: TxScanState = { usedTx: false, escaped: 0 }
  walkLocal(ctx.ts, tx.cb.body, (n) => checkTxBodyNode(ctx, n, tx, state))
  emitTxSafeIfClean(ctx, call, tx, state)
}
const classifyWhereKey = (ctx: ExtractCtx, key: string, prop: PropNode, model: PrismaModelSchema): TenantScopeMode | undefined => {
  if (model.tenantFields.includes(key)) return "TenantScopedField"
  if (isTenantCompositeKey(model, key)) return "CompositeUniqueWithTenant"
  return key === "AND" ? classifyAndClause(ctx, propInitExpr(ctx.ts, prop), model) : undefined
}
const classifyWhereProp = (ctx: ExtractCtx, prop: PropNode, model: PrismaModelSchema): TenantScopeMode | undefined => {
  const key = propKeyName(ctx.ts, prop)
  return key === undefined ? undefined : classifyWhereKey(ctx, key, prop, model)
}
const scopeOrUndef = (mode: TenantScopeMode): TenantScopeMode | undefined => (mode === "UnscopedTenant" ? undefined : mode)
const classifyAndElement = (ctx: ExtractCtx, el: TsExpression, model: PrismaModelSchema): TenantScopeMode | undefined => {
  const inner = unwrapExpr(ctx.ts, el)
  return ctx.ts.isObjectLiteralExpression(inner) ? scopeOrUndef(classifyWhereObj(ctx, inner, model)) : undefined
}
const classifyAndElements = (ctx: ExtractCtx, els: readonly TsExpression[], model: PrismaModelSchema): TenantScopeMode | undefined => {
  for (const el of els) {
    const mode = classifyAndElement(ctx, el, model)
    if (mode !== undefined) return mode
  }
  return undefined
}
const classifyAndClause = (ctx: ExtractCtx, expr: TsExpression | undefined, model: PrismaModelSchema): TenantScopeMode | undefined => {
  if (expr === undefined) return undefined
  if (ctx.ts.isObjectLiteralExpression(expr)) return scopeOrUndef(classifyWhereObj(ctx, expr, model))
  return ctx.ts.isArrayLiteralExpression(expr) ? classifyAndElements(ctx, expr.elements, model) : undefined
}
const classifyWhereObj = (ctx: ExtractCtx, obj: ObjNode, model: PrismaModelSchema): TenantScopeMode => {
  for (const prop of obj.properties) {
    const mode = classifyWhereProp(ctx, prop, model)
    if (mode !== undefined) return mode
  }
  return "UnscopedTenant"
}
const inspectWhereExpr = (ctx: ExtractCtx, whereExpr: TsExpression, model: PrismaModelSchema): TenantScopeMode | undefined => {
  if (!ctx.ts.isObjectLiteralExpression(whereExpr) || hasSpreadProp(ctx.ts, whereExpr)) return undefined
  return classifyWhereObj(ctx, whereExpr, model)
}
const inspectArgObjWhere = (ctx: ExtractCtx, obj: ObjNode, model: PrismaModelSchema): TenantScopeMode | undefined => {
  const whereExpr = objPropExpr(ctx.ts, obj, "where")
  return whereExpr === undefined ? "UnscopedTenant" : inspectWhereExpr(ctx, whereExpr, model)
}
const evaluateMutationWhere = (ctx: ExtractCtx, call: CallNode, model: PrismaModelSchema): TenantScopeMode | undefined => {
  const arg0 = call.arguments[0]
  if (arg0 === undefined) return "UnscopedTenant"
  const obj = unwrapExpr(ctx.ts, arg0)
  return !ctx.ts.isObjectLiteralExpression(obj) || hasSpreadProp(ctx.ts, obj) ? undefined : inspectArgObjWhere(ctx, obj, model)
}
const lookupTenantModel = (ctx: ExtractCtx, pCall: PrismaCall): PrismaModelSchema | undefined => {
  if (!MUTATION_METHODS.has(pCall.method)) return undefined
  const model = lookupPrismaModel(ctx.schema, pCall.model)
  return model !== undefined && model.tenantFields.length > 0 ? model : undefined
}
const emitTenantOb = (ctx: ExtractCtx, pCall: PrismaCall, model: PrismaModelSchema, mode: TenantScopeMode): void => {
  const safe = mode !== "UnscopedTenant"
  const tenantList = model.tenantFields.join(" / ")
  const subject = `${pCall.clientText}.${pCall.model}.${pCall.method}`
  const msg = safe
    ? `Mutation "${subject}" scopes where with tenant key (${tenantList}).`
    : `Mutation "${subject}" on tenant-scoped model "${model.modelName}" omits ${tenantList} in where.`
  const ce = `Mutation "${subject}({ where: ... })" omits tenant field "${model.tenantFields[0]}"; a request from tenant A can modify or delete rows belonging to tenant B.`
  pushOb(ctx, { ruleId: "prisma/tenant-scope-missing", subject, safe, tenantScopeMode: mode, message: msg, ...optCe(safe, ce) }, pCall.node)
}
const checkTenantScope = (ctx: ExtractCtx, pCall: PrismaCall): void => {
  const model = lookupTenantModel(ctx, pCall)
  if (model === undefined || hasTenantBypass(ctx, pCall.node)) return
  const mode = evaluateMutationWhere(ctx, pCall.node, model)
  if (mode !== undefined) emitTenantOb(ctx, pCall, model, mode)
}
const catchHasP2002 = (ctx: ExtractCtx, cur: TsNode): boolean => ctx.ts.isTryStatement(cur) && cur.catchClause !== undefined && P2002_RE.test(cur.catchClause.block.getText(ctx.sf))
const isHandledByP2002 = (ctx: ExtractCtx, node: TsNode): boolean => findAncestor(node, (cur) => catchHasP2002(ctx, cur)) !== undefined
const exprMentionsIdent = (ts: TsModule, root: TsNode, ident: string): boolean => {
  const hit = { found: false }
  const visit = (n: TsNode): void => {
    if (hit.found) return
    if (ts.isIdentifier(n) && n.text === ident) hit.found = true
    else ts.forEachChild(n, visit)
  }
  visit(root)
  return hit.found
}
const isGuardIf = (ctx: ExtractCtx, n: TsNode, binding: FindBinding, createPos: number): boolean => {
  if (!ctx.ts.isIfStatement(n)) return false
  const pos = n.getStart(ctx.sf)
  return pos > binding.pos && pos <= createPos && exprMentionsIdent(ctx.ts, n.expression, binding.varName)
}
const hasGuardCheckBetween = (ctx: ExtractCtx, fnBody: TsNode, binding: FindBinding, createPos: number): boolean => {
  let checked = false
  walkLocal(ctx.ts, fnBody, (n) => {
    if (!checked && isGuardIf(ctx, n, binding, createPos)) checked = true
  })
  return checked
}
const isIdentVarDecl = (
  ts: TsModule,
  n: TsNode
): n is import("typescript").VariableDeclaration & { readonly name: import("typescript").Identifier; readonly initializer: TsExpression } =>
  ts.isVariableDeclaration(n) && ts.isIdentifier(n.name) && n.initializer !== undefined
const findVarBinding = (ctx: ExtractCtx, node: TsNode, filter: (p: PrismaCall) => boolean): FindBinding | undefined => {
  if (!isIdentVarDecl(ctx.ts, node)) return undefined
  const call = parsePrismaCall(ctx, unwrapAll(ctx.ts, node.initializer))
  return call !== undefined && filter(call) ? { varName: node.name.text, call, pos: node.getStart(ctx.sf) } : undefined
}
const classifyRaceSafety = (ctx: ExtractCtx, createNode: CallNode): CreateConcurrencyMode => {
  if (isInTxCallback(ctx, createNode)) return "SerializableTransaction"
  return isHandledByP2002(ctx, createNode) ? "UniqueConstraintRetry" : "UnguardedFindThenCreate"
}
const emitRaceForPair = (ctx: ExtractCtx, binding: FindBinding, createCall: PrismaCall): void => {
  if (eitherIgnored(ctx, binding.call.node, createCall.node)) return
  const mode = classifyRaceSafety(ctx, createCall.node)
  const safe = mode !== "UnguardedFindThenCreate"
  const subject = `${createCall.clientText}.${createCall.model}.create`
  const msg = safe
    ? `Find-then-create on "${createCall.model}" is protected by ${mode}.`
    : `Unguarded "${binding.call.method}" followed by "${createCall.model}.create" races under concurrency.`
  const ce = `Two concurrent requests both execute "${createCall.model}.${binding.call.method}(...)" and see null, then both call "${createCall.model}.create(...)"; one duplicates or fails with P2002.`
  pushOb(ctx, { ruleId: "prisma/find-then-create-race", subject, safe, createMode: mode, message: msg, ...optCe(safe, ce) }, createCall.node)
}
const collectFindCreateNode = (ctx: ExtractCtx, n: TsNode, finds: FindBinding[], creates: PrismaCall[]): void => {
  const binding = findVarBinding(ctx, n, (p) => FIND_ONE_METHODS.has(p.method))
  if (binding !== undefined) finds.push(binding)
  const pCall = parsePrismaCall(ctx, n)
  if (pCall !== undefined && pCall.method === "create") creates.push(pCall)
}
const isMatchingFind = (ctx: ExtractCtx, body: TsNode, f: FindBinding, createCall: PrismaCall, createPos: number): boolean =>
  f.call.model === createCall.model && f.pos < createPos && hasGuardCheckBetween(ctx, body, f, createPos)
const matchCreateToFind = (ctx: ExtractCtx, body: TsNode, finds: readonly FindBinding[], createCall: PrismaCall, reported: Set<number>): void => {
  const createPos = createCall.node.getStart(ctx.sf)
  if (reported.has(createPos)) return
  const hit = finds.find((f) => isMatchingFind(ctx, body, f, createCall, createPos))
  if (hit === undefined) return
  reported.add(createPos)
  emitRaceForPair(ctx, hit, createCall)
}
const checkFindCreateInFn = (ctx: ExtractCtx, fn: FnNode): void => {
  if (fn.body === undefined) return
  const body = fn.body
  const finds: FindBinding[] = []
  const creates: PrismaCall[] = []
  walkLocal(ctx.ts, body, (n) => collectFindCreateNode(ctx, n, finds, creates))
  const reported = new Set<number>()
  for (const c of creates) matchCreateToFind(ctx, body, finds, c, reported)
}
const checkSelectProjection = (ctx: ExtractCtx, selObj: ObjNode, sensitive: readonly string[]): FieldProjectionMode => {
  const leaks = sensitive.some((field) => {
    const expr = objPropExpr(ctx.ts, selObj, field)
    return expr !== undefined && !isKeywordKind(expr, ctx.ts.SyntaxKind.FalseKeyword)
  })
  return leaks ? "FullModelReturn" : "SelectExcludesSensitive"
}
const checkOmitProjection = (ctx: ExtractCtx, omitObj: ObjNode, sensitive: readonly string[]): FieldProjectionMode =>
  sensitive.every((field) => isKeywordKind(objPropExpr(ctx.ts, omitObj, field), ctx.ts.SyntaxKind.TrueKeyword)) ? "OmitExcludesSensitive" : "FullModelReturn"
const checkObjClause = (
  ctx: ExtractCtx,
  expr: TsExpression,
  sensitive: readonly string[],
  fn: (c: ExtractCtx, o: ObjNode, s: readonly string[]) => FieldProjectionMode
): FieldProjectionMode | undefined => (ctx.ts.isObjectLiteralExpression(expr) ? fn(ctx, expr, sensitive) : undefined)
const classifyArgProjection = (ctx: ExtractCtx, obj: ObjNode, sensitive: readonly string[]): FieldProjectionMode | undefined => {
  if (hasSpreadProp(ctx.ts, obj)) return undefined
  const selExpr = objPropExpr(ctx.ts, obj, "select")
  if (selExpr !== undefined) return checkObjClause(ctx, selExpr, sensitive, checkSelectProjection)
  const omitExpr = objPropExpr(ctx.ts, obj, "omit")
  return omitExpr !== undefined ? checkObjClause(ctx, omitExpr, sensitive, checkOmitProjection) : "FullModelReturn"
}
const classifyFindProjection = (ctx: ExtractCtx, pCall: PrismaCall, model: PrismaModelSchema): FieldProjectionMode | undefined => {
  const arg0 = pCall.node.arguments[0]
  if (arg0 === undefined) return "FullModelReturn"
  const obj = unwrapExpr(ctx.ts, arg0)
  return ctx.ts.isObjectLiteralExpression(obj) ? classifyArgProjection(ctx, obj, model.sensitiveFields) : undefined
}
const emitSensitiveOb = (ctx: ExtractCtx, pCall: PrismaCall, model: PrismaModelSchema, mode: FieldProjectionMode, anchor: TsNode): void => {
  if (eitherIgnored(ctx, pCall.node, anchor)) return
  const safe = mode !== "FullModelReturn"
  const fields = model.sensitiveFields.join(", ")
  const subject = `${pCall.clientText}.${pCall.model}.${pCall.method}`
  const msg = safe ? `Return of "${subject}" excludes sensitive field(s) [${fields}] via ${mode}.` : `Direct return of "${subject}" exposes sensitive field(s) [${fields}].`
  const ce = `Direct return of "${pCall.model}.${pCall.method}(...)" exposes sensitive field(s) [${fields}] without select/omit exclusion.`
  pushOb(
    ctx,
    { ruleId: "prisma/sensitive-field-leak", subject, safe, projectionMode: mode, sensitiveCount: model.sensitiveFields.length, message: msg, ...optCe(safe, ce) },
    anchor
  )
}
const resolveModelCall = (ctx: ExtractCtx, call: PrismaCall): ModelCall | undefined => {
  const model = lookupPrismaModel(ctx.schema, call.model)
  return model === undefined || model.sensitiveFields.length === 0 ? undefined : { call, model }
}
const directFindModelCall = (ctx: ExtractCtx, expr: TsExpression): ModelCall | undefined => {
  const direct = parsePrismaCall(ctx, expr)
  return direct !== undefined && FIND_METHODS.has(direct.method) ? resolveModelCall(ctx, direct) : undefined
}
const destructuredKeys = (pattern: PatNode): readonly string[] =>
  pattern.elements.filter((el) => el.dotDotDotToken === undefined).map((el) => (el.propertyName !== undefined ? el.propertyName.getText() : el.name.getText()))
const restVarOf = (ts: TsModule, pattern: PatNode): string | undefined => {
  const rest = pattern.elements.find((el) => el.dotDotDotToken !== undefined)
  return rest !== undefined && ts.isIdentifier(rest.name) ? rest.name.text : undefined
}
const isObjDestructDecl = (ts: TsModule, n: TsNode): n is import("typescript").VariableDeclaration & { readonly name: PatNode; readonly initializer: TsExpression } =>
  ts.isVariableDeclaration(n) && ts.isObjectBindingPattern(n.name) && n.initializer !== undefined
const destructureSource = (ctx: ExtractCtx, init: TsExpression, findVars: ReadonlyMap<string, ModelCall>): ModelCall | undefined => {
  const direct = directFindModelCall(ctx, init)
  if (direct !== undefined) return direct
  return ctx.ts.isIdentifier(init) ? findVars.get(init.text) : undefined
}
const saveIfSensitiveDropped = (name: PatNode, restVar: string, source: ModelCall, safeVars: Map<string, ModelCall>): void => {
  const dropped = new Set(destructuredKeys(name))
  if (source.model.sensitiveFields.every((f) => dropped.has(f))) safeVars.set(restVar, source)
}
const recordDestructureSafe = (ctx: ExtractCtx, node: TsNode, findVars: ReadonlyMap<string, ModelCall>, safeVars: Map<string, ModelCall>): void => {
  if (!isObjDestructDecl(ctx.ts, node)) return
  const restVar = restVarOf(ctx.ts, node.name)
  if (restVar === undefined) return
  const source = destructureSource(ctx, unwrapAll(ctx.ts, node.initializer), findVars)
  if (source !== undefined) saveIfSensitiveDropped(node.name, restVar, source, safeVars)
}
const emitEntryProjection = (ctx: ExtractCtx, entry: ModelCall, anchor: TsNode): void => {
  const mode = classifyFindProjection(ctx, entry.call, entry.model)
  if (mode !== undefined) emitSensitiveOb(ctx, entry.call, entry.model, mode, anchor)
}
const checkIdentReturn = (ctx: ExtractCtx, name: string, anchor: TsNode, findVars: ReadonlyMap<string, ModelCall>, safeVars: ReadonlyMap<string, ModelCall>): void => {
  const safeEntry = safeVars.get(name)
  if (safeEntry !== undefined) {
    emitSensitiveOb(ctx, safeEntry.call, safeEntry.model, "MappedSafeReturn", anchor)
    return
  }
  const bound = findVars.get(name)
  if (bound !== undefined) emitEntryProjection(ctx, bound, anchor)
}
const checkReturnExpr = (ctx: ExtractCtx, expr: TsExpression, anchor: TsNode, findVars: ReadonlyMap<string, ModelCall>, safeVars: ReadonlyMap<string, ModelCall>): void => {
  const inner = unwrapAll(ctx.ts, expr)
  const direct = directFindModelCall(ctx, inner)
  if (direct !== undefined) emitEntryProjection(ctx, direct, anchor)
  else if (ctx.ts.isIdentifier(inner)) checkIdentReturn(ctx, inner.text, anchor, findVars, safeVars)
}
const saveFindVar = (ctx: ExtractCtx, n: TsNode, findVars: Map<string, ModelCall>): void => {
  const binding = findVarBinding(ctx, n, (p) => FIND_METHODS.has(p.method))
  if (binding === undefined) return
  const entry = resolveModelCall(ctx, binding.call)
  if (entry !== undefined) findVars.set(binding.varName, entry)
}
const visitSensitiveNode = (ctx: ExtractCtx, n: TsNode, findVars: Map<string, ModelCall>, safeVars: Map<string, ModelCall>): void => {
  saveFindVar(ctx, n, findVars)
  recordDestructureSafe(ctx, n, findVars, safeVars)
  if (ctx.ts.isReturnStatement(n) && n.expression !== undefined) checkReturnExpr(ctx, n.expression, n, findVars, safeVars)
}
const checkSensitiveInFn = (ctx: ExtractCtx, fn: FnNode): void => {
  if (ctx.schema === undefined || fn.body === undefined) return
  const findVars = new Map<string, ModelCall>()
  const safeVars = new Map<string, ModelCall>()
  if (!ctx.ts.isBlock(fn.body)) {
    checkReturnExpr(ctx, fn.body, fn.body, findVars, safeVars)
    return
  }
  walkLocal(ctx.ts, fn.body, (n) => visitSensitiveNode(ctx, n, findVars, safeVars))
}
const emitUpsertSafe = (ctx: ExtractCtx, pCall: PrismaCall): void => {
  if (pCall.method !== "upsert" || hasIgnoreComment(ctx, pCall.node)) return
  const msg = `Atomic upsert on "${pCall.model}" avoids find-then-create race.`
  pushOb(ctx, { ruleId: "prisma/find-then-create-race", subject: `${pCall.clientText}.${pCall.model}.upsert`, safe: true, createMode: "AtomicUpsert", message: msg }, pCall.node)
}
const visitCallNode = (ctx: ExtractCtx, node: CallNode): void => {
  checkTxClientEscape(ctx, node)
  const pCall = parsePrismaCall(ctx, node)
  if (pCall === undefined) return
  checkTenantScope(ctx, pCall)
  emitUpsertSafe(ctx, pCall)
}
const visitNode = (ctx: ExtractCtx, node: TsNode): void => {
  if (ctx.ts.isCallExpression(node)) visitCallNode(ctx, node)
  if (isFn(ctx.ts, node)) {
    checkFindCreateInFn(ctx, node)
    checkSensitiveInFn(ctx, node)
  }
  ctx.ts.forEachChild(node, (child) => visitNode(ctx, child))
}

/** Extract Prisma formal verification obligations from a single TypeScript/JavaScript source file. */
export const extractPrismaObligationsFromCodeFile = (
  ts: TsModule,
  astCache: SharedAstCache | undefined,
  file: string,
  code: string,
  schema: PrismaSchemaInfo | undefined,
  existingSf?: TsSourceFile
): readonly PrismaObligation[] => {
  if (!hasPrismaFileCue(code)) return []
  const sf = existingSf ?? getCachedAst(ts, astCache, file, code)
  const ctx: ExtractCtx = { ts, sf, lines: code.split(/\r?\n/), file, schema, obs: [] }
  visitNode(ctx, sf)
  return ctx.obs
}
