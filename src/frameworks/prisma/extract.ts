// TypeScript AST extractor for Prisma tx escape, tenant scope, find-then-create race, and sensitive field leaks.
import { forEachChildAsync } from "../../lang/ts/async"
import { getCachedAst, unwrapExpr, type SharedAstCache, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "../../verify/ast-utils"
import { createDataflowProgram, type DataflowProgram } from "../../verify/ts-dataflow"
import { catchIrHandlesP2002, checkCreateFirstCatchRecovery, emitUpsertSafe, extractEnclosingCatchIr } from "./extract-catch"
import {
  PRISMA_CUE_RE,
  PRISMA_RULE_IDS,
  checkTxClientEscape,
  eitherIgnored,
  enclosingTxInfo,
  exprMentionsIdent,
  extractCallSubKeys,
  findVarBinding,
  hasSpreadProp,
  hasTenantBypass,
  isFn,
  isValidCompositeFilter,
  isValidTenantFilterValue,
  objPropExpr,
  optCe,
  parsePrismaCall,
  propInitExpr,
  propKeyName,
  pushOb,
  walkLocal,
  type CallNode,
  type CreateConcurrencyMode,
  type ExtractCtx,
  type FieldProjectionMode,
  type FindBinding,
  type FnNode,
  type ObjNode,
  type PrismaCall,
  type PrismaObligation,
  type PrismaRaceIr,
  type PrismaRuleId,
  type ProjectionKind,
  type PropNode,
  type TenantScopeMode,
} from "./extract-helpers"
import { extractRacePlan } from "./race-source"
import { lowerProjectionFlow } from "./projection-flow"
import { lowerTenantModel } from "./tenant-model"
import { isTenantCompositeKey, lookupPrismaModel, type PrismaModelSchema, type PrismaSchemaInfo } from "./schema"

export { PRISMA_RULE_IDS, type CreateConcurrencyMode, type FieldProjectionMode, type PrismaObligation, type PrismaRuleId, type ProjectionKind, type TenantScopeMode }

const MUTATION_METHODS = new Set(["update", "updateMany", "delete", "deleteMany", "upsert"])
const FIND_ONE_METHODS = new Set(["findUnique", "findFirst"])

/** Fast predicate checking whether source text contains Prisma imports or client usage cues. */
export const hasPrismaFileCue = (code: string): boolean => PRISMA_CUE_RE.test(code)

const classifyWhereKey = (ctx: ExtractCtx, key: string, prop: PropNode, model: PrismaModelSchema): TenantScopeMode | undefined => {
  const val = propInitExpr(ctx.ts, prop)
  if (model.tenantFields.includes(key)) return isValidTenantFilterValue(ctx, val) ? "TenantScopedField" : undefined
  if (isTenantCompositeKey(model, key)) return isValidCompositeFilter(ctx, val, model, key) ? "CompositeUniqueWithTenant" : undefined
  return key === "AND" ? classifyAndClause(ctx, val, model) : undefined
}
const classifyWhereProp = (ctx: ExtractCtx, prop: PropNode, model: PrismaModelSchema): TenantScopeMode | undefined => {
  const key = propKeyName(ctx.ts, prop)
  return key === undefined ? undefined : classifyWhereKey(ctx, key, prop, model)
}
const scopeOrUndef = (mode: TenantScopeMode): TenantScopeMode | undefined => (mode === "UnscopedTenant" ? undefined : mode)
const classifyAndElement = (ctx: ExtractCtx, el: TsExpression, model: PrismaModelSchema): TenantScopeMode | undefined => {
  const inner = unwrapExpr(ctx.ts, el)
  if (!ctx.ts.isObjectLiteralExpression(inner) || hasSpreadProp(ctx.ts, inner)) return undefined
  return scopeOrUndef(classifyWhereObj(ctx, inner, model))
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
  if (ctx.ts.isObjectLiteralExpression(expr)) return hasSpreadProp(ctx.ts, expr) ? undefined : scopeOrUndef(classifyWhereObj(ctx, expr, model))
  return ctx.ts.isArrayLiteralExpression(expr) ? classifyAndElements(ctx, expr.elements, model) : undefined
}
const classifyWhereObj = (ctx: ExtractCtx, obj: ObjNode, model: PrismaModelSchema): TenantScopeMode => {
  for (const prop of obj.properties) {
    const mode = classifyWhereProp(ctx, prop, model)
    if (mode !== undefined) return mode
  }
  return "UnscopedTenant"
}
const inspectWhereExpr = (ctx: ExtractCtx, whereExpr: TsExpression, model: PrismaModelSchema): TenantScopeMode | "inconclusive" => {
  const inner = unwrapExpr(ctx.ts, whereExpr)
  if (!ctx.ts.isObjectLiteralExpression(inner) || hasSpreadProp(ctx.ts, inner)) return "inconclusive"
  return classifyWhereObj(ctx, inner, model)
}
const inspectArgObjWhere = (ctx: ExtractCtx, obj: ObjNode, model: PrismaModelSchema): TenantScopeMode | "inconclusive" => {
  const whereExpr = objPropExpr(ctx.ts, obj, "where")
  return whereExpr === undefined ? "UnscopedTenant" : inspectWhereExpr(ctx, whereExpr, model)
}
const evaluateMutationWhere = (ctx: ExtractCtx, call: CallNode, model: PrismaModelSchema): TenantScopeMode | "inconclusive" => {
  const arg0 = call.arguments[0]
  if (arg0 === undefined) return "UnscopedTenant"
  const obj = unwrapExpr(ctx.ts, arg0)
  return !ctx.ts.isObjectLiteralExpression(obj) || hasSpreadProp(ctx.ts, obj) ? "inconclusive" : inspectArgObjWhere(ctx, obj, model)
}
const lookupTenantModel = (ctx: ExtractCtx, pCall: PrismaCall): PrismaModelSchema | undefined => {
  if (!MUTATION_METHODS.has(pCall.method)) return undefined
  const model = lookupPrismaModel(ctx.schema, pCall.model)
  return model !== undefined && model.tenantFields.length > 0 ? model : undefined
}
const collectWhereKeys = (ctx: ExtractCtx, obj: ObjNode, model: PrismaModelSchema): string[] => {
  const keys: string[] = []
  for (const prop of obj.properties) {
    const k = propKeyName(ctx.ts, prop)
    if (k === undefined) continue
    const val = propInitExpr(ctx.ts, prop)
    if (k !== "AND") {
      if (model.tenantFields.includes(k) && !isValidTenantFilterValue(ctx, val)) continue
      if (isTenantCompositeKey(model, k) && !isValidCompositeFilter(ctx, val, model, k)) continue
      keys.push(k)
      continue
    }
    if (val !== undefined && ctx.ts.isObjectLiteralExpression(val) && !hasSpreadProp(ctx.ts, val)) keys.push(...collectWhereKeys(ctx, val, model))
    else if (val !== undefined && ctx.ts.isArrayLiteralExpression(val)) {
      val.elements.forEach((el) => {
        const inn = unwrapExpr(ctx.ts, el)
        if (ctx.ts.isObjectLiteralExpression(inn) && !hasSpreadProp(ctx.ts, inn)) keys.push(...collectWhereKeys(ctx, inn, model))
      })
    }
  }
  return keys
}
const mutationWhereKeys = (ctx: ExtractCtx, call: CallNode, model: PrismaModelSchema): readonly string[] => {
  const obj = call.arguments[0] !== undefined ? unwrapExpr(ctx.ts, call.arguments[0]) : undefined
  const w = obj !== undefined && ctx.ts.isObjectLiteralExpression(obj) ? objPropExpr(ctx.ts, obj, "where") : undefined
  return w !== undefined && ctx.ts.isObjectLiteralExpression(w) ? collectWhereKeys(ctx, w, model) : []
}
const emitTenantInconclusive = (ctx: ExtractCtx, pCall: PrismaCall, model: PrismaModelSchema): void => {
  const subject = `${pCall.clientText}.${pCall.model}.${pCall.method}`
  const tenantList = model.tenantFields.join(" / ")
  pushOb(
    ctx,
    {
      ruleId: "prisma/tenant-scope-missing",
      subject,
      safe: false,
      inconclusive: true,
      tenantScopeMode: "UnscopedTenant",
      whereKeys: [],
      tenantFields: model.tenantFields,
      compositeKeys: [],
      message: `Mutation "${subject}" uses a dynamic or spread where clause; tenant scoping (${tenantList}) cannot be proved.`,
      counterexample: `Spread or dynamic where expression can omit or overwrite tenant field "${model.tenantFields[0]}".`,
    },
    pCall.node
  )
}
const emitTenantOb = (ctx: ExtractCtx, pCall: PrismaCall, model: PrismaModelSchema, mode: TenantScopeMode): void => {
  const safe = mode !== "UnscopedTenant"
  const tenantList = model.tenantFields.join(" / ")
  const subject = `${pCall.clientText}.${pCall.model}.${pCall.method}`
  const msg = safe
    ? `Mutation "${subject}" scopes where with tenant key (${tenantList}).`
    : `Mutation "${subject}" on tenant-scoped model "${model.modelName}" omits or weakly filters ${tenantList} in where.`
  const ce = `Mutation "${subject}({ where: ... })" omits or negates tenant field "${model.tenantFields[0]}"; a request from tenant A can modify or delete rows belonging to tenant B.`
  const compositeKeys = model.compositeUniques.filter((c) => c.fields.some((f) => model.tenantFields.includes(f))).map((c) => c.name)
  pushOb(
    ctx,
    {
      ruleId: "prisma/tenant-scope-missing",
      subject,
      safe,
      tenantScopeMode: mode,
      whereKeys: mutationWhereKeys(ctx, pCall.node, model),
      tenantFields: model.tenantFields,
      compositeKeys,
      message: msg,
      ...optCe(safe, ce),
    },
    pCall.node
  )
}
const checkTenantScope = async (ctx: ExtractCtx, pCall: PrismaCall): Promise<void> => {
  const model = lookupTenantModel(ctx, pCall)
  if (model === undefined || hasTenantBypass(ctx, pCall.node)) return
  const lowered = await lowerTenantModel(ctx, pCall, model)
  const mode = evaluateMutationWhere(ctx, pCall.node, model)
  if (typeof lowered === "string") {
    emitTenantInconclusive(ctx, pCall, model)
    const last = ctx.obs.at(-1)!
    ctx.obs[ctx.obs.length - 1] = { ...last, incomplete: lowered }
  } else {
    emitTenantOb(ctx, pCall, model, mode === "inconclusive" ? "UnscopedTenant" : mode)
    const last = ctx.obs.at(-1)!
    ctx.obs[ctx.obs.length - 1] = { ...last, tenantModel: lowered }
  }
}

const isGuardIf = (ctx: ExtractCtx, n: TsNode, binding: FindBinding, createPos: number): boolean => {
  if (!ctx.ts.isIfStatement(n)) return false
  const pos = n.getStart(ctx.sf)
  return pos > binding.pos && pos <= createPos && exprMentionsIdent(ctx.ts, n.expression, binding.varName)
}
const isNullish = (ts: TsModule, e: TsExpression): boolean => {
  const u = unwrapExpr(ts, e)
  return u.kind === ts.SyntaxKind.NullKeyword || (ts.isIdentifier(u) && u.text === "undefined")
}
const exprChecksAbsent = (ts: TsModule, raw: TsExpression, varName: string): boolean => {
  const e = unwrapExpr(ts, raw)
  if (ts.isPrefixUnaryExpression(e) && e.operator === ts.SyntaxKind.ExclamationToken) return exprMentionsIdent(ts, e.operand, varName)
  if (!ts.isBinaryExpression(e)) return exprMentionsIdent(ts, e, varName)
  const op = e.operatorToken.kind
  const eq =
    op === ts.SyntaxKind.EqualsEqualsEqualsToken ||
    op === ts.SyntaxKind.EqualsEqualsToken ||
    op === ts.SyntaxKind.ExclamationEqualsEqualsToken ||
    op === ts.SyntaxKind.ExclamationEqualsToken
  return eq && ((exprMentionsIdent(ts, e.left, varName) && isNullish(ts, e.right)) || (exprMentionsIdent(ts, e.right, varName) && isNullish(ts, e.left)))
}
const guardCheckKind = async (ctx: ExtractCtx, fnBody: TsNode, binding: FindBinding, createPos: number): Promise<"absent" | "present" | "none"> => {
  let result: "absent" | "present" | "none" = "none"
  await walkLocal(ctx.ts, fnBody, async (n) => {
    if (result === "absent" || !isGuardIf(ctx, n, binding, createPos) || !ctx.ts.isIfStatement(n)) return
    result = exprChecksAbsent(ctx.ts, n.expression, binding.varName) ? "absent" : "present"
  })
  return result
}
const buildRaceIr = async (ctx: ExtractCtx, binding: FindBinding, createCall: PrismaCall, guardChecksAbsent: boolean): Promise<PrismaRaceIr> => {
  const tx = await enclosingTxInfo(ctx, createCall.node)
  return {
    model: createCall.model,
    findMethod: binding.call.method,
    findVar: binding.varName,
    findWhereKeys: extractCallSubKeys(ctx, binding.call.node, "where"),
    createDataKeys: extractCallSubKeys(ctx, createCall.node, "data"),
    isUpsert: false,
    inTransaction: tx.inTransaction,
    txIsolation: tx.txIsolation,
    findUsesTxClient: tx.cbParam !== undefined && binding.call.clientText === tx.cbParam,
    createUsesTxClient: tx.cbParam !== undefined && createCall.clientText === tx.cbParam,
    guardChecksAbsent,
    catchInfo: await extractEnclosingCatchIr(ctx, createCall.node),
    plan: await extractRacePlan(ctx, createCall),
  }
}
const classifyRaceSafetyFromIr = (ir: PrismaRaceIr): CreateConcurrencyMode => {
  if (ir.isUpsert) return "AtomicUpsert"
  if (ir.inTransaction && ir.txIsolation === "Serializable" && ir.findUsesTxClient && ir.createUsesTxClient) return "SerializableTransaction"
  return catchIrHandlesP2002(ir.catchInfo) ? "UniqueConstraintRetry" : "UnguardedFindThenCreate"
}
const emitRaceForPair = async (ctx: ExtractCtx, binding: FindBinding, createCall: PrismaCall, guardChecksAbsent: boolean): Promise<void> => {
  if (eitherIgnored(ctx, binding.call.node, createCall.node)) return
  const raceIr = await buildRaceIr(ctx, binding, createCall, guardChecksAbsent)
  const mode = classifyRaceSafetyFromIr(raceIr),
    safe = mode !== "UnguardedFindThenCreate",
    subject = `${createCall.clientText}.${createCall.model}.create`
  const msg = safe
    ? `Find-then-create on "${createCall.model}" is protected by ${mode}.`
    : `Unguarded "${binding.call.method}" followed by "${createCall.model}.create" races under concurrency.`
  const ce = `Two concurrent requests both execute "${createCall.model}.${binding.call.method}(...)" and see null, then both call "${createCall.model}.create(...)"; one duplicates or fails with P2002.`
  pushOb(ctx, { ruleId: "prisma/find-then-create-race", subject, safe, createMode: mode, raceIr, message: msg, ...optCe(safe, ce) }, createCall.node)
}
const collectFindCreateNode = async (ctx: ExtractCtx, n: TsNode, finds: FindBinding[], creates: PrismaCall[]): Promise<void> => {
  const binding = await findVarBinding(ctx, n, (p) => FIND_ONE_METHODS.has(p.method))
  if (binding !== undefined) finds.push(binding)
  const pCall = await parsePrismaCall(ctx, n)
  if (pCall !== undefined && pCall.method === "create") creates.push(pCall)
}
const matchCreateToFind = async (ctx: ExtractCtx, body: TsNode, finds: readonly FindBinding[], createCall: PrismaCall, reported: Set<number>): Promise<void> => {
  const createPos = createCall.node.getStart(ctx.sf)
  if (reported.has(createPos)) return
  for (const f of finds) {
    if (f.call.model !== createCall.model || f.pos >= createPos) continue
    const gk = await guardCheckKind(ctx, body, f, createPos)
    if (gk === "none") continue
    reported.add(createPos)
    await emitRaceForPair(ctx, f, createCall, gk === "absent")
    return
  }
}
const checkFindCreateInFn = async (ctx: ExtractCtx, fn: FnNode): Promise<void> => {
  if (fn.body === undefined) return
  const body = fn.body
  const finds: FindBinding[] = []
  const creates: PrismaCall[] = []
  await walkLocal(ctx.ts, body, async (n) => await collectFindCreateNode(ctx, n, finds, creates))
  const reported = new Set<number>()
  for (const c of creates) {
    await matchCreateToFind(ctx, body, finds, c, reported)
    if (!reported.has(c.node.getStart(ctx.sf))) await checkCreateFirstCatchRecovery(ctx, c)
  }
}

const checkSensitiveInFn = async (ctx: ExtractCtx, fn: FnNode): Promise<void> => {
  if (ctx.schema === undefined || fn.body === undefined) return
  const flow = await lowerProjectionFlow(ctx, fn)
  if (flow === undefined) return
  for (const [site, { call, model }] of flow.calls) {
    if (eitherIgnored(ctx, call.node, fn)) continue
    const paths = flow.paths.filter((p) => p.sources.includes(site) || p.reason !== undefined)
    if (paths.length === 0) continue
    const relevant = paths.flatMap((p) => p.fields.filter((f) => f.site === site && model.sensitiveFields.includes(f.column)))
    const safe = relevant.every((origin) => origin.present.kind === "constant" && !origin.present.value)
    const mode = paths.find((p) => p.sources.includes(site))?.mode
    const projectionMode: FieldProjectionMode = !safe
      ? "FullModelReturn"
      : mode === "select"
        ? "SelectExcludesSensitive"
        : mode === "omit"
          ? "OmitExcludesSensitive"
          : "MappedSafeReturn"
    const subject = `${call.clientText}.${call.model}.${call.method}`
    pushOb(
      ctx,
      {
        ruleId: "prisma/sensitive-field-leak",
        subject,
        safe,
        projectionMode,
        paths,
        projectionSite: site,
        sensitiveFields: model.sensitiveFields,
        projectedFields: model.fields,
        projectionKind: mode ?? "full",
        message: `Returned data derived from "${subject}" exposes a schema-sensitive value.`,
      },
      call.node
    )
  }
}

const visitNode = async (ctx: ExtractCtx, node: TsNode): Promise<void> => {
  if (ctx.ts.isCallExpression(node)) {
    await checkTxClientEscape(ctx, node)
    const pCall = await parsePrismaCall(ctx, node)
    if (pCall !== undefined) {
      await checkTenantScope(ctx, pCall)
      await emitUpsertSafe(ctx, pCall)
    }
  }
  if (isFn(ctx.ts, node)) {
    await checkFindCreateInFn(ctx, node)
    await checkSensitiveInFn(ctx, node)
  }
  await forEachChildAsync(node, async (child) => await visitNode(ctx, child))
}
/** Extract Prisma formal verification obligations from a single TypeScript/JavaScript source file. */
export const extractPrismaObligationsFromCodeFile = async (
  ts: TsModule,
  astCache: SharedAstCache | undefined,
  file: string,
  code: string,
  schema: PrismaSchemaInfo | undefined,
  existingSf?: TsSourceFile,
  prog?: DataflowProgram
): Promise<readonly PrismaObligation[]> => {
  if (!hasPrismaFileCue(code)) return []
  const p = prog ?? (await createDataflowProgram(ts, [{ path: file, code }]))
  const progSf = p.getSourceFile(file)
  const sf = progSf ?? existingSf ?? (await getCachedAst(ts, astCache, file, code))
  const ctx: ExtractCtx = { ts, sf, lines: code.split(/\r?\n/), file, schema, obs: [], ...(progSf !== undefined ? { prog: p } : {}) }
  await visitNode(ctx, ctx.sf)
  return ctx.obs
}
