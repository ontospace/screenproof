// TypeScript AST extractor for Prisma tx escape, tenant scope, find-then-create race, and sensitive field leaks.
import { getCachedAst, unwrapExpr, type SharedAstCache, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "../../verify/ast-utils"
import {
  PRISMA_CUE_RE,
  PRISMA_RULE_IDS,
  checkTxClientEscape,
  eitherIgnored,
  exprMentionsIdent,
  findAncestor,
  findVarBinding,
  hasIgnoreComment,
  hasSpreadProp,
  hasTenantBypass,
  isFn,
  isInTxCallback,
  isKeywordKind,
  isValidCompositeFilter,
  isValidTenantFilterValue,
  objPropExpr,
  optCe,
  parsePrismaCall,
  propInitExpr,
  propKeyName,
  pushOb,
  resolveModelCall,
  unwrapAll,
  walkLocal,
  type CallNode,
  type CreateConcurrencyMode,
  type ExtractCtx,
  type FieldProjectionMode,
  type FindBinding,
  type FnNode,
  type ModelCall,
  type ObjNode,
  type PatNode,
  type PrismaCall,
  type PrismaObligation,
  type PrismaRuleId,
  type ProjectionKind,
  type PropNode,
  type TenantScopeMode,
} from "./extract-helpers"
import { isTenantCompositeKey, lookupPrismaModel, type PrismaModelSchema, type PrismaSchemaInfo } from "./schema"

export { PRISMA_RULE_IDS, type CreateConcurrencyMode, type FieldProjectionMode, type PrismaObligation, type PrismaRuleId, type ProjectionKind, type TenantScopeMode }

const MUTATION_METHODS = new Set(["update", "updateMany", "delete", "deleteMany", "upsert"])
const FIND_METHODS = new Set(["findUnique", "findUniqueOrThrow", "findFirst", "findFirstOrThrow", "findMany"])
const FIND_ONE_METHODS = new Set(["findUnique", "findFirst"])
const P2002_RE = /\bP2002\b/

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
const checkTenantScope = (ctx: ExtractCtx, pCall: PrismaCall): void => {
  const model = lookupTenantModel(ctx, pCall)
  if (model === undefined || hasTenantBypass(ctx, pCall.node)) return
  const mode = evaluateMutationWhere(ctx, pCall.node, model)
  if (mode === "inconclusive") emitTenantInconclusive(ctx, pCall, model)
  else emitTenantOb(ctx, pCall, model, mode)
}

const blockHasP2002Literal = (ts: TsModule, block: TsNode): boolean => {
  let found = false
  walkLocal(ts, block, (n) => {
    if (found) return
    if ((ts.isStringLiteral(n) || ts.isNoSubstitutionTemplateLiteral(n)) && P2002_RE.test(n.text)) found = true
  })
  return found
}
const catchHasP2002 = (ctx: ExtractCtx, cur: TsNode): boolean => ctx.ts.isTryStatement(cur) && cur.catchClause !== undefined && blockHasP2002Literal(ctx.ts, cur.catchClause.block)
const isHandledByP2002 = (ctx: ExtractCtx, node: TsNode): boolean => findAncestor(node, (cur) => catchHasP2002(ctx, cur)) !== undefined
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
  const obj = pCall.node.arguments[0] !== undefined ? unwrapExpr(ctx.ts, pCall.node.arguments[0]) : undefined
  return pCall.node.arguments[0] === undefined
    ? "FullModelReturn"
    : obj !== undefined && ctx.ts.isObjectLiteralExpression(obj)
      ? classifyArgProjection(ctx, obj, model.sensitiveFields)
      : undefined
}
const extractProjected = (ctx: ExtractCtx, pCall: PrismaCall, mode: FieldProjectionMode): { kind: ProjectionKind; fields: readonly string[] } => {
  if (mode === "MappedSafeReturn") return { kind: "destructure", fields: [] }
  const obj = pCall.node.arguments[0] !== undefined ? unwrapExpr(ctx.ts, pCall.node.arguments[0]) : undefined
  if (obj === undefined || !ctx.ts.isObjectLiteralExpression(obj)) return { kind: "full", fields: [] }
  const pick = (clause: string, isOmit: boolean): { kind: ProjectionKind; fields: readonly string[] } | undefined => {
    const node = objPropExpr(ctx.ts, obj, clause)
    if (node === undefined || !ctx.ts.isObjectLiteralExpression(node)) return undefined
    const keep = (e: TsExpression | undefined) => (isOmit ? isKeywordKind(e, ctx.ts.SyntaxKind.TrueKeyword) : !isKeywordKind(e, ctx.ts.SyntaxKind.FalseKeyword))
    return {
      kind: isOmit ? "omit" : "select",
      fields: node.properties.map((p) => (keep(propInitExpr(ctx.ts, p)) ? propKeyName(ctx.ts, p) : undefined)).filter((k): k is string => k !== undefined),
    }
  }
  return pick("select", false) ?? pick("omit", true) ?? { kind: "full", fields: [] }
}
const emitSensitiveOb = (ctx: ExtractCtx, pCall: PrismaCall, model: PrismaModelSchema, mode: FieldProjectionMode, anchor: TsNode): void => {
  if (eitherIgnored(ctx, pCall.node, anchor)) return
  const safe = mode !== "FullModelReturn"
  const fields = model.sensitiveFields.join(", ")
  const subject = `${pCall.clientText}.${pCall.model}.${pCall.method}`
  const msg = safe ? `Return of "${subject}" excludes sensitive field(s) [${fields}] via ${mode}.` : `Direct return of "${subject}" exposes sensitive field(s) [${fields}].`
  const ce = `Direct return of "${pCall.model}.${pCall.method}(...)" exposes sensitive field(s) [${fields}] without select/omit exclusion.`
  const proj = extractProjected(ctx, pCall, mode)
  const projectedFields = mode === "MappedSafeReturn" ? model.sensitiveFields : proj.fields
  pushOb(
    ctx,
    {
      ruleId: "prisma/sensitive-field-leak",
      subject,
      safe,
      projectionMode: mode,
      sensitiveCount: model.sensitiveFields.length,
      sensitiveFields: model.sensitiveFields,
      projectedFields,
      projectionKind: proj.kind,
      message: msg,
      ...optCe(safe, ce),
    },
    anchor
  )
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
  const source = restVar !== undefined ? destructureSource(ctx, unwrapAll(ctx.ts, node.initializer), findVars) : undefined
  if (source !== undefined && restVar !== undefined) saveIfSensitiveDropped(node.name, restVar, source, safeVars)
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
const objReaddsSensitive = (ctx: ExtractCtx, obj: ObjNode, sensitive: readonly string[]): boolean => {
  const sensSet = new Set(sensitive)
  return obj.properties.some((p) => {
    const k = propKeyName(ctx.ts, p)
    return k !== undefined && sensSet.has(k)
  })
}
const checkSpreadReturn = (ctx: ExtractCtx, obj: ObjNode, anchor: TsNode, findVars: ReadonlyMap<string, ModelCall>, safeVars: ReadonlyMap<string, ModelCall>): void => {
  for (const prop of obj.properties) {
    if (!ctx.ts.isSpreadAssignment(prop)) continue
    const inner = unwrapAll(ctx.ts, prop.expression)
    const direct = directFindModelCall(ctx, inner)
    if (direct !== undefined) {
      emitEntryProjection(ctx, direct, anchor)
      continue
    }
    if (!ctx.ts.isIdentifier(inner)) continue
    const safeEntry = safeVars.get(inner.text)
    if (safeEntry !== undefined) {
      const mode: FieldProjectionMode = objReaddsSensitive(ctx, obj, safeEntry.model.sensitiveFields) ? "FullModelReturn" : "MappedSafeReturn"
      emitSensitiveOb(ctx, safeEntry.call, safeEntry.model, mode, anchor)
      continue
    }
    const bound = findVars.get(inner.text)
    if (bound !== undefined) emitEntryProjection(ctx, bound, anchor)
  }
}
const checkReturnExpr = (ctx: ExtractCtx, expr: TsExpression, anchor: TsNode, findVars: ReadonlyMap<string, ModelCall>, safeVars: ReadonlyMap<string, ModelCall>): void => {
  const inner = unwrapAll(ctx.ts, expr)
  const direct = directFindModelCall(ctx, inner)
  if (direct !== undefined) emitEntryProjection(ctx, direct, anchor)
  else if (ctx.ts.isIdentifier(inner)) checkIdentReturn(ctx, inner.text, anchor, findVars, safeVars)
  else if (ctx.ts.isObjectLiteralExpression(inner)) checkSpreadReturn(ctx, inner, anchor, findVars, safeVars)
}
const saveFindVar = (ctx: ExtractCtx, n: TsNode, findVars: Map<string, ModelCall>): void => {
  const binding = findVarBinding(ctx, n, (p) => FIND_METHODS.has(p.method))
  const entry = binding !== undefined ? resolveModelCall(ctx, binding.call) : undefined
  if (binding !== undefined && entry !== undefined) findVars.set(binding.varName, entry)
}
const visitSensitiveNode = (ctx: ExtractCtx, n: TsNode, findVars: Map<string, ModelCall>, safeVars: Map<string, ModelCall>): void => {
  saveFindVar(ctx, n, findVars)
  recordDestructureSafe(ctx, n, findVars, safeVars)
  if (ctx.ts.isReturnStatement(n) && n.expression !== undefined) checkReturnExpr(ctx, n.expression, n, findVars, safeVars)
}
const checkSensitiveInFn = (ctx: ExtractCtx, fn: FnNode): void => {
  if (ctx.schema === undefined || fn.body === undefined) return
  const findVars = new Map<string, ModelCall>(),
    safeVars = new Map<string, ModelCall>()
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
const visitNode = (ctx: ExtractCtx, node: TsNode): void => {
  if (ctx.ts.isCallExpression(node)) {
    checkTxClientEscape(ctx, node)
    const pCall = parsePrismaCall(ctx, node)
    if (pCall !== undefined) {
      checkTenantScope(ctx, pCall)
      emitUpsertSafe(ctx, pCall)
    }
  }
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
  const ctx: ExtractCtx = { ts, sf: existingSf ?? getCachedAst(ts, astCache, file, code), lines: code.split(/\r?\n/), file, schema, obs: [] }
  visitNode(ctx, ctx.sf)
  return ctx.obs
}
