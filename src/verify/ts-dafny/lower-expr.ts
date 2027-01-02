import { mapAsync } from "../../lang/ts/async"
import { invokeObservation, type Observation } from "./lower-observation"
import type { FlatMapProjection } from "./literal-flat-map"
import { callbackContext, conditionalArrayCallback } from "./lower-array-presence"
import { indexedOrBlock, lowerMappedCallback } from "./lower-array-callback"
import { liftReferenceOption } from "./reference-targets"
import { lowerJsCondition } from "./lower-js-condition"
import { ownRecordProperty, projectAccess, requiredReceiver } from "./projection"
import { lowerMethodChain } from "./lower-method-chain"
import { lowerSingleSpread, projectSingleSetSpread } from "./reference-spreads"
// Lowers TypeScript expressions and LemmaScript contract expressions to Dafny IR.
import type { TsExpression, TsModule } from "./../ast-utils"
import type { ModuleValue } from "./module-context"
import { boundConstant, boundContractCall, lowerBoundCall, lowerBoundTsCall } from "./module-call"
import { parseContractExpr as parseContractExprBase } from "./contract-expr"
import { intrinsicNumber, type IntrinsicRef } from "./intrinsic-bindings"
import { lowerFindCall, lowerFindIndexCall, lowerFlatMapCall, lowerReduceCall } from "./lower-array-ho"
import { checkCrossFamilyAsCast, checkLooseEquality, lowerConditionalValue, lowerNullishCoalesce, lowerNullishEquality } from "./lower-expr-guards"
import { emitMiniExpr, lowerFilterCall } from "./lower-expr-helpers"
import { inferExprType, isMapExpr, isOptionExpr, isSetExpr, lowerArrayIsArray, lowerObjectLiteral, lowerTypeofCheck, resolveDiscriminatedCheck } from "./lower-expr-types"
import { lowerMathCall, lowerMethodArguments, lowerMethodCall, lowerNumberStaticCall, lowerSameValueCall, lowerStringConversion } from "./lower-methods"
import { lowerReferenceArrayEdit } from "./lower-reference-array-edit"
import { lowerMapConstruction } from "./lower-reference-map"
import { literalOwnKeys } from "./lower-key-literals"
import { lowerRecordOperation } from "./lower-record-keys"
import { lowerScalarSetCopy } from "./lower-reference-set"
import { extractNotNullGuardPaths, substExprDeep } from "./lower-soundness"
import { PRIM_BIGINT, PRIM_INT, resolveTypeAlias, type TypeEnv } from "./lower-types"
import { deferUtf16, isUtf16ClampedMethod, isUtf16Method, isUtf16SearchMethod, lowerFromCharCode, lowerUtf16Binary, lowerUtf16Iterator, lowerUtf16SameValue } from "./lower-utf16"
import type { IrBinOp, IrExpr, IrFunction, IrType, IrTypeDecl, TrustBoundaryNote } from "./types"

export interface ExprLowerCtx {
  readonly flatMaps?: WeakMap<IrExpr, FlatMapProjection>
  readonly observation?: Observation
  readonly readArraySlot?: (elem: IrType) => void
  readonly ts: TsModule
  readonly filePath: string
  readonly resolveValue?: (node: TsExpression) => Promise<ModuleValue | undefined>
  readonly resolveContractValue?: (name: string, member?: string) => Promise<ModuleValue | undefined>
  readonly knownFns: ReadonlySet<string>
  readonly fnNameMap: ReadonlyMap<string, string>
  readonly constTypes?: ReadonlyMap<string, IrType>
  readonly constNames: ReadonlySet<string>
  readonly usePrelude: (helper: string) => void
  readonly addTrustNote: (note: TrustBoundaryNote) => void
  readonly contractOwner?: Pick<TrustBoundaryNote, "name" | "dafnyName" | "line">
  readonly lineOfPos: (pos: number) => number
  readonly varTypes?: ReadonlyMap<string, "int" | "real" | "bool" | "string" | "seq" | "set" | "map" | "unknown">
  readonly allowBareResult?: boolean
  readonly realMode?: boolean
  readonly resolveIntrinsic?: (expr: TsExpression) => Promise<IntrinsicRef | undefined>
  readonly resolveContractIntrinsic?: (name: string, member?: string) => Promise<IntrinsicRef | undefined>
  readonly isIntrinsicAliasDeclaration?: (decl: import("../../lang/ts").VariableDeclaration) => Promise<boolean>
  readonly referenceMutationSites?: Set<number>
  readonly freshTemp?: (prefix: string) => string
  readonly allocLocal?: (raw: string) => string
  readonly ghostBindings?: Set<string>
  readonly localNameMap?: ReadonlyMap<string, string>
  readonly readLocal?: (node: import("../../lang/ts").Identifier, value: IrExpr) => Promise<IrExpr>
  readonly narrowedOptions?: ReadonlySet<string>
  readonly irVarTypes?: ReadonlyMap<string, IrType>
  readonly typeDecls?: ReadonlyMap<string, IrTypeDecl>
  readonly typeEnv?: TypeEnv
  readonly fnReturnTypes?: ReadonlyMap<string, IrType>
  readonly helperReturnTypes?: Map<string, IrType>
  readonly expectedType?: IrType
  readonly resultType?: IrType
  readonly variableTypeHint?: (node: import("../../lang/ts").VariableDeclaration, actual: IrType | undefined) => Promise<IrType | undefined>
  readonly isPureCall?: (name: string) => { readonly params: readonly import("./types").IrParam[]; readonly requires: readonly IrExpr[] } | undefined
  readonly registerHelper?: (fn: IrFunction, sourceBody?: IrExpr) => void
}

const mapBinOp = (ts: TsModule, kind: import("../../lang/ts").SyntaxKind): IrBinOp | undefined => {
  switch (kind) {
    case ts.SyntaxKind.PlusToken:
      return "+"
    case ts.SyntaxKind.MinusToken:
      return "-"
    case ts.SyntaxKind.AsteriskToken:
      return "*"
    case ts.SyntaxKind.SlashToken:
      return "/"
    case ts.SyntaxKind.PercentToken:
      return "%"
    case ts.SyntaxKind.EqualsEqualsToken:
    case ts.SyntaxKind.EqualsEqualsEqualsToken:
      return "=="
    case ts.SyntaxKind.ExclamationEqualsToken:
    case ts.SyntaxKind.ExclamationEqualsEqualsToken:
      return "!="
    case ts.SyntaxKind.LessThanToken:
      return "<"
    case ts.SyntaxKind.LessThanEqualsToken:
      return "<="
    case ts.SyntaxKind.GreaterThanToken:
      return ">"
    case ts.SyntaxKind.GreaterThanEqualsToken:
      return ">="
    case ts.SyntaxKind.AmpersandAmpersandToken:
      return "&&"
    case ts.SyntaxKind.BarBarToken:
      return "||"
    case ts.SyntaxKind.InKeyword:
      return "in"
    default:
      return undefined
  }
}

const lowerArrayHigherOrder = async (node: import("../../lang/ts").CallExpression, method: string, target: IrExpr, ctx: ExprLowerCtx): Promise<IrExpr | undefined> => {
  if (method === "filter") return await lowerFilterCall(node, target, ctx, lowerTsExpr)
  if (method === "reduce") return await lowerReduceCall(node, target, ctx, lowerTsExpr)
  if (method === "find") return await lowerFindCall(node, target, ctx, lowerTsExpr)
  if (method === "findIndex") return await lowerFindIndexCall(node, target, ctx, lowerTsExpr)
  if (method === "flatMap") return await lowerFlatMapCall(node, target, ctx, lowerTsExpr)
  const { ts } = ctx
  const cb = node.arguments[0]
  const array = resolveTypeAlias(inferExprType(target, ctx), ctx.typeDecls)
  if (!cb || node.arguments.length !== 1 || array.kind !== "seq") return
  const input = array.elem
  const body = ts.isArrowFunction(cb) || ts.isFunctionExpression(cb) ? cb : undefined
  const param = body?.parameters[0]
  if (body && (!param || body.parameters.length !== 1 || !ts.isIdentifier(param.name) || param.initializer || param.dotDotDotToken || ts.isBlock(body.body))) return
  // A resolved unary predicate receives just the element. Lower it through
  // the ordinary call path, including all callee obligations and effects.
  const predicate = ts.isIdentifier(cb) && (method === "some" || method === "every") ? await ctx.resolveValue?.(cb) : undefined
  if (!body && (predicate?.kind !== "function" || predicate.parameters.length !== 1)) return
  const paramName = param && ts.isIdentifier(param.name) ? param.name.text : (ctx.freshTemp?.("spElement") ?? "spElement")
  const child = callbackContext(ctx, paramName, input.kind === "option" && input.holeOnly ? input.inner : input)
  const bodyIr = predicate
    ? await lowerBoundCall(predicate, [{ kind: "var", name: paramName }], child)
    : body && !ts.isBlock(body.body)
      ? await lowerTsExpr(body.body, child)
      : undefined
  if (!bodyIr) return
  const k = ctx.freshTemp ? ctx.freshTemp("spK") : "spK"
  const inBounds: IrExpr = {
    kind: "binop",
    op: "&&",
    left: { kind: "binop", op: "<=", left: { kind: "int", value: 0 }, right: { kind: "var", name: k } },
    right: { kind: "binop", op: "<", left: { kind: "var", name: k }, right: { kind: "len", target } },
  }
  return conditionalArrayCallback(method, target, paramName, k, inBounds, bodyIr, child, input)
}

const isFreshArrayCopy = (ts: TsModule, obj: TsExpression): boolean =>
  ts.isArrayLiteralExpression(obj) ||
  (ts.isCallExpression(obj) && ts.isPropertyAccessExpression(obj.expression) && ["slice", "concat", "filter", "map", "flatMap", "toReversed"].includes(obj.expression.name.text))
const lowerIntrinsicCall = async (ref: IntrinsicRef, args: readonly IrExpr[], ctx: ExprLowerCtx): Promise<IrExpr | undefined> => {
  const { owner, member } = ref
  if ((owner === "BigInt" || owner === "Number") && member === undefined && args.length === 1) {
    const name = owner === "BigInt" ? "SpBigIntOfNumber" : "SpNumberOfBigInt"
    ctx.usePrelude(name)
    return { kind: "call", name, args, returnType: owner === "BigInt" ? PRIM_BIGINT : PRIM_INT }
  }
  if (owner === "String" && member === undefined && args.length === 1) return lowerStringConversion(args[0]!, ctx)
  if (owner === "String" && member === "fromCharCode") return lowerFromCharCode(args, ctx)
  if (owner === "Math" && member !== undefined) return lowerMathCall(member, args, ctx)
  if (owner === "Number" && member !== undefined) return await lowerNumberStaticCall(member, args, ctx)
  if (owner === "Object" && member === "is") return (args.length === 2 ? lowerUtf16SameValue(args[0]!, args[1]!, ctx) : undefined) ?? lowerSameValueCall(args)
  if (owner === "Object" && member === "hasOwn" && args.length === 2) return await ownRecordProperty(args[0]!, args[1]!, ctx)
  if (owner === "Object" && args.length === 1 && (member === "keys" || member === "fromEntries")) return lowerRecordOperation(member, args[0]!, ctx)
  if (owner === "Array" && member === "isArray" && args.length === 1) return await lowerArrayIsArray(args[0]!, ctx)
  return undefined
}
const lowerIntrinsicConstant = (ref: IntrinsicRef | undefined): IrExpr | undefined => {
  if (ref === undefined) return undefined
  if (ref.owner === "undefined" && ref.member === undefined) return { kind: "null", isUndefined: true }
  const value = intrinsicNumber(ref)
  return value === undefined ? undefined : Number.isSafeInteger(value) ? { kind: "int", value } : { kind: "real", value, raw: String(value) }
}
const lowerMemberCall = async (node: import("../../lang/ts").CallExpression, obj: TsExpression, method: string, target: IrExpr, ctx: ExprLowerCtx): Promise<IrExpr> => {
  const operandCtx = { ...ctx, expectedType: undefined }
  if (["every", "some", "map", "filter", "reduce", "find", "findIndex", "flatMap"].includes(method)) {
    const receiver = requiredReceiver(target, ctx)
    const array = resolveTypeAlias(inferExprType(receiver, operandCtx), ctx.typeDecls)
    ctx.readArraySlot?.(array.kind === "seq" ? array.elem : { kind: "unknown" })
    const ho =
      method === "map" && indexedOrBlock(node.arguments[0], ctx)
        ? await lowerMappedCallback(node, receiver, ctx, lowerTsExpr)
        : await lowerArrayHigherOrder(node, method, receiver, operandCtx)
    if (ho !== undefined) return ho
  } else {
    const args = await lowerMethodArguments(method, target, node.arguments, operandCtx, lowerTsExpr)
    if (method === "reverse" && args.length === 0 && isFreshArrayCopy(ctx.ts, obj)) {
      ctx.usePrelude("SeqReverse")
      return { kind: "call", name: "SeqReverse", args: [target], sourceMethod: method }
    }
    const call = await lowerMethodCall(target, method, args, ctx.usePrelude, ctx.varTypes, ctx)
    if (call !== undefined) return call
  }
  ctx.addTrustNote({
    name: `${obj.getText()}.${method}`,
    reason: `Method call ".${method}(...)" cannot be soundly lowered.`,
    line: ctx.lineOfPos(node.getStart()),
    filePath: ctx.filePath,
    kind: "unlowerable-call",
  })
  return { kind: "raw", code: `/* unlowerable: ${method} */ __Unlowerable__` }
}

const lowerCallExpr = async (node: import("../../lang/ts").CallExpression, ctx: ExprLowerCtx): Promise<IrExpr> => {
  const { ts } = ctx
  const operandCtx = { ...ctx, expectedType: undefined }
  if (ctx.observation?.bound && ctx.observation.call === node) return invokeObservation(ctx, await lowerTsExpr(node.arguments[0]!, operandCtx))
  const intrinsic = await ctx.resolveIntrinsic?.(node.expression)
  if (intrinsic !== undefined) {
    if (intrinsic.owner === "Object" && intrinsic.member === "keys" && node.arguments.length === 1) {
      const literal = await literalOwnKeys(node.arguments[0]!, operandCtx, lowerTsExpr)
      if (literal) return literal
    }
    const args = await mapAsync(node.arguments, async (a) => await lowerTsExpr(a, operandCtx))
    const lowered = await lowerIntrinsicCall(intrinsic, args, ctx)
    if (lowered !== undefined) return lowered
    if (intrinsic.owner === "Array" && intrinsic.member === "from" && args.length === 1 && args[0] !== undefined) {
      const arg = node.arguments[0]
      if (arg !== undefined && ts.isArrayLiteralExpression(arg)) return args[0]
      if (args[0].kind === "field" && args[0].field === "Keys" && isMapExpr(args[0].target, ctx)) return args[0]
      const iterator = lowerUtf16Iterator(args[0], ctx)
      if (iterator !== undefined) return iterator
    }
    ctx.addTrustNote({
      name: node.expression.getText(),
      reason: `Intrinsic call "${node.expression.getText()}(...)" is outside the supported lowering.`,
      line: ctx.lineOfPos(node.getStart()),
      filePath: ctx.filePath,
      kind: "unlowerable-call",
    })
    return { kind: "raw", code: "/* unlowerable-intrinsic */ __Unlowerable__" }
  }
  const binding = await ctx.resolveValue?.(node.expression)
  if (binding?.kind === "function") return await lowerBoundTsCall(binding, node, ctx, lowerTsExpr)
  const arrayEdit = await lowerReferenceArrayEdit(node, ctx, lowerTsExpr)
  if (arrayEdit) return arrayEdit
  const access = node.expression
  if (ts.isPropertyAccessExpression(access) || ts.isElementAccessExpression(access)) {
    const method = ts.isPropertyAccessExpression(access) ? access.name.text : ts.isStringLiteralLike(access.argumentExpression) ? access.argumentExpression.text : undefined
    if (method !== undefined) return await lowerMemberCall(node, access.expression, method, await lowerTsExpr(access.expression, operandCtx), ctx)
  }
  const args = await mapAsync(node.arguments, async (a) => await lowerTsExpr(a, operandCtx))
  if (ts.isIdentifier(node.expression)) {
    const name = node.expression.text
    const mapped = ctx.fnNameMap.get(name) ?? name
    if (ctx.resolveValue || !ctx.knownFns.has(name)) {
      ctx.addTrustNote({
        name,
        reason: `External/unlowered call "${name}(...)" modeled as a trust boundary.`,
        line: ctx.lineOfPos(node.getStart()),
        filePath: ctx.filePath,
        kind: "unlowerable-call",
      })
    }
    return { kind: "call", name: mapped, args }
  }
  ctx.addTrustNote({
    name: node.expression.getText(),
    reason: `Indirect call "${node.expression.getText()}(...)" cannot be soundly lowered.`,
    line: ctx.lineOfPos(node.getStart()),
    filePath: ctx.filePath,
    kind: "unlowerable-call",
  })
  return { kind: "raw", code: "/* unlowerable-call */ __Unlowerable__" }
}

const lowerTemplateExpr = async (node: import("../../lang/ts").TemplateExpression, ctx: ExprLowerCtx): Promise<IrExpr> => {
  let acc: IrExpr = { kind: "string", value: node.head.text }
  for (const span of node.templateSpans) {
    const raw = await lowerTsExpr(span.expression, ctx)
    const conv = lowerStringConversion(raw, ctx)
    if (conv === undefined) {
      ctx.addTrustNote({
        name: span.expression.getText().slice(0, 30),
        reason: "Template interpolation of non-primitive/unknown type cannot be soundly lowered.",
        line: ctx.lineOfPos(span.expression.getStart()),
        filePath: ctx.filePath,
        kind: "unlowerable-expr",
      })
      return { kind: "raw", code: "/* unlowerable-template */ __Unlowerable__" }
    }
    acc = { kind: "binop", op: "+", left: acc, right: conv }
    if (span.literal.text.length > 0) acc = { kind: "binop", op: "+", left: acc, right: { kind: "string", value: span.literal.text } }
  }
  return acc
}

/** Lower a TypeScript expression AST node into an `IrExpr`. */
export const lowerTsExpr = async (expr: TsExpression, ctx: ExprLowerCtx): Promise<IrExpr> => {
  const { ts } = ctx
  if (ts.isOptionalChain(expr)) {
    const chain = await lowerMethodChain(expr, ctx, lowerTsExpr, lowerMemberCall)
    if (chain) return chain
  }
  if (ts.isAsExpression(expr)) {
    const inner = await lowerTsExpr(expr.expression, ctx)
    await checkCrossFamilyAsCast(ts, expr, inner, ctx, ctx.typeEnv)
    return inner
  }
  if (ts.isParenthesizedExpression(expr) || ts.isSatisfiesExpression(expr)) return await lowerTsExpr(expr.expression, ctx)
  if (ts.isNonNullExpression(expr)) {
    const value = await lowerTsExpr(expr.expression, ctx)
    // A TypeScript assertion cannot turn a missing array element into a value.
    if (ctx.typeEnv?.slotValues && value.kind !== "field") return value
    return isOptionExpr(value, ctx) ? { kind: "field", target: value, field: "value", unwrapOption: true } : value
  }
  if (ts.isNumericLiteral(expr)) {
    const raw = expr.text
    return raw.includes(".") || raw.includes("e") || raw.includes("E") ? { kind: "real", value: Number(raw), raw } : { kind: "int", value: Number(raw) }
  }
  if (ts.isBigIntLiteral(expr)) {
    const exact = BigInt(expr.text.replace(/_|n$/g, "")).toString()
    return { kind: "int", value: Number(exact), raw: exact }
  }
  if (ts.isStringLiteral(expr) || ts.isNoSubstitutionTemplateLiteral(expr)) {
    return { kind: "string", value: expr.text }
  }
  if (ts.isTemplateExpression(expr)) return await lowerTemplateExpr(expr, ctx)
  if (expr.kind === ts.SyntaxKind.TrueKeyword) return { kind: "bool", value: true }
  if (expr.kind === ts.SyntaxKind.FalseKeyword) return { kind: "bool", value: false }
  if (expr.kind === ts.SyntaxKind.NullKeyword) return { kind: "null", isUndefined: false }
  if (ts.isIdentifier(expr) || ts.isPropertyAccessExpression(expr) || ts.isElementAccessExpression(expr)) {
    const constant = lowerIntrinsicConstant(await ctx.resolveIntrinsic?.(expr)) ?? boundConstant(await ctx.resolveValue?.(expr), ctx, expr.getStart())
    if (constant !== undefined) return constant
  }
  if (ts.isIdentifier(expr)) {
    const name = ctx.localNameMap?.get(expr.text) ?? expr.text
    const binding: IrExpr = { kind: "var", name }
    const value = (await ctx.readLocal?.(expr, binding)) ?? binding
    return ctx.narrowedOptions?.has(name) ? { kind: "field", target: value, field: "value", unwrapOption: true } : value
  }
  if (ts.isPrefixUnaryExpression(expr)) {
    const inner = await lowerTsExpr(expr.operand, ctx)
    if (expr.operator === ts.SyntaxKind.ExclamationToken) return { kind: "unop", op: "!", expr: await lowerJsCondition(inner, ctx) }
    if (expr.operator === ts.SyntaxKind.MinusToken) return { kind: "unop", op: "-", expr: inner }
    ctx.addTrustNote({
      name: expr.getText(),
      reason: `Unsupported prefix unary operator in "${expr.getText()}" (cannot drop operator).`,
      line: ctx.lineOfPos(expr.getStart()),
      filePath: ctx.filePath,
      kind: "unlowerable-expr",
    })
    return { kind: "raw", code: "/* unlowerable-unary */ __Unlowerable__" }
  }
  if (ts.isBinaryExpression(expr)) {
    if (expr.operatorToken.kind === ts.SyntaxKind.QuestionQuestionToken) {
      return await lowerNullishCoalesce(await lowerTsExpr(expr.left, ctx), async () => await lowerTsExpr(expr.right, ctx), ctx)
    }
    if (expr.operatorToken.kind === ts.SyntaxKind.AsteriskAsteriskToken) {
      const left = await lowerTsExpr(expr.left, ctx)
      const right = await lowerTsExpr(expr.right, ctx)
      const lt = inferExprType(left, ctx)
      const rt = inferExprType(right, ctx)
      if ((lt.kind === "prim" && lt.name === "real") || (rt.kind === "prim" && rt.name === "real")) {
        ctx.addTrustNote({
          name: expr.getText(),
          reason: "Floating-point exponentiation cannot be soundly lowered to IntPow.",
          line: ctx.lineOfPos(expr.getStart()),
          filePath: ctx.filePath,
          kind: "float-semantics",
        })
        return { kind: "raw", code: "/* unlowerable-pow */ __Unlowerable__" }
      }
      ctx.usePrelude("IntPow")
      return { kind: "call", name: "IntPow", args: [left, right] }
    }
    const op = mapBinOp(ts, expr.operatorToken.kind)
    if (op !== undefined) {
      const typeofRes = await lowerTypeofCheck(ts, expr.left, expr.right, op, ctx, lowerTsExpr)
      if (typeofRes !== undefined) return typeofRes.expr
      if (op === "%") ctx.usePrelude("JsMod")
      if (op === "&&") {
        const left = await lowerTsExpr(expr.left, ctx)
        const narrowed = extractNotNullGuardPaths(left)
        const typeofL = ts.isBinaryExpression(expr.left)
          ? await lowerTypeofCheck(ts, expr.left.left, expr.left.right, mapBinOp(ts, expr.left.operatorToken.kind) ?? "==", ctx, lowerTsExpr)
          : undefined
        const extraNarrow = typeofL?.narrowPath && !typeofL.narrowInvert ? [typeofL.narrowPath] : []
        if (narrowed.length > 0 || extraNarrow.length > 0) {
          const nextNarrow = new Set([...(ctx.narrowedOptions ?? []), ...narrowed, ...extraNarrow])
          return { kind: "binop", op, left, right: await lowerTsExpr(expr.right, { ...ctx, narrowedOptions: nextNarrow }) }
        }
        return { kind: "binop", op, left, right: await lowerTsExpr(expr.right, ctx) }
      }
      const leftIr = await lowerTsExpr(expr.left, ctx)
      const rightIr = await lowerTsExpr(expr.right, ctx)
      if (op === "in") {
        const rt = resolveTypeAlias(inferExprType(rightIr, ctx), ctx.typeDecls)
        if (rt.kind === "map" ? rt.objectProperties : rt.kind !== "set" && !isMapExpr(rightIr, ctx) && !isSetExpr(rightIr, ctx)) {
          ctx.addTrustNote({
            name: expr.getText().slice(0, 40),
            reason: 'JS "in" operator checks property keys, not array/seq values; only Set/Map membership can be soundly lowered.',
            line: ctx.lineOfPos(expr.getStart()),
            filePath: ctx.filePath,
            kind: "unlowerable-expr",
          })
          return { kind: "raw", code: "/* unlowerable-in */ __Unlowerable__" }
        }
      }
      const strict = expr.operatorToken.kind === ts.SyntaxKind.EqualsEqualsEqualsToken || expr.operatorToken.kind === ts.SyntaxKind.ExclamationEqualsEqualsToken
      const utf16 = lowerUtf16Binary(leftIr, rightIr, op, strict, ctx)
      if (utf16 !== undefined) return utf16
      const nullish = lowerNullishEquality(leftIr, rightIr, op, strict, ctx)
      if (nullish !== undefined) return nullish
      if (!strict && (op === "==" || op === "!=")) {
        checkLooseEquality(leftIr, rightIr, expr.operatorToken.getText(), expr.getStart(), ctx)
      }
      const disc = resolveDiscriminatedCheck(leftIr, rightIr, op, ctx)
      return disc ?? { kind: "binop", op, left: leftIr, right: rightIr, ...(strict ? { strict } : {}) }
    }
    ctx.addTrustNote({
      name: expr.getText(),
      reason: `Unsupported binary operator "${expr.operatorToken.getText()}" in "${expr.getText()}".`,
      line: ctx.lineOfPos(expr.getStart()),
      filePath: ctx.filePath,
      kind: "unlowerable-expr",
    })
    return { kind: "raw", code: "/* unlowerable-binop */ __Unlowerable__" }
  }
  if (ts.isConditionalExpression(expr)) return await lowerConditionalValue(expr, ctx, lowerTsExpr)
  if (ts.isPropertyAccessExpression(expr)) {
    const target = await lowerTsExpr(expr.expression, ctx)
    const field = projectSingleSetSpread(target, expr.name.text, ctx) ?? (await projectAccess(target, expr.name.text, expr.questionDotToken !== undefined, ctx))
    if (target.kind === "var" && ctx.narrowedOptions?.has(target.name + "." + expr.name.text)) return { kind: "field", target: field, field: "value", unwrapOption: true }
    return field
  }
  if (ts.isElementAccessExpression(expr)) {
    return await projectAccess(await lowerTsExpr(expr.expression, ctx), await lowerTsExpr(expr.argumentExpression, ctx), expr.questionDotToken !== undefined, ctx)
  }
  if (ts.isArrayLiteralExpression(expr)) {
    const expected = resolveTypeAlias(ctx.expectedType ?? { kind: "unknown" }, ctx.typeDecls)
    const array = expected.kind === "option" ? resolveTypeAlias(expected.inner, ctx.typeDecls) : expected
    const elementCtx = (index: number): ExprLowerCtx => ({ ...ctx, expectedType: array.kind === "seq" ? array.elem : array.kind === "tuple" ? array.elems[index] : undefined })
    const item = (value: IrExpr) => (array.kind === "seq" ? liftReferenceOption(value, array.elem, ctx) : value)
    if (!expr.elements.some((el) => ts.isSpreadElement(el))) {
      const elems = await mapAsync(expr.elements, async (el, i) => item(await lowerTsExpr(el, elementCtx(i))))
      return { kind: array.kind === "tuple" && array.elems.length === elems.length ? "tuple" : "seq", elems }
    }
    let acc: IrExpr | undefined
    for (const [i, el] of expr.elements.entries()) {
      const value = ts.isSpreadElement(el) ? await lowerTsExpr(el.expression, ctx) : await lowerTsExpr(el, elementCtx(i))
      // Materialize each spread at its position. A later element may call a
      // helper that changes the original array without changing these items.
      const part: IrExpr = ts.isSpreadElement(el) ? lowerSingleSpread(lowerUtf16Iterator(value, ctx) ?? value, ctx) : { kind: "seq", elems: [item(value)] }
      acc = acc === undefined ? part : { kind: "binop", op: "+", left: acc, right: part }
    }
    return acc ?? { kind: "seq", elems: [] }
  }
  if (ts.isObjectLiteralExpression(expr)) return await lowerObjectLiteral(ts, expr, ctx, lowerTsExpr)
  if (ts.isCallExpression(expr)) return await lowerCallExpr(expr, ctx)
  if (ts.isNewExpression(expr) && ts.isIdentifier(expr.expression)) {
    const constructor = await ctx.resolveIntrinsic?.(expr.expression)
    if (constructor?.owner === "Set" && !constructor.member) {
      const arg = expr.arguments?.[0]
      if (arg === undefined) return { kind: "set", elems: [] }
      if (ts.isArrayLiteralExpression(arg)) return { kind: "set", elems: await mapAsync(arg.elements, async (e) => await lowerTsExpr(e, ctx)) }
      const argIr = await lowerTsExpr(arg, ctx)
      const copy = lowerScalarSetCopy(argIr, ctx)
      if (copy) return copy
      if (!isSetExpr(argIr, ctx) && !isMapExpr(argIr, ctx)) return { kind: "call", name: "SeqToSet", args: [argIr] }
      const tmp = ctx.freshTemp ? ctx.freshTemp("spSv") : "spSv"
      return { kind: "raw", code: `(set ${tmp} | ${tmp} in ${emitMiniExpr(argIr)})` }
    }
    if (constructor?.owner === "Map" && !constructor.member) return await lowerMapConstruction(expr, ctx, lowerTsExpr)
  }
  ctx.addTrustNote({
    name: expr.getText().slice(0, 40),
    reason: `Expression "${expr.getText().slice(0, 40)}" cannot be soundly lowered.`,
    line: ctx.lineOfPos(expr.getStart()),
    filePath: ctx.filePath,
    kind: "unlowerable-expr",
  })
  return { kind: "raw", code: "/* unlowerable-expr */ __Unlowerable__" }
}

/** Parse a LemmaScript/Dafny contract expression string into an `IrExpr`. */
export const parseContractExpr = async (src: string, ctx: ExprLowerCtx): Promise<IrExpr> => {
  const parsed = await parseContractExprBase(src, {
    usePrelude: ctx.usePrelude,
    ...(ctx.varTypes !== undefined ? { varTypes: ctx.varTypes } : {}),
    ...(ctx.allowBareResult ? { allowBareResult: true } : {}),
    lowerMethod: async (target, method, args) =>
      isUtf16Method(method) || isUtf16SearchMethod(method) || isUtf16ClampedMethod(method) || ["slice", "join", "split", "trim"].includes(method)
        ? deferUtf16(method, [target, ...args])
        : { kind: "call", name: method, pendingMethod: true, args: [target, ...args] },
    lowerIntrinsic: async (name, member, args) => {
      const ref = await ctx.resolveContractIntrinsic?.(name, member)
      if (ref?.member !== undefined && (ref.owner === "Number" || (ref.owner === "String" && ref.member === "fromCharCode") || (ref.owner === "Object" && ref.member === "is"))) {
        return deferUtf16(`${ref.owner}.${ref.member}`, args)
      }
      if (ref !== undefined) return await lowerIntrinsicCall(ref, args, ctx)
      return boundContractCall(await ctx.resolveContractValue?.(name, member), args)
    },
    lowerConstant: async (name, member) =>
      ctx.localNameMap?.has(name)
        ? undefined
        : (lowerIntrinsicConstant(await ctx.resolveContractIntrinsic?.(name, member)) ?? boundConstant(await ctx.resolveContractValue?.(name, member), ctx, 0)),
  })
  if (!ctx.localNameMap || ctx.localNameMap.size === 0) return parsed
  return substExprDeep(parsed, new Map([...ctx.localNameMap.entries()].map(([k, v]) => [k, { kind: "var", name: v }])))
}
