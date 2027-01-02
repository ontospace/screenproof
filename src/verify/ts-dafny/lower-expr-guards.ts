import { mapAsync } from "../../lang/ts/async"
import { payloadEquality } from "./lower-js-value"
// Expression-level soundness guards for loose equality and cross-family `as` casts, and contract rewriting.
import { observeOption } from "./source-evaluation"
import { projectAccess } from "./projection"
import type { TsExpression, TsModule } from "./../ast-utils"
import type { ExprLowerCtx } from "./lower-expr"
import { lowerJsCondition } from "./lower-js-condition"
import { extractNotNullGuardPaths } from "./lower-soundness-helpers"
import { inferExprType, resolveDiscriminatedCheck } from "./lower-expr-types"
import { lowerMethodCall, lowerNumberStaticCall } from "./lower-methods"
import { lowerTypeNode, resolveTypeAlias, type TypeEnv } from "./lower-types"
import { lowerDeferredUtf16, lowerUtf16Binary, lowerUtf16Condition } from "./lower-utf16"
import { lowerBoundCall } from "./module-call"
import type { IrBinOp, IrExpr, IrType } from "./types"

const irTypeFamily = (t: IrType): string | undefined => {
  switch (t.kind) {
    case "prim":
      if (t.name === "int" || t.name === "nat" || t.name === "real") return "number"
      if (t.name === "unit") return "null"
      return t.name
    case "seq":
    case "tuple":
      return "seq"
    case "set":
      return "set"
    case "map":
      return t.objectProperties ? "record" : "map"
    case "option":
      return "option"
    case "literal":
      return typeof t.value === "number" ? "number" : typeof t.value
    case "named":
      return `named:${t.name}`
    default:
      return undefined
  }
}

const castFamily = (type: IrType, ctx: ExprLowerCtx): string | undefined => {
  const carrier = resolveTypeAlias(type, ctx.typeDecls)
  if (carrier.kind !== "prim") return irTypeFamily(type)
  return carrier.runtime === "bigint" ? "bigint" : irTypeFamily(carrier)
}

/** Check whether an `as` cast crosses incompatible type families (e.g. `string as number`, `x as unknown as number`). */
export const checkCrossFamilyAsCast = async (
  ts: TsModule,
  expr: import("../../lang/ts").AsExpression,
  loweredInner: IrExpr,
  ctx: ExprLowerCtx,
  env: TypeEnv | undefined
): Promise<void> => {
  const dstNode = expr.type
  if (ts.isTypeReferenceNode(dstNode) && ts.isIdentifier(dstNode.typeName) && dstNode.typeName.text === "const") return
  if (dstNode.kind === ts.SyntaxKind.UnknownKeyword || dstNode.kind === ts.SyntaxKind.AnyKeyword) return
  const dstIr = await lowerTypeNode(
    ts,
    dstNode,
    env ?? { decls: new Map(), opaqueTypes: new Set(), typeHints: new Map(), realVars: new Set(), stringLiteralUnions: new Set(), enums: new Map() },
    ctx.realMode
  )
  const dstFam = castFamily(dstIr, ctx)
  if (dstFam === undefined) return

  let inner: TsExpression = expr.expression
  let throughTop = false
  while (ts.isParenthesizedExpression(inner) || ts.isAsExpression(inner)) {
    if (ts.isAsExpression(inner) && (inner.type.kind === ts.SyntaxKind.UnknownKeyword || inner.type.kind === ts.SyntaxKind.AnyKeyword)) {
      throughTop = true
    }
    inner = inner.expression
  }
  const srcIr = inferExprType(loweredInner, ctx)
  const srcFam = castFamily(srcIr, ctx)
  if (throughTop && (srcFam === undefined || srcFam !== dstFam)) {
    ctx.addTrustNote({
      name: expr.getText().slice(0, 40),
      reason: `Unsafe cast through any/unknown ("${expr.getText().slice(0, 40)}") crosses type boundaries without runtime proof.`,
      line: ctx.lineOfPos(expr.getStart()),
      filePath: ctx.filePath,
      kind: "loose-equality",
    })
    return
  }
  if (srcFam !== undefined && srcFam !== dstFam) {
    if (srcFam === "option" && castFamily((srcIr as Extract<IrType, { kind: "option" }>).inner, ctx) === dstFam) return
    ctx.addTrustNote({
      name: expr.getText().slice(0, 40),
      reason: `Cross-family type assertion ("${expr.getText().slice(0, 40)}") changes "${srcFam}" to "${dstFam}" without runtime proof.`,
      line: ctx.lineOfPos(expr.getStart()),
      filePath: ctx.filePath,
      kind: "loose-equality",
    })
  }
}

/** Check whether JS loose `==` / `!=` compares operands whose types are not provably identical non-option primitives. */
export const checkLooseEquality = (left: IrExpr, right: IrExpr, rawOp: string, pos: number, ctx: ExprLowerCtx): void => {
  const lt = inferExprType(left, ctx)
  const rt = inferExprType(right, ctx)
  const lf = irTypeFamily(lt)
  const rf = irTypeFamily(rt)
  const safeSamePrim = lf !== undefined && lf === rf && (lf === "number" || lf === "string" || lf === "bool") && lt.kind !== "option" && rt.kind !== "option"
  if (safeSamePrim) return
  ctx.addTrustNote({
    name: `${rawOp}`,
    reason: `Loose equality "${rawOp}" may perform JS type coercion (use strict === / !==).`,
    line: ctx.lineOfPos(pos),
    filePath: ctx.filePath,
    kind: "loose-equality",
  })
}

const negate = (expr: IrExpr): IrExpr => ({ kind: "unop", op: "!", expr })

/** Lower strict nullish identity or JavaScript's loose nullish presence check. */
export const lowerNullishEquality = (left: IrExpr, right: IrExpr, op: IrBinOp, strict: boolean, ctx: ExprLowerCtx): IrExpr | undefined => {
  if (op !== "==" && op !== "!=") return undefined
  const absent = left.kind === "null" ? left : right.kind === "null" ? right : undefined
  if (absent === undefined) {
    const equality = payloadEquality(left, right, false, ctx)
    if (!equality) return undefined
    if (!strict) return { kind: "raw", code: "/* loose dynamic equality */ __Unlowerable__" }
    return op === "==" ? equality : negate(equality)
  }
  const value = left.kind === "null" ? right : left
  const absentIsUndefined = absent.isUndefined !== false
  if (value.kind === "null") return { kind: "bool", value: (op === "==") === (!strict || (value.isUndefined !== false) === absentIsUndefined) }
  const type = resolveTypeAlias(inferExprType(value, ctx), ctx.typeDecls)
  if (type.kind === "unknown") return undefined
  const target = observeOption(value, type, ctx)
  if (!strict || (absentIsUndefined && type.kind === "option" && (type.absence ?? "undefined") === "undefined")) {
    ctx.usePrelude("OptionIsSome")
    const present: IrExpr = { kind: "call", name: "OptionIsSome", args: [target] }
    return op === "!=" ? present : negate(present)
  }
  // Array absence is undefined even for an array of nullable elements.
  const isAbsent: IrExpr = { kind: "isVariant", target, ctorName: absentIsUndefined ? "None" : "Null" }
  return op === "==" ? isAbsent : negate(isAbsent)
}

export const lowerNullishCoalesce = async (left: IrExpr, fallback: () => IrExpr | Promise<IrExpr>, ctx: ExprLowerCtx): Promise<IrExpr> => {
  if (left.kind === "null") return await fallback()
  const type = resolveTypeAlias(inferExprType(left, ctx), ctx.typeDecls)
  const operand = observeOption(left, type, ctx)
  const merge = async (value: IrExpr): Promise<IrExpr> => ({
    kind: "ternary",
    cond: { kind: "isVariant", target: value, ctorName: "Some" },
    thenExpr: { kind: "field", target: value, field: "value", unwrapOption: true },
    elseExpr: await fallback(),
  })
  if (operand.kind === "var") return await merge(operand)
  const name = ctx.freshTemp?.("spNc") ?? "spNc_1"
  return { kind: "let", name, value: operand, body: await merge({ kind: "var", name }) }
}

export const lowerConditionalValue = async (
  node: import("../../lang/ts").ConditionalExpression,
  ctx: ExprLowerCtx,
  lower: (e: import("../../lang/ts").Expression, ctx: ExprLowerCtx) => IrExpr | Promise<IrExpr>
): Promise<IrExpr> => {
  const cond = await lowerJsCondition(await lower(node.condition, ctx), ctx)
  // A false disjunction evaluates both sides to false. Carry only facts
  // entailed by the chosen branch. The selector remains a checked access.
  const presentPaths = (guard: IrExpr, holds: boolean): readonly string[] => {
    if (guard.kind === "unop" && guard.op === "!") return presentPaths(guard.expr, !holds)
    if (guard.kind === "binop" && guard.op === (holds ? "&&" : "||")) return [...presentPaths(guard.left, holds), ...presentPaths(guard.right, holds)]
    return holds ? extractNotNullGuardPaths(guard) : []
  }
  const withGuard = (holds: boolean): ExprLowerCtx => {
    const paths = presentPaths(cond, holds)
    return paths.length ? { ...ctx, narrowedOptions: new Set([...(ctx.narrowedOptions ?? []), ...paths]) } : ctx
  }
  return { kind: "ternary", cond, thenExpr: await lower(node.whenTrue, withGuard(true)), elseExpr: await lower(node.whenFalse, withGuard(false)) }
}

/** Rewrite operators and field/discriminant checks inside a contract expression. */
export const rewriteContractExpr = async (e: IrExpr, ctx: ExprLowerCtx): Promise<IrExpr> => {
  switch (e.kind) {
    case "field": {
      const target = await rewriteContractExpr(e.target, ctx)
      return e.access ? await projectAccess(target, e.field, e.access === "optional", ctx) : { ...e, target }
    }
    case "binop": {
      const left = await rewriteContractExpr(e.left, ctx)
      const right = await rewriteContractExpr(e.right, ctx)
      const disc = resolveDiscriminatedCheck(left, right, e.op, ctx)
      return lowerUtf16Binary(left, right, e.op, e.strict === true, ctx) ?? lowerNullishEquality(left, right, e.op, e.strict === true, ctx) ?? disc ?? { ...e, left, right }
    }
    case "unop": {
      const expr = await rewriteContractExpr(e.expr, ctx)
      return { ...e, expr: e.op === "!" ? lowerUtf16Condition(expr, ctx) : expr }
    }
    case "ternary":
      return {
        ...e,
        cond: lowerUtf16Condition(await rewriteContractExpr(e.cond, ctx), ctx),
        thenExpr: await rewriteContractExpr(e.thenExpr, ctx),
        elseExpr: await rewriteContractExpr(e.elseExpr, ctx),
      }
    case "call": {
      // Resolve the method after lexical renaming and binding quantified and
      // destructured variables. A missing receiver type cannot be replaced
      // with an unrelated free function that has the same name.
      if (e.pendingMethod) {
        const [receiver, ...args] = await mapAsync(e.args, async (a) => await rewriteContractExpr(a, ctx))
        const resolved = receiver && (await lowerMethodCall(receiver, e.name, args, ctx.usePrelude, ctx.varTypes, ctx))
        if (resolved) return resolved
        if (ctx.contractOwner)
          ctx.addTrustNote({
            ...ctx.contractOwner,
            filePath: ctx.filePath,
            kind: "unlowerable-call",
            reason: `Cannot resolve contract method ".${e.name}(...)" for this receiver and its arguments.`,
          })
        return { kind: "raw", code: "/* unlowerable contract receiver */ __Unlowerable__" }
      }
      if (e.name === "JsNullishCoalesce" && e.args.length === 2)
        return await lowerNullishCoalesce(await rewriteContractExpr(e.args[0]!, ctx), async () => await rewriteContractExpr(e.args[1]!, ctx), ctx)
      const args = await mapAsync(e.args, async (a) => await rewriteContractExpr(a, ctx))
      if (e.parameterTypes !== undefined)
        return (await lowerBoundCall(
          {
            kind: "function",
            name: e.name,
            parameters: e.parameterTypes,
            ...(e.typeParameters ? { typeParameters: e.typeParameters } : {}),
            ...(e.returnType ? { returnType: e.returnType } : {}),
          },
          args,
          ctx,
          e.typeArguments
        ))!
      return (
        (await lowerDeferredUtf16(
          e.name,
          args,
          ctx,
          async (target, method, parameters) => await lowerMethodCall(target, method, parameters, ctx.usePrelude, ctx.varTypes, ctx),
          async (method, parameters) => await lowerNumberStaticCall(method, parameters, ctx)
        )) ?? { ...e, args }
      )
    }
    case "index": {
      const target = await rewriteContractExpr(e.target, ctx)
      const index = await rewriteContractExpr(e.index, ctx)
      return e.access ? await projectAccess(target, index, e.access === "optional", ctx) : { ...e, target, index }
    }
    case "len":
      return { ...e, target: await rewriteContractExpr(e.target, ctx) }
    case "old":
      return { ...e, expr: await rewriteContractExpr(e.expr, ctx) }
    case "set":
    case "seq":
      return { ...e, elems: await mapAsync(e.elems, async (item) => await rewriteContractExpr(item, ctx)) }
    case "quant": {
      const irVarTypes = new Map(ctx.irVarTypes)
      for (const v of e.vars) irVarTypes.set(v.name, v.type ?? { kind: "unknown" })
      return { ...e, body: await rewriteContractExpr(e.body, { ...ctx, irVarTypes }) }
    }
    default:
      return e
  }
}
