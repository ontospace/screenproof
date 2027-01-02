import { payloadModel } from "./js-value-model"
// Type inference, narrowing (typeof, Array.isArray, discriminated unions), and object-literal lowering for ts-dafny.
import type { TsExpression, TsModule } from "./../ast-utils"
import { discriminantValue, modelFieldType } from "./lower-discriminant"
import type { ExprLowerCtx } from "./lower-expr"
import { lowerRecordExpression } from "./lower-record-expression"
import { runtimeValueType } from "./lower-record-field"
import { instDecl, typeKey } from "./lower-type-shapes"
import { conditionalType } from "./lower-value-types"
import { evaluateSourceOnce, observeOption } from "./source-evaluation"
import { PRIM_BIGINT, PRIM_BOOL, PRIM_INT, PRIM_REAL, PRIM_STRING, resolveTypeAlias, UNKNOWN_TYPE } from "./lower-types"
import type { IrBinOp, IrExpr, IrType, IrTypeDecl } from "./types"
import { UTF16_RETURN_TYPES } from "./utf16-model"

const PRELUDE_RETURN_TYPES: Readonly<Record<string, IrType>> = {
  ...UTF16_RETURN_TYPES,
  MathMin: PRIM_INT,
  MathMax: PRIM_INT,
  MathAbs: PRIM_INT,
  MathClamp: PRIM_INT,
  MathFloor: PRIM_INT,
  MathCeil: PRIM_INT,
  MathTrunc: PRIM_INT,
  MathRound: PRIM_INT,
  MathSign: PRIM_INT,
  MathSignReal: PRIM_INT,
  IntPow: PRIM_INT,
  JsIntDiv: PRIM_INT,
  JsMod: PRIM_INT,
  IsSafeInt: PRIM_BOOL,
  IsFinite: PRIM_BOOL,
  IsNaN: PRIM_BOOL,
  IsInteger: PRIM_BOOL,
  JsSameValue: PRIM_BOOL,
  IsNat: PRIM_BOOL,
  OptionIsSome: PRIM_BOOL,
  SeqIncludes: PRIM_BOOL,
  SeqIncludesFrom: PRIM_BOOL,
  SeqIndexOf: PRIM_INT,
  SeqIndexOfFrom: PRIM_INT,
  SeqIndexOfClamp: PRIM_INT,
  SeqLastIndexOf: PRIM_INT,
  SeqLastIndexOfClamp: PRIM_INT,
  SeqLastIndexOfAt: PRIM_INT,
  StrStartsWith: PRIM_BOOL,
  StrStartsWithAt: PRIM_BOOL,
  StrEndsWith: PRIM_BOOL,
  StrEndsWithAt: PRIM_BOOL,
  StrIncludes: PRIM_BOOL,
  StrIndexOf: PRIM_INT,
  StrIndexOfFrom: PRIM_INT,
  StrIndexOfClamp: PRIM_INT,
  StrTrim: PRIM_STRING,
  StrTrimLeft: PRIM_STRING,
  StrTrimRight: PRIM_STRING,
  StrSlice: PRIM_STRING,
  StrSubstring: PRIM_STRING,
  StrCharAt: PRIM_STRING,
  StrRepeat: PRIM_STRING,
  StrPadStart: PRIM_STRING,
  StrPadEnd: PRIM_STRING,
  StrJoin: PRIM_STRING,
  StrJoinSlots: PRIM_STRING,
  StrToLower: PRIM_STRING,
  StrToUpper: PRIM_STRING,
  IntToString: PRIM_STRING,
  NatToString: PRIM_STRING,
  DigitToString: PRIM_STRING,
  BoolToString: PRIM_STRING,
  StrSplit: { kind: "seq", elem: PRIM_STRING },
}

const isStringAlias = (t: IrType, ctx: ExprLowerCtx): boolean => {
  if (t.kind === "prim" && t.name === "string") return true
  if (t.kind === "named" && ctx.typeDecls) {
    const d = ctx.typeDecls.get(t.name)
    return d?.kind === "alias" && d.target.kind === "prim" && d.target.name === "string"
  }
  return false
}

/** Infer a best-effort static `IrType` for a lowered `IrExpr`. */
export const inferExprType = (e: IrExpr, ctx: ExprLowerCtx): IrType => {
  switch (e.kind) {
    case "int":
      return e.raw !== undefined ? PRIM_BIGINT : PRIM_INT
    case "real":
      return PRIM_REAL
    case "bool":
      return PRIM_BOOL
    case "string":
      return PRIM_STRING
    case "var":
      return ctx.irVarTypes?.get(e.name) ?? ctx.constTypes?.get(e.name) ?? UNKNOWN_TYPE
    case "result":
      return ctx.resultType ?? ctx.expectedType ?? UNKNOWN_TYPE
    case "null":
      return runtimeValueType(e, UNKNOWN_TYPE)
    case "len":
      return PRIM_INT
    case "old":
      return inferExprType(e.expr, ctx)
    case "field": {
      // Contract expressions are typed before option projection inserts
      // the checked receiver. Resolve member types on the same payload.
      const owner = resolveTypeAlias(inferExprType(e.target, ctx), ctx.typeDecls, true)
      if (owner.kind === "option" && e.field === "value" && e.unwrapOption) return owner.inner
      return modelFieldType(owner.kind === "option" ? owner.inner : owner, e.field, ctx.typeDecls) ?? UNKNOWN_TYPE
    }
    case "index": {
      const targetT = resolveTypeAlias(inferExprType(e.target, ctx), ctx.typeDecls)
      if (targetT.kind === "seq") return targetT.elem
      if (targetT.kind === "map") return targetT.value
      if (targetT.kind === "prim" && targetT.name === "string") return PRIM_STRING
      return UNKNOWN_TYPE
    }
    case "unop":
      return e.op === "!" ? PRIM_BOOL : inferExprType(e.expr, ctx)
    case "binop": {
      if (
        e.op === "==" ||
        e.op === "!=" ||
        e.op === "<" ||
        e.op === "<=" ||
        e.op === ">" ||
        e.op === ">=" ||
        e.op === "&&" ||
        e.op === "||" ||
        e.op === "==>" ||
        e.op === "<==>" ||
        e.op === "in" ||
        e.op === "!in"
      ) {
        return PRIM_BOOL
      }
      const lt = resolveTypeAlias(inferExprType(e.left, ctx), ctx.typeDecls)
      const rt = resolveTypeAlias(inferExprType(e.right, ctx), ctx.typeDecls)
      if (lt.kind === "prim" && lt.runtime === "bigint" && rt.kind === "prim" && rt.runtime === "bigint") return PRIM_BIGINT
      if (e.op === "+") {
        if (isStringAlias(lt, ctx) || isStringAlias(rt, ctx)) return PRIM_STRING
        if (lt.kind === "seq") return lt
        if (rt.kind === "seq") return rt
        if (lt.kind === "set") return lt
        if (lt.kind === "prim" && lt.name === "real") return PRIM_REAL
        if (rt.kind === "prim" && rt.name === "real") return PRIM_REAL
        if (lt.kind === "prim" && (lt.name === "int" || lt.name === "nat")) return PRIM_INT
      }
      if (e.op === "-" || e.op === "*" || e.op === "/" || e.op === "%") {
        if ((lt.kind === "prim" && lt.name === "real") || (rt.kind === "prim" && rt.name === "real")) return PRIM_REAL
        if (lt.kind === "set") return lt
        if (lt.kind === "map") return lt
        return PRIM_INT
      }
      return UNKNOWN_TYPE
    }
    case "ternary":
      return conditionalType(e, inferExprType(e.thenExpr, ctx), inferExprType(e.elseExpr, ctx), ctx.typeDecls)
    case "let": {
      const locals = new Map(ctx.irVarTypes).set(e.name, e.bindingType ?? inferExprType(e.value, ctx))
      return inferExprType(e.body, { ...ctx, irVarTypes: locals })
    }
    case "seq": {
      if (e.elems.length === 0) return UNKNOWN_TYPE
      const t0 = inferExprType(e.elems[0]!, ctx)
      if (t0.kind === "unknown") return UNKNOWN_TYPE
      return e.elems.every((el) => typeKey(inferExprType(el, ctx)) === typeKey(t0)) ? { kind: "seq", elem: t0 } : UNKNOWN_TYPE
    }
    case "tuple":
      return { kind: "tuple", elems: e.elems.map((elem) => inferExprType(elem, ctx)) }
    case "tupleItem":
      return e.type
    case "seqInit":
      return { kind: "seq", elem: e.elemType }
    case "set": {
      if (e.elems.length === 0) return UNKNOWN_TYPE
      const t0 = inferExprType(e.elems[0]!, ctx)
      return t0.kind !== "unknown" ? { kind: "set", elem: t0 } : UNKNOWN_TYPE
    }
    case "record":
      return e.typeName.length > 0 ? { kind: "named", name: e.typeName } : UNKNOWN_TYPE
    case "recordUpdate":
      return inferExprType(e.base, ctx)
    case "call": {
      if (e.returnType !== undefined) return e.returnType
      if (e.name === "Some" && e.args[0] !== undefined) return { kind: "option", inner: inferExprType(e.args[0], ctx) }
      if (e.name === "SeqToSet" && e.args[0] !== undefined) {
        const source = inferExprType(e.args[0], ctx)
        return source.kind === "seq" ? { kind: "set", elem: source.elem } : UNKNOWN_TYPE
      }
      const known = PRELUDE_RETURN_TYPES[e.name]
      if (known !== undefined) return known
      if (e.name === "OptionGetOr" && e.args[1] !== undefined) return inferExprType(e.args[1], ctx)
      if (e.name === "SeqCopy" || e.name === "SeqSlice" || e.name === "SeqTake" || e.name === "SeqDrop" || e.name === "SeqReverse" || e.name === "SeqConcat") {
        return e.args[0] !== undefined ? inferExprType(e.args[0], ctx) : UNKNOWN_TYPE
      }
      if (e.name === "SeqAt" && e.args[0] !== undefined) {
        const st = inferExprType(e.args[0], ctx)
        return st.kind === "seq" ? { kind: "option", inner: st.elem } : UNKNOWN_TYPE
      }
      if (e.name === "MapGet" && e.args[0] !== undefined) {
        const mt = inferExprType(e.args[0], ctx)
        return mt.kind === "map" ? { kind: "option", inner: mt.value } : UNKNOWN_TYPE
      }
      if (e.name.startsWith("spFilter_") && e.args[0] !== undefined) return inferExprType(e.args[0], ctx)
      if (e.name.startsWith("spReduce_") && e.args[1] !== undefined) return inferExprType(e.args[1], ctx)
      if (e.name.startsWith("spFindIndexFrom_")) return PRIM_INT
      if (e.name.startsWith("spFind_") && e.args[0] !== undefined) {
        const st = inferExprType(e.args[0], ctx)
        return st.kind === "seq" ? { kind: "option", inner: st.elem } : UNKNOWN_TYPE
      }
      if (e.name.startsWith("spFlatMap_")) return ctx.helperReturnTypes?.get(e.name) ?? UNKNOWN_TYPE
      const fnRet = ctx.fnReturnTypes?.get(e.name)
      if (fnRet !== undefined) return fnRet
      return UNKNOWN_TYPE
    }
    case "isVariant":
      return PRIM_BOOL
    case "datatypeCtor": {
      if (ctx.typeDecls) {
        for (const decl of ctx.typeDecls.values()) {
          if (decl.kind === "datatype" && decl.variants.some((v) => v.name === e.ctorName)) return { kind: "named", name: decl.name }
        }
      }
      return UNKNOWN_TYPE
    }
    default:
      return UNKNOWN_TYPE
  }
}

export const isStringExpr = (target: IrExpr, ctx: ExprLowerCtx): boolean => {
  if (target.kind === "string") return true
  if (target.kind === "var" && ctx.varTypes?.get(target.name) === "string") return true
  const t = inferExprType(target, ctx)
  return isStringAlias(t, ctx)
}

export const isOptionExpr = (target: IrExpr, ctx: ExprLowerCtx): boolean => resolveTypeAlias(inferExprType(target, ctx), ctx.typeDecls, true).kind === "option"

export const isMapExpr = (target: IrExpr, ctx: ExprLowerCtx): boolean => {
  if (target.kind === "map") return true
  if (target.kind === "var" && ctx.varTypes?.get(target.name) === "map") return true
  return inferExprType(target, ctx).kind === "map"
}

export const isSetExpr = (target: IrExpr, ctx: ExprLowerCtx): boolean => {
  if (target.kind === "set") return true
  if (target.kind === "var" && ctx.varTypes?.get(target.name) === "set") return true
  return inferExprType(target, ctx).kind === "set"
}

const matchesJsTypeof = (t: IrType, typeName: string, ctx: ExprLowerCtx): boolean | undefined => {
  if (t.kind === "unknown") return undefined
  if (t.kind === "prim") {
    if (t.runtime === "bigint") return typeName === "bigint"
    if (typeName === "string") return t.name === "string"
    if (typeName === "number") return t.name === "int" || t.name === "nat" || t.name === "real"
    if (typeName === "boolean") return t.name === "bool"
    if (typeName === "undefined") return t.name === "unit"
    if (typeName === "object" || typeName === "function" || typeName === "symbol" || typeName === "bigint") return false
    return false
  }
  if (t.kind === "named") {
    if (payloadModel(t, ctx.typeDecls)) return undefined
    if (isStringAlias(t, ctx)) return typeName === "string"
    const decl = ctx.typeDecls?.get(t.name)
    if (decl?.kind === "alias") return matchesJsTypeof(decl.target, typeName, ctx)
    if (decl?.kind === "record" || decl?.kind === "datatype") return typeName === "object"
    return undefined
  }
  if (t.kind === "seq" || t.kind === "set" || t.kind === "map" || t.kind === "tuple") return typeName === "object"
  return undefined
}

/** Lower `typeof x === "string" | "number" | "boolean" | "undefined" | "object"` using known static types. */
export const lowerTypeofCheck = async (
  ts: TsModule,
  left: TsExpression,
  right: TsExpression,
  op: IrBinOp,
  ctx: ExprLowerCtx,
  lowerExpr: (e: TsExpression, c: ExprLowerCtx) => IrExpr | Promise<IrExpr>
): Promise<{ readonly expr: IrExpr; readonly narrowPath?: string; readonly narrowInvert?: boolean } | undefined> => {
  if (op !== "==" && op !== "!=") return undefined
  const typeofNode = ts.isTypeOfExpression(left) && ts.isStringLiteral(right) ? left : ts.isTypeOfExpression(right) && ts.isStringLiteral(left) ? right : undefined
  const tagNode = ts.isTypeOfExpression(left) && ts.isStringLiteral(right) ? right : ts.isTypeOfExpression(right) && ts.isStringLiteral(left) ? left : undefined
  if (typeofNode === undefined || tagNode === undefined) return undefined

  const target = await lowerExpr(typeofNode.expression, { ...ctx, narrowedOptions: undefined })
  const t = resolveTypeAlias(inferExprType(target, ctx), ctx.typeDecls, true)
  const tag = tagNode.text
  const negate = op === "!="
  const constant = async (value: boolean): Promise<IrExpr> => await evaluateSourceOnce(target, ctx, "spTypeof", async () => ({ kind: "bool", value }), t)

  if (t.kind === "option") {
    const innerMatch = matchesJsTypeof(t.inner, tag, ctx)
    const targetKey = target.kind === "var" ? target.name : target.kind === "field" && target.target.kind === "var" ? `${target.target.name}.${target.field}` : undefined
    if (tag === "undefined" || tag === "object") {
      const absent: IrExpr = { kind: "isVariant", target, ctorName: tag === "undefined" ? "None" : "Null" }
      if (tag === "object" && innerMatch === undefined) return undefined
      const positive: IrExpr =
        tag === "object" && innerMatch
          ? await evaluateSourceOnce(
              target,
              ctx,
              "spTypeof",
              async (observed) => ({
                kind: "binop",
                op: "||",
                left: { ...absent, target: observed },
                right: { kind: "isVariant", target: observed, ctorName: "Some" },
              }),
              t
            )
          : absent
      const canNarrow = tag === "undefined" && (t.absence ?? "undefined") === "undefined" && targetKey !== undefined
      if (canNarrow) ctx.usePrelude("OptionIsSome")
      const expr =
        canNarrow && negate ? ({ kind: "call", name: "OptionIsSome", args: [target] } as const) : negate ? ({ kind: "unop", op: "!", expr: positive } as const) : positive
      return { expr, ...(canNarrow ? { narrowPath: targetKey, narrowInvert: !negate } : {}) }
    }
    if (innerMatch === true) {
      ctx.usePrelude("OptionIsSome")
      const isSome: IrExpr = { kind: "call", name: "OptionIsSome", args: [target] }
      return {
        expr: negate ? { kind: "unop", op: "!", expr: isSome } : isSome,
        ...(targetKey !== undefined ? { narrowPath: targetKey, narrowInvert: negate } : {}),
      }
    }
    if (innerMatch === false) return { expr: await constant(negate) }
    return undefined
  }

  const m = matchesJsTypeof(t, tag, ctx)
  if (m === undefined) return undefined
  if (t.kind === "prim" && t.name === "unit") return { expr: await constant(negate ? !m : m) }
  if (!m && tag !== "undefined") return { expr: await constant(negate) }
  const present: IrExpr = { kind: "isVariant", target: observeOption(target, t, ctx), ctorName: "Some" }
  return { expr: (tag === "undefined") === negate ? present : { kind: "unop", op: "!", expr: present } }
}

/** Lower `Array.isArray(x)` using known static types. */
export const lowerArrayIsArray = async (arg: IrExpr, ctx: ExprLowerCtx): Promise<IrExpr | undefined> => {
  const t = inferExprType(arg, ctx)
  if (t.kind === "unknown" || payloadModel(t, ctx.typeDecls)) return undefined
  if (t.kind === "seq") return { kind: "isVariant", target: observeOption(arg, t, ctx), ctorName: "Some" }
  if (t.kind === "option" && t.inner.kind === "seq") {
    ctx.usePrelude("OptionIsSome")
    return { kind: "call", name: "OptionIsSome", args: [arg] }
  }
  return await evaluateSourceOnce(arg, ctx, "spIsArray", async () => ({ kind: "bool", value: false }), t)
}

/** Resolve a discriminated union check like `msg.kind === "inc"` into `msg.Msg_Inc?`. */
export const resolveDiscriminatedCheck = (left: IrExpr, right: IrExpr, op: IrBinOp, ctx: ExprLowerCtx): IrExpr | undefined => {
  if ((op !== "==" && op !== "!=") || !ctx.typeDecls) return undefined
  const propExpr = left.kind === "field" ? left : right.kind === "field" ? right : undefined
  const tag = propExpr === undefined ? undefined : discriminantValue(propExpr === left ? right : left)
  if (propExpr === undefined || tag === undefined) return undefined

  const decl = instDecl(inferExprType(propExpr.target, ctx), ctx.typeDecls)
  if (decl?.kind !== "datatype" || decl.tagField !== propExpr.field) return undefined
  const variant = decl.variants.find((v) => v.tag === tag)
  if (variant === undefined) {
    const unknownTag = decl.variants.map((v): IrExpr => ({ kind: "isVariant", target: propExpr.target, ctorName: v.name }))
    const known = unknownTag.reduce((a, b): IrExpr => ({ kind: "binop", op: "||", left: a, right: b }))
    return op === "!=" ? known : { kind: "unop", op: "!", expr: known }
  }
  const isVar: IrExpr = { kind: "isVariant", target: propExpr.target, ctorName: variant.name }
  return op === "!=" ? { kind: "unop", op: "!", expr: isVar } : isVar
}

/** Resolve a discriminated union switch case (`case "inc":` on `switch (msg.kind)`). */
export const resolveSwitchDiscriminatedVariant = (
  disc: IrExpr,
  ctx: ExprLowerCtx
): { readonly target: IrExpr; readonly decl: IrTypeDecl & { readonly kind: "datatype" } } | undefined => {
  if (disc.kind !== "field" || !ctx.typeDecls) return undefined
  const decl = instDecl(inferExprType(disc.target, ctx), ctx.typeDecls)
  if (decl?.kind !== "datatype" || decl.tagField !== disc.field) return undefined
  return { target: disc.target, decl }
}

/** Lower a JavaScript object literal with its contextual type, if any. */
export const lowerObjectLiteral = async (
  _ts: TsModule,
  expr: import("../../lang/ts").ObjectLiteralExpression,
  ctx: ExprLowerCtx,
  lowerExpr: (e: TsExpression, c: ExprLowerCtx) => IrExpr | Promise<IrExpr>
): Promise<IrExpr> => await lowerRecordExpression(expr, ctx, lowerExpr, inferExprType)
