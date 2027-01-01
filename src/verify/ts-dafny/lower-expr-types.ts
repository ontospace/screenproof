// Type inference, narrowing (typeof, Array.isArray, discriminated unions), and object-literal lowering for ts-dafny.
import type { TsExpression, TsModule } from "./../ast-utils"
import type { ExprLowerCtx } from "./lower-expr"
import { PRIM_BOOL, PRIM_INT, PRIM_REAL, PRIM_STRING, UNKNOWN_TYPE } from "./lower-types"
import type { IrBinOp, IrExpr, IrType, IrTypeDecl } from "./types"

const PRELUDE_RETURN_TYPES: Readonly<Record<string, IrType>> = {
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
  IsNat: PRIM_BOOL,
  OptionIsSome: PRIM_BOOL,
  SeqIncludes: PRIM_BOOL,
  SeqIndexOf: PRIM_INT,
  SeqIndexOfFrom: PRIM_INT,
  SeqIndexOfClamp: PRIM_INT,
  SeqLastIndexOf: PRIM_INT,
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
      return PRIM_INT
    case "real":
      return PRIM_REAL
    case "bool":
      return PRIM_BOOL
    case "string":
      return PRIM_STRING
    case "var":
      return ctx.irVarTypes?.get(e.name) ?? UNKNOWN_TYPE
    case "result":
      return ctx.expectedType ?? UNKNOWN_TYPE
    case "len":
      return PRIM_INT
    case "field": {
      if (e.field === "value") {
        const owner = inferExprType(e.target, ctx)
        if (owner.kind === "option") return owner.inner
      }
      const owner = inferExprType(e.target, ctx)
      if (owner.kind === "named" && ctx.typeDecls) {
        const decl = ctx.typeDecls.get(owner.name)
        if (decl?.kind === "record") {
          const f = decl.fields.find((fl) => fl.name === e.field)
          if (f !== undefined) return f.type
        }
        if (decl?.kind === "datatype") {
          for (const v of decl.variants) {
            const f = v.fields.find((fl) => fl.name === e.field)
            if (f !== undefined) return f.type
          }
        }
      }
      return UNKNOWN_TYPE
    }
    case "index": {
      const targetT = inferExprType(e.target, ctx)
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
      const lt = inferExprType(e.left, ctx)
      const rt = inferExprType(e.right, ctx)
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
    case "ternary": {
      const tt = inferExprType(e.thenExpr, ctx)
      return tt.kind !== "unknown" ? tt : inferExprType(e.elseExpr, ctx)
    }
    case "let":
      return inferExprType(e.body, ctx)
    case "seq": {
      if (e.elems.length === 0) return UNKNOWN_TYPE
      const t0 = inferExprType(e.elems[0]!, ctx)
      if (t0.kind === "unknown") return UNKNOWN_TYPE
      return e.elems.every((el) => inferExprType(el, ctx).kind === t0.kind) ? { kind: "seq", elem: t0 } : UNKNOWN_TYPE
    }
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
      const known = PRELUDE_RETURN_TYPES[e.name]
      if (known !== undefined) return known
      if (e.name === "OptionGetOr" && e.args[1] !== undefined) return inferExprType(e.args[1], ctx)
      if (e.name === "SeqSlice" || e.name === "SeqTake" || e.name === "SeqDrop" || e.name === "SeqReverse" || e.name === "SeqConcat") {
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

export const isOptionExpr = (target: IrExpr, ctx: ExprLowerCtx): boolean => inferExprType(target, ctx).kind === "option"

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
    if (typeName === "string") return t.name === "string"
    if (typeName === "number") return t.name === "int" || t.name === "nat" || t.name === "real"
    if (typeName === "boolean") return t.name === "bool"
    if (typeName === "undefined") return t.name === "unit"
    if (typeName === "object" || typeName === "function" || typeName === "symbol" || typeName === "bigint") return false
    return false
  }
  if (t.kind === "named") {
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
export const lowerTypeofCheck = (
  ts: TsModule,
  left: TsExpression,
  right: TsExpression,
  op: IrBinOp,
  ctx: ExprLowerCtx,
  lowerExpr: (e: TsExpression, c: ExprLowerCtx) => IrExpr
): { readonly expr: IrExpr; readonly narrowPath?: string; readonly narrowInvert?: boolean } | undefined => {
  if (op !== "==" && op !== "!=") return undefined
  const typeofNode = ts.isTypeOfExpression(left) && ts.isStringLiteral(right) ? left : ts.isTypeOfExpression(right) && ts.isStringLiteral(left) ? right : undefined
  const tagNode = ts.isTypeOfExpression(left) && ts.isStringLiteral(right) ? right : ts.isTypeOfExpression(right) && ts.isStringLiteral(left) ? left : undefined
  if (typeofNode === undefined || tagNode === undefined) return undefined

  const target = lowerExpr(typeofNode.expression, { ...ctx, narrowedOptions: undefined })
  const t = inferExprType(target, ctx)
  const tag = tagNode.text
  const negate = op === "!="

  if (t.kind === "option") {
    const innerMatch = matchesJsTypeof(t.inner, tag, ctx)
    const targetKey = target.kind === "var" ? target.name : target.kind === "field" && target.target.kind === "var" ? `${target.target.name}.${target.field}` : undefined
    if (tag === "undefined") {
      ctx.usePrelude("OptionIsSome")
      const isNone: IrExpr = { kind: "unop", op: "!", expr: { kind: "call", name: "OptionIsSome", args: [target] } }
      return {
        expr: negate ? { kind: "call", name: "OptionIsSome", args: [target] } : isNone,
        ...(targetKey !== undefined ? { narrowPath: targetKey, narrowInvert: !negate } : {}),
      }
    }
    if (innerMatch === true) {
      ctx.usePrelude("OptionIsSome")
      const isSome: IrExpr = { kind: "call", name: "OptionIsSome", args: [target] }
      return {
        expr: negate ? { kind: "unop", op: "!", expr: isSome } : isSome,
        ...(targetKey !== undefined ? { narrowPath: targetKey, narrowInvert: negate } : {}),
      }
    }
    if (innerMatch === false) return { expr: { kind: "bool", value: negate } }
    return undefined
  }

  const m = matchesJsTypeof(t, tag, ctx)
  if (m === undefined) return undefined
  return { expr: { kind: "bool", value: negate ? !m : m } }
}

/** Lower `Array.isArray(x)` using known static types. */
export const lowerArrayIsArray = (arg: IrExpr, ctx: ExprLowerCtx): IrExpr | undefined => {
  const t = inferExprType(arg, ctx)
  if (t.kind === "unknown") return undefined
  if (t.kind === "seq") return { kind: "bool", value: true }
  if (t.kind === "option" && t.inner.kind === "seq") {
    ctx.usePrelude("OptionIsSome")
    return { kind: "call", name: "OptionIsSome", args: [arg] }
  }
  return { kind: "bool", value: false }
}

/** Resolve a discriminated union check like `msg.kind === "inc"` into `msg.Msg_Inc?`. */
export const resolveDiscriminatedCheck = (left: IrExpr, right: IrExpr, op: IrBinOp, ctx: ExprLowerCtx): IrExpr | undefined => {
  if ((op !== "==" && op !== "!=") || !ctx.typeDecls) return undefined
  const propExpr = left.kind === "field" && right.kind === "string" ? left : right.kind === "field" && left.kind === "string" ? right : undefined
  const strExpr = left.kind === "field" && right.kind === "string" ? right : right.kind === "field" && left.kind === "string" ? left : undefined
  if (propExpr === undefined || strExpr === undefined) return undefined

  const ownerType = inferExprType(propExpr.target, ctx)
  if (ownerType.kind !== "named") return undefined
  const decl = ctx.typeDecls.get(ownerType.name)
  if (decl?.kind !== "datatype" || decl.tagField !== propExpr.field) return undefined
  const variant = decl.variants.find((v) => v.tag === strExpr.value)
  if (variant === undefined) return undefined
  const isVar: IrExpr = { kind: "isVariant", target: propExpr.target, ctorName: variant.name }
  return op === "!=" ? { kind: "unop", op: "!", expr: isVar } : isVar
}

/** Resolve a discriminated union switch case (`case "inc":` on `switch (msg.kind)`). */
export const resolveSwitchDiscriminatedVariant = (
  disc: IrExpr,
  ctx: ExprLowerCtx
): { readonly target: IrExpr; readonly decl: IrTypeDecl & { readonly kind: "datatype" } } | undefined => {
  if (disc.kind !== "field" || !ctx.typeDecls) return undefined
  const ownerType = inferExprType(disc.target, ctx)
  if (ownerType.kind !== "named") return undefined
  const decl = ctx.typeDecls.get(ownerType.name)
  if (decl?.kind !== "datatype" || decl.tagField !== disc.field) return undefined
  return { target: disc.target, decl }
}

/** Lower object literals: `{ ...rec, k: v }` record updates, discriminated unions, and typed records. */
export const lowerObjectLiteral = (
  ts: TsModule,
  expr: import("typescript").ObjectLiteralExpression,
  ctx: ExprLowerCtx,
  lowerExpr: (e: TsExpression, c: ExprLowerCtx) => IrExpr
): IrExpr => {
  const spreads: IrExpr[] = []
  const fields: { name: string; value: IrExpr }[] = []
  let unsupportedProp = false
  for (const prop of expr.properties) {
    if (ts.isSpreadAssignment(prop)) {
      spreads.push(lowerExpr(prop.expression, ctx))
    } else if (ts.isPropertyAssignment(prop)) {
      const name = ts.isIdentifier(prop.name) || ts.isStringLiteral(prop.name) ? prop.name.text : undefined
      if (name === undefined) unsupportedProp = true
      else fields.push({ name, value: lowerExpr(prop.initializer, ctx) })
    } else if (ts.isShorthandPropertyAssignment(prop)) {
      const mapped = ctx.localNameMap?.get(prop.name.text) ?? prop.name.text
      fields.push({ name: prop.name.text, value: { kind: "var", name: mapped } })
    } else {
      unsupportedProp = true
    }
  }

  // Case 1: Object spread `{ ...rec, field: val }` on a known nominal record type.
  if (!unsupportedProp && spreads.length === 1 && ctx.typeDecls) {
    const base = spreads[0]!
    const baseType = inferExprType(base, ctx)
    if (baseType.kind === "named") {
      const decl = ctx.typeDecls.get(baseType.name)
      if (decl?.kind === "record" && fields.every((f) => decl.fields.some((df) => df.name === f.name))) {
        if (fields.length === 0) return base
        return { kind: "recordUpdate", base, updates: fields }
      }
    }
  }

  // Case 2: Discriminated union constructor `{ kind: "inc", n: 5 }`.
  if (!unsupportedProp && spreads.length === 0 && ctx.typeDecls) {
    for (const decl of ctx.typeDecls.values()) {
      if (decl.kind !== "datatype" || decl.tagField === undefined) continue
      const tagProp = fields.find((f) => f.name === decl.tagField && f.value.kind === "string")
      if (tagProp === undefined || tagProp.value.kind !== "string") continue
      const tagVal = tagProp.value.value
      const variant = decl.variants.find((v) => v.tag === tagVal)
      if (variant === undefined) continue
      const nonTag = new Map(fields.filter((f) => f.name !== decl.tagField).map((f) => [f.name, f.value]))
      if (variant.fields.every((vf) => nonTag.has(vf.name) || vf.optional)) {
        const args = variant.fields.map((vf) => ({
          name: vf.name,
          value: nonTag.get(vf.name) ?? ({ kind: "null", isUndefined: true } as IrExpr),
        }))
        return { kind: "datatypeCtor", ctorName: variant.name, args }
      }
    }
  }

  // Case 3: Exact match against an expected record type.
  if (!unsupportedProp && spreads.length === 0 && ctx.expectedType?.kind === "named" && ctx.typeDecls) {
    const decl = ctx.typeDecls.get(ctx.expectedType.name)
    if (decl?.kind === "record") {
      const map = new Map(fields.map((f) => [f.name, f.value]))
      if (decl.fields.every((df) => map.has(df.name) || df.optional)) {
        const ordered = decl.fields.map((df) => {
          const rawVal = map.get(df.name)
          if (rawVal === undefined) return { name: df.name, value: { kind: "null", isUndefined: true } as IrExpr }
          if (df.optional && df.type.kind === "option" && rawVal.kind !== "null" && inferExprType(rawVal, ctx).kind !== "option") {
            return { name: df.name, value: { kind: "call", name: "Some", args: [rawVal] } as IrExpr }
          }
          return { name: df.name, value: rawVal }
        })
        return { kind: "record", typeName: decl.name, fields: ordered }
      }
    }
  }

  ctx.addTrustNote({
    name: expr.getText().slice(0, 40),
    reason: "Untyped object literal cannot be lowered to a nominal Dafny record safely.",
    line: ctx.lineOfPos(expr.getStart()),
    filePath: ctx.filePath,
    kind: "unlowerable-expr",
  })
  return { kind: "record", typeName: "", fields }
}
