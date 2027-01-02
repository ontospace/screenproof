import { mapAsync } from "../../lang/ts/async"
import { NUMBER_PREDICATES } from "./number-predicates"
// Lowers TypeScript method calls (strings, arrays, maps, sets), Math.*, Number.*, and String(...) to Dafny IR.
import { unwrapExpr, type TsExpression } from "../ast-utils"
import { childrenOf } from "./ir-children"
import type { ExprLowerCtx } from "./lower-expr"
import { emitMiniExpr } from "./lower-expr-helpers"
import { inferExprType, isMapExpr, isSetExpr, isStringExpr } from "./lower-expr-types"
import { allowUndefined, resolveTypeAlias } from "./lower-types"
import {
  isUtf16ClampedMethod,
  isUtf16Method,
  isUtf16Number,
  isUtf16SearchMethod,
  lowerUtf16ClampedMethod,
  lowerUtf16Method,
  lowerUtf16Position,
  lowerUtf16Predicate,
  lowerUtf16Search,
} from "./lower-utf16"
import { lowerArrayPosition } from "./reference-positions"
import { requiredReceiver } from "./projection"
import { joinArray, prepareSearch, splitString } from "./method-array-values"
import { evaluateSourceOnce } from "./source-evaluation"
import { materializedArrayCopy } from "./slot-materialization"
import type { IrExpr } from "./types"
import { liftReferenceOption } from "./reference-targets"

/** A concat argument that is an array literal uses the receiver's element
 * layout. Scalar object arguments use the layout for one element. */
export const lowerMethodArguments = async (
  method: string,
  receiver: IrExpr,
  args: readonly TsExpression[],
  ctx: ExprLowerCtx,
  lower: (expr: TsExpression, ctx: ExprLowerCtx) => IrExpr | Promise<IrExpr>
): Promise<readonly IrExpr[]> => {
  const carrier = method === "concat" ? resolveTypeAlias(inferExprType(requiredReceiver(receiver, ctx), ctx), ctx.typeDecls) : undefined
  if (carrier?.kind !== "seq") return await mapAsync(args, async (arg) => await lower(arg, ctx))
  const { ts } = ctx
  return await mapAsync(args, async (arg) => {
    const expr = unwrapExpr(ts, arg)
    const expectedType = ts.isArrayLiteralExpression(expr) ? carrier : ts.isObjectLiteralExpression(expr) ? carrier.elem : undefined
    return await lower(arg, expectedType ? { ...ctx, expectedType } : ctx)
  })
}

/** Lower a method call on a string, sequence, map, or set receiver. */
export const lowerMethodCall = async (
  receiver: IrExpr,
  method: string,
  args: readonly IrExpr[],
  usePrelude: (helper: string) => void,
  varTypes: ExprLowerCtx["varTypes"],
  ctx?: ExprLowerCtx
): Promise<IrExpr | undefined> => {
  const payload = ctx ? requiredReceiver(receiver, ctx) : receiver
  const type = ctx && resolveTypeAlias(inferExprType(payload, ctx), ctx.typeDecls)
  if (type?.kind === "map" && type.objectProperties) return undefined
  const target = ctx ? prepareSearch(payload, method, args[0], ctx) : payload
  const call = await lowerOnPayload(target, method, args, usePrelude, varTypes, ctx)
  return call?.kind === "call" && call.args[0] === target ? { ...call, sourceMethod: method } : call
}

const lowerOnPayload = async (
  target: IrExpr,
  method: string,
  args: readonly IrExpr[],
  usePrelude: (helper: string) => void,
  varTypes: ExprLowerCtx["varTypes"],
  ctx?: ExprLowerCtx
): Promise<IrExpr | undefined> => {
  const isStr =
    ctx !== undefined
      ? isStringExpr(target, ctx)
      : target.kind === "string" ||
        (target.kind === "var" && varTypes?.get(target.name) === "string") ||
        (target.kind === "call" && /^Str|^(IntToString|BoolToString)/.test(target.name))
  const isMap = ctx !== undefined ? isMapExpr(target, ctx) : target.kind === "map" || (target.kind === "var" && varTypes?.get(target.name) === "map")
  const isSet = ctx !== undefined ? isSetExpr(target, ctx) : target.kind === "set" || (target.kind === "var" && varTypes?.get(target.name) === "set")
  let a0 = args[0]
  const a1 = args[1]
  if (ctx !== undefined && isStr && isUtf16SearchMethod(method)) return await lowerUtf16Search(target, method, args, ctx)
  if (ctx !== undefined && isUtf16Method(method)) {
    const stringMethod = await lowerUtf16Method(target, method, args, ctx)
    if (stringMethod !== undefined || isStr || method !== "at") return stringMethod
  }
  if (ctx && !isStr && ["at", "includes", "indexOf", "lastIndexOf"].includes(method)) {
    const t = resolveTypeAlias(inferExprType(target, ctx), ctx.typeDecls)
    ctx.readArraySlot?.(t.kind === "seq" ? t.elem : { kind: "unknown" })
    if (t.kind === "seq" && a0 && method !== "at") a0 = liftReferenceOption(a0, t.elem, ctx)
  }
  if (ctx !== undefined && isStr && isUtf16ClampedMethod(method)) return await lowerUtf16ClampedMethod(target, method, args, ctx)
  // indexOf and lastIndexOf skip absent keys. When an undefined
  // needle could match a hole, require that even the inclusive search
  // cannot find a match. Other needles cannot equal a missing value.
  const indexSearch = (name: string, terms: readonly IrExpr[]): IrExpr => {
    const value: IrExpr = { kind: "call", name, args: terms, sourceMethod: method }
    if (!ctx?.typeEnv?.slotValues) return value
    const needle = terms[1]!
    if (needle.kind === "call" && needle.name === "Some") return value
    const candidate = resolveTypeAlias(inferExprType(needle, ctx), ctx.typeDecls)
    if (candidate.kind !== "option" && needle.kind !== "null" && candidate.kind !== "unknown") return value
    const key = ctx.freshTemp?.("spSearch") ?? "spSearch"
    const result: IrExpr = { kind: "var", name: key }
    const defined: IrExpr =
      needle.kind === "null" ? { kind: "bool", value: needle.isUndefined === false } : { kind: "unop", op: "!", expr: { kind: "isVariant", target: needle, ctorName: "None" } }
    const type = resolveTypeAlias(inferExprType(target, ctx), ctx.typeDecls)
    if (type.kind === "seq" && type.elem.kind === "option" && type.elem.holeOnly && (needle.kind === "var" || needle.kind === "null")) {
      return { kind: "let", name: key, value, body: { kind: "ternary", cond: defined, thenExpr: result, elseExpr: { kind: "int", value: -1 } } }
    }
    return {
      kind: "let",
      name: key,
      value,
      body: result,
      bindingType: { kind: "prim", name: "int" },
      checks: [{ kind: "binop", op: "||", left: defined, right: { kind: "binop", op: "==", left: result, right: { kind: "int", value: -1 } } }],
    }
  }
  switch (method) {
    case "trim":
      usePrelude("StrTrim")
      return { kind: "call", name: "StrTrim", args: [target] }
    case "trimStart":
    case "trimLeft":
      usePrelude("StrTrimLeft")
      return { kind: "call", name: "StrTrimLeft", args: [target] }
    case "trimEnd":
    case "trimRight":
      usePrelude("StrTrimRight")
      return { kind: "call", name: "StrTrimRight", args: [target] }
    case "toLowerCase":
      if (!isStr || args.length !== 0) return undefined
      if (target.kind === "string") return { kind: "string", value: target.value.toLowerCase() }
      usePrelude("StrToLower")
      return { kind: "call", name: "StrToLower", args: [target] }
    case "toUpperCase":
      if (!isStr || args.length !== 0) return undefined
      if (target.kind === "string") return { kind: "string", value: target.value.toUpperCase() }
      usePrelude("StrToUpper")
      return { kind: "call", name: "StrToUpper", args: [target] }
    case "startsWith":
      if (a0 === undefined) return undefined
      if (a1 !== undefined) {
        usePrelude("StrStartsWithAt")
        return { kind: "call", name: "StrStartsWithAt", args: [target, a0, a1] }
      }
      usePrelude("StrStartsWith")
      return { kind: "call", name: "StrStartsWith", args: [target, a0] }
    case "endsWith":
      if (a0 === undefined) return undefined
      if (a1 !== undefined) {
        usePrelude("StrEndsWithAt")
        return { kind: "call", name: "StrEndsWithAt", args: [target, a0, a1] }
      }
      usePrelude("StrEndsWith")
      return { kind: "call", name: "StrEndsWith", args: [target, a0] }
    case "includes":
      if (a0 === undefined) return undefined
      if (isStr) {
        usePrelude("StrIncludes")
        return { kind: "call", name: "StrIncludes", args: [target, a0] }
      }
      if (args.length > 2) return undefined
      if (a1 !== undefined) {
        const from = lowerArrayPosition(a1, target, ctx)
        if (from === undefined) return undefined
        usePrelude("SeqIncludesFrom")
        return { kind: "call", name: "SeqIncludesFrom", args: [target, a0, from] }
      }
      usePrelude("SeqIncludes")
      return { kind: "call", name: "SeqIncludes", args: [target, a0] }
    case "indexOf":
      if (a0 === undefined) return undefined
      if (isStr) {
        if (a1 !== undefined) {
          usePrelude("StrIndexOfClamp")
          return { kind: "call", name: "StrIndexOfClamp", args: [target, a0, a1] }
        }
        usePrelude("StrIndexOf")
        return { kind: "call", name: "StrIndexOf", args: [target, a0] }
      }
      if (args.length > 2) return undefined
      if (a1 !== undefined) {
        const from = lowerArrayPosition(a1, target, ctx)
        if (from === undefined) return undefined
        usePrelude("SeqIndexOfClamp")
        return indexSearch("SeqIndexOfClamp", [target, a0, from])
      }
      usePrelude("SeqIndexOf")
      return indexSearch("SeqIndexOf", [target, a0])
    case "lastIndexOf":
      if (a0 === undefined) return undefined
      if (args.length > 2) return undefined
      if (a1 !== undefined) {
        const from = lowerArrayPosition(a1, target, ctx)
        if (from === undefined) return undefined
        usePrelude("SeqLastIndexOfClamp")
        return indexSearch("SeqLastIndexOfClamp", [target, a0, from])
      }
      usePrelude("SeqLastIndexOf")
      return indexSearch("SeqLastIndexOf", [target, a0])
    case "slice": {
      if (isStr && ctx !== undefined) {
        const start = lowerUtf16Position(a0 ?? { kind: "int", value: 0 }, target, ctx, true)
        const end = a1 === undefined || (a1.kind === "null" && a1.isUndefined === true) ? { kind: "len" as const, target } : lowerUtf16Position(a1, target, ctx, true)
        if (start === undefined || end === undefined || args.length > 2) return undefined
        usePrelude("StrSlice")
        return { kind: "call", name: "StrSlice", args: [target, start, end] }
      }
      const start = a0 ?? { kind: "int", value: 0 }
      const end = a1 ?? { kind: "len", target }
      if (isStr) {
        usePrelude("StrSlice")
        return { kind: "call", name: "StrSlice", args: [target, start, end] }
      }
      usePrelude("SeqSlice")
      return { kind: "call", name: "SeqSlice", args: [target, start, end] }
    }
    case "substring": {
      if (!isStr) return undefined
      const start = a0 ?? { kind: "int", value: 0 }
      const end = a1 ?? { kind: "len", target }
      usePrelude("StrSubstring")
      return { kind: "call", name: "StrSubstring", args: [target, start, end] }
    }
    case "repeat":
      if (!isStr || a0 === undefined) return undefined
      usePrelude("StrRepeat")
      return { kind: "call", name: "StrRepeat", args: [target, a0] }
    case "padStart":
      if (!isStr || a0 === undefined) return undefined
      usePrelude("StrPadStart")
      return { kind: "call", name: "StrPadStart", args: [target, a0, a1 ?? { kind: "string", value: " " }] }
    case "padEnd":
      if (!isStr || a0 === undefined) return undefined
      usePrelude("StrPadEnd")
      return { kind: "call", name: "StrPadEnd", args: [target, a0, a1 ?? { kind: "string", value: " " }] }
    case "split":
      return ctx && isStr && args.length <= 1 ? splitString(target, a0, ctx) : undefined
    case "join":
      return ctx && args.length <= 1 ? await joinArray(target, a0, ctx) : undefined
    case "concat": {
      if (args.length === 0) {
        if (isStr) return target
        usePrelude("SeqCopy")
        return { kind: "call", name: "SeqCopy", args: [target] }
      }
      const carrier = ctx && !isStr ? resolveTypeAlias(inferExprType(target, ctx), ctx.typeDecls) : undefined
      let acc = target
      for (const part of args) {
        let rhs = part
        if (ctx && !isStr) {
          const type = resolveTypeAlias(inferExprType(part, ctx), ctx.typeDecls)
          const optionalCarrier = type.kind === "option" ? resolveTypeAlias(type.inner, ctx.typeDecls) : undefined
          if (type.kind === "tuple" || optionalCarrier?.kind === "tuple" || optionalCarrier?.kind === "seq") return undefined
          const item = (value: IrExpr): IrExpr => (carrier?.kind === "seq" ? liftReferenceOption(value, carrier.elem, ctx) : value)
          if (part.kind === "seq") rhs = { ...part, elems: part.elems.map(item) }
          else if (type.kind !== "seq" && type.kind !== "unknown") rhs = { kind: "seq", elems: [item(part)] }
        }
        acc = { kind: "binop", op: "+", left: acc, right: rhs }
      }
      return acc
    }
    case "toReversed":
      if (ctx) return materializedArrayCopy(target, "SeqReverse", ctx)
      usePrelude("SeqReverse")
      return { kind: "call", name: "SeqReverse", args: [target] }
    case "at": {
      if (args.length > 1) return undefined
      const position = lowerArrayPosition(a0 ?? { kind: "int", value: 0 }, target, ctx)
      if (position === undefined) return undefined
      const type = ctx && resolveTypeAlias(inferExprType(target, ctx), ctx.typeDecls)
      const elemType = type?.kind === "seq" ? type.elem : undefined
      const returnType = elemType && allowUndefined(elemType, ctx?.typeDecls)
      const helper = elemType && resolveTypeAlias(elemType, ctx?.typeDecls).kind === "option" ? "SeqAtOption" : "SeqAt"
      usePrelude(helper)
      return { kind: "call", name: helper, args: [target, position], ...(returnType ? { returnType } : {}) }
    }
    case "has": {
      if (a0 === undefined) return undefined
      const type = ctx && resolveTypeAlias(inferExprType(target, ctx), ctx.typeDecls)
      const receiver = target
      const collection = type
      const key = collection?.kind === "set" ? collection.elem : collection?.kind === "map" ? collection.key : undefined
      if (ctx && key) {
        const element = resolveTypeAlias(key, ctx.typeDecls)
        const arg = resolveTypeAlias(inferExprType(a0, ctx), ctx.typeDecls)
        if (element.kind === "option") a0 = liftReferenceOption(a0, key, ctx)
        else if (arg.kind === "option") {
          // Absent keys cannot be members of a non-nullable domain.
          // Evaluate both arguments before guarding the payload selector.
          const membership = (base: IrExpr, k: IrExpr): IrExpr => ({
            kind: "binop",
            op: "&&",
            left: { kind: "isVariant", target: k, ctorName: "Some" },
            right: { kind: "binop", op: "in", left: { kind: "field", target: k, field: "value", unwrapOption: true }, right: base },
          })
          return a0.kind === "var" ? membership(receiver, a0) : bindMathArgs([receiver, a0], ctx, ([base, k]) => membership(base!, k!))
        }
      }
      return { kind: "binop", op: "in", left: a0, right: receiver }
    }
    case "get": {
      if (a0 === undefined || args.length !== 1) return undefined
      const type = ctx && resolveTypeAlias(inferExprType(target, ctx), ctx.typeDecls)
      if (type ? type.kind !== "map" || type.objectProperties : !isMap) return undefined
      const valueType = type?.kind === "map" ? type.value : undefined
      const returnType = valueType && allowUndefined(valueType, ctx?.typeDecls)
      const helper = valueType && resolveTypeAlias(valueType, ctx?.typeDecls).kind === "option" ? "MapGetOption" : "MapGet"
      usePrelude(helper)
      return { kind: "call", name: helper, args: [target, a0], ...(returnType ? { returnType } : {}) }
    }
    case "add":
      return a0 !== undefined ? { kind: "binop", op: "+", left: target, right: { kind: "set", elems: [a0] } } : undefined
    case "set":
      if (isMap && a0 !== undefined && a1 !== undefined) {
        return { kind: "raw", code: `${emitMiniExpr(target)}[${emitMiniExpr(a0)} := ${emitMiniExpr(a1)}]` }
      }
      return undefined
    case "delete":
      if ((isMap || isSet) && a0 !== undefined) {
        return { kind: "binop", op: "-", left: target, right: { kind: "set", elems: [a0] } }
      }
      return undefined
    case "keys":
      if (isMap && args.length === 0) return { kind: "field", target, field: "Keys" }
      return undefined
    case "values":
      if (isMap && args.length === 0) return { kind: "field", target, field: "Values" }
      return undefined
    default:
      return undefined
  }
}

/** Retain the eager evaluation of supplied arguments even when an intrinsic
 * only consumes some of their values. */
const bindMathArgs = (args: readonly IrExpr[], ctx: ExprLowerCtx, build: (values: readonly IrExpr[]) => IrExpr): IrExpr => {
  const used = new Set<string>()
  const visit = (expr: IrExpr): void => {
    if (expr.kind === "var" || expr.kind === "let") used.add(expr.name)
    childrenOf(expr).forEach(visit)
  }
  args.forEach(visit)
  let suffix = 0
  const names = args.map(() => {
    if (ctx.freshTemp !== undefined) return ctx.freshTemp("spMath")
    let name: string
    do name = `spMath_${suffix++}`
    while (used.has(name))
    return name
  })
  const body = build(names.map((name) => ({ kind: "var", name })))
  return args.reduceRight<IrExpr>((inside, value, i) => ({ kind: "let", name: names[i]!, value, body: inside }), body)
}

const nonfinite = (value: number): IrExpr => ({ kind: "real", value })
const mathUnary: Readonly<Record<string, string>> = {
  abs: "MathAbs",
  ceil: "MathCeil",
  floor: "MathFloor",
  round: "MathRound",
  sqrt: "MathSqrt",
  trunc: "MathTrunc",
}

/** Lower Math intrinsics without discarding any evaluated operand. A binary
 * extremum composes after the arguments have all been evaluated. */
export const lowerMathCall = (method: string, args: readonly IrExpr[], ctx: ExprLowerCtx): IrExpr | undefined => {
  const [a0, a1] = args
  if (method === "min" || method === "max") {
    const name = method === "min" ? "MathMin" : "MathMax"
    if (a0 === undefined) return nonfinite(method === "min" ? Infinity : -Infinity)
    ctx.usePrelude(name)
    const pair = (left: IrExpr, right: IrExpr): IrExpr => ({ kind: "call", name, args: [left, right] })
    if (a1 === undefined) {
      // A one-argument extremum still converts its argument to Number.
      return bindMathArgs(args, ctx, ([only]) => pair(only!, only!))
    }
    if (args.length === 2) return pair(a0, a1)
    return bindMathArgs(args, ctx, (values) => values.slice(1).reduce(pair, values[0]!))
  }

  if (method === "pow") {
    if (a0 === undefined) return nonfinite(NaN)
    if (a1 === undefined) return undefined
    const t0 = inferExprType(a0, ctx)
    const t1 = inferExprType(a1, ctx)
    if ((t0.kind === "prim" && t0.name === "real") || (t1.kind === "prim" && t1.name === "real")) return undefined
    ctx.usePrelude("IntPow")
    const pow = (values: readonly IrExpr[]): IrExpr => ({ kind: "call", name: "IntPow", args: values.slice(0, 2) })
    return args.length === 2 ? pow(args) : bindMathArgs(args, ctx, pow)
  }

  const unary = Object.hasOwn(mathUnary, method) ? mathUnary[method] : undefined
  if (unary === undefined && method !== "sign") return undefined
  if (a0 === undefined) return nonfinite(NaN)
  const type = method === "sign" ? inferExprType(a0, ctx) : undefined
  const name = unary ?? (type?.kind === "prim" && type.name === "real" ? "MathSignReal" : "MathSign")
  if (name !== "MathSqrt") ctx.usePrelude(name)
  const call = (values: readonly IrExpr[]): IrExpr => ({ kind: "call", name, args: values.slice(0, 1) })
  return args.length === 1 ? call(args) : bindMathArgs(args, ctx, call)
}

/** Preserve Number predicates in IR so the IEEE-754 backend sees their original operand. */
export const lowerNumberStaticCall = async (method: string, args: readonly IrExpr[], ctx: ExprLowerCtx): Promise<IrExpr | undefined> => {
  const name = NUMBER_PREDICATES[method]
  if (name === undefined || args.length !== 1) return undefined
  const arg = args[0]!
  const utf16 = lowerUtf16Predicate(method, arg, ctx)
  if (utf16 !== undefined) return utf16
  if (arg.kind === "null") return { kind: "bool", value: false }
  if (name === "IsSafeInt") ctx.usePrelude("IsSafeInt")
  const type = resolveTypeAlias(inferExprType(arg, ctx), ctx.typeDecls)
  // Number predicates never coerce BigInt. Keep the operand in the VC,
  // including any preconditions, partial projections, or effects.
  if (type.kind === "prim" && type.runtime === "bigint") {
    const name = ctx.freshTemp?.("spObservedBigInt") ?? "spObservedBigInt"
    return { kind: "let", name, value: arg, bindingType: type, body: { kind: "bool", value: false } }
  }
  const inner = type.kind === "option" && !type.absentOnly ? resolveTypeAlias(type.inner, ctx.typeDecls) : undefined
  const numeric =
    (inner?.kind === "prim" && inner.runtime !== "bigint" && ["int", "nat", "real"].includes(inner.name)) || (inner?.kind === "literal" && typeof inner.value === "number")
  if (!numeric) return { kind: "call", name, args }

  // Number predicates do not coerce null or undefined. Only test the payload
  // after checking presence, and preserve effects in the operand evaluation.
  return await evaluateSourceOnce(
    arg,
    ctx,
    "spNumber",
    async (observed) => ({
      kind: "binop",
      op: "&&",
      left: { kind: "isVariant", target: observed, ctorName: "Some" },
      right: { kind: "call", name, args: [{ kind: "field", target: observed, field: "value", unwrapOption: true }] },
    }),
    type
  )
}

export const lowerSameValueCall = (args: readonly IrExpr[]): IrExpr | undefined => (args.length === 2 ? { kind: "call", name: "JsSameValue", args } : undefined)

/** Primitive calls and interpolation both use ECMAScript ToString. */
export const lowerStringConversion = (arg: IrExpr, ctx: ExprLowerCtx): IrExpr | undefined => {
  if (isStringExpr(arg, ctx)) return arg
  const t = resolveTypeAlias(inferExprType(arg, ctx), ctx.typeDecls)
  if (arg.kind === "real" || (arg.kind === "int" && arg.raw === undefined)) return { kind: "string", value: String(arg.value) }
  if ((t.kind === "prim" && ["int", "real", "nat"].includes(t.name)) || (t.kind === "literal" && typeof t.value === "number") || isUtf16Number(arg, ctx)) {
    ctx.usePrelude("IntToString")
    const exact = t.kind === "prim" && t.runtime === "bigint"
    return { kind: "call", name: "IntToString", args: [arg], ...(exact ? {} : { numberToString: true }) }
  }
  if (t.kind === "prim" && t.name === "bool") {
    ctx.usePrelude("BoolToString")
    return { kind: "call", name: "BoolToString", args: [arg] }
  }
  return undefined
}
