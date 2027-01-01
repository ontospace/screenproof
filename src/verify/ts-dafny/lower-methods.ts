// Lowers TypeScript method calls (strings, arrays, maps, sets), Math.*, Number.*, and String(...) to Dafny IR.
import type { ExprLowerCtx } from "./lower-expr"
import { emitMiniExpr } from "./lower-expr-helpers"
import { inferExprType, isMapExpr, isSetExpr, isStringExpr } from "./lower-expr-types"
import type { IrExpr } from "./types"

/** Lower a method call on a string, sequence, map, or set receiver. */
export const lowerMethodCall = (
  target: IrExpr,
  method: string,
  args: readonly IrExpr[],
  usePrelude: (helper: string) => void,
  varTypes: ExprLowerCtx["varTypes"],
  ctx?: ExprLowerCtx
): IrExpr | undefined => {
  const isStr =
    ctx !== undefined
      ? isStringExpr(target, ctx)
      : target.kind === "string" ||
        (target.kind === "var" && varTypes?.get(target.name) === "string") ||
        (target.kind === "call" && /^Str|^(IntToString|BoolToString)/.test(target.name))
  const isMap = ctx !== undefined ? isMapExpr(target, ctx) : target.kind === "map" || (target.kind === "var" && varTypes?.get(target.name) === "map")
  const isSet = ctx !== undefined ? isSetExpr(target, ctx) : target.kind === "set" || (target.kind === "var" && varTypes?.get(target.name) === "set")
  const a0 = args[0]
  const a1 = args[1]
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
      usePrelude("StrToLower")
      return { kind: "call", name: "StrToLower", args: [target] }
    case "toUpperCase":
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
      if (a1 !== undefined) {
        usePrelude("SeqIndexOfClamp")
        return { kind: "call", name: "SeqIndexOfClamp", args: [target, a0, a1] }
      }
      usePrelude("SeqIndexOf")
      return { kind: "call", name: "SeqIndexOf", args: [target, a0] }
    case "lastIndexOf":
      if (a0 === undefined) return undefined
      usePrelude("SeqLastIndexOf")
      return { kind: "call", name: "SeqLastIndexOf", args: [target, a0] }
    case "slice": {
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
    case "charAt":
      if (!isStr) return undefined
      usePrelude("StrCharAt")
      return { kind: "call", name: "StrCharAt", args: [target, a0 ?? { kind: "int", value: 0 }] }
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
      if (a0 === undefined) return undefined
      usePrelude("StrSplit")
      return { kind: "call", name: "StrSplit", args: [target, a0] }
    case "join":
      usePrelude("StrJoin")
      return { kind: "call", name: "StrJoin", args: [target, a0 ?? { kind: "string", value: "," }] }
    case "concat": {
      if (args.length === 0) return target
      let acc = target
      for (const part of args) {
        const rhs =
          ctx !== undefined && !isStr && inferExprType(part, ctx).kind !== "seq" && inferExprType(part, ctx).kind !== "unknown" ? ({ kind: "seq", elems: [part] } as IrExpr) : part
        acc = { kind: "binop", op: "+", left: acc, right: rhs }
      }
      return acc
    }
    case "toReversed":
      usePrelude("SeqReverse")
      return { kind: "call", name: "SeqReverse", args: [target] }
    case "at":
      if (a0 === undefined) return undefined
      usePrelude("SeqAt")
      return { kind: "call", name: "SeqAt", args: [target, a0] }
    case "has":
      return a0 !== undefined ? { kind: "binop", op: "in", left: a0, right: target } : undefined
    case "get":
      if (a0 === undefined) return undefined
      usePrelude("MapGet")
      return { kind: "call", name: "MapGet", args: [target, a0] }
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
    case "push":
      return a0 !== undefined ? { kind: "binop", op: "+", left: target, right: { kind: "seq", elems: [a0] } } : undefined
    default:
      return undefined
  }
}

/** Lower `Math.*` static calls to verified TsPrelude helpers. */
export const lowerMathCall = (method: string, args: readonly IrExpr[], ctx: ExprLowerCtx): IrExpr | undefined => {
  const a0 = args[0]
  const a1 = args[1]
  if (a0 === undefined) return undefined
  switch (method) {
    case "min":
      if (a1 === undefined) return a0
      ctx.usePrelude("MathMin")
      return { kind: "call", name: "MathMin", args: [a0, a1] }
    case "max":
      if (a1 === undefined) return a0
      ctx.usePrelude("MathMax")
      return { kind: "call", name: "MathMax", args: [a0, a1] }
    case "abs":
      ctx.usePrelude("MathAbs")
      return { kind: "call", name: "MathAbs", args: [a0] }
    case "floor":
      ctx.usePrelude("MathFloor")
      return { kind: "call", name: "MathFloor", args: [a0] }
    case "ceil":
      ctx.usePrelude("MathCeil")
      return { kind: "call", name: "MathCeil", args: [a0] }
    case "trunc":
      ctx.usePrelude("MathTrunc")
      return { kind: "call", name: "MathTrunc", args: [a0] }
    case "round":
      ctx.usePrelude("MathRound")
      return { kind: "call", name: "MathRound", args: [a0] }
    case "sign": {
      const t0 = inferExprType(a0, ctx)
      if (t0.kind === "prim" && t0.name === "real") {
        ctx.usePrelude("MathSignReal")
        return { kind: "call", name: "MathSignReal", args: [a0] }
      }
      ctx.usePrelude("MathSign")
      return { kind: "call", name: "MathSign", args: [a0] }
    }
    case "pow": {
      if (a1 === undefined) return undefined
      const t0 = inferExprType(a0, ctx)
      const t1 = inferExprType(a1, ctx)
      if ((t0.kind === "prim" && t0.name === "real") || (t1.kind === "prim" && t1.name === "real")) return undefined
      ctx.usePrelude("IntPow")
      return { kind: "call", name: "IntPow", args: [a0, a1] }
    }
    default:
      return undefined
  }
}

/** Lower `Number.isSafeInteger`, `Number.isInteger`, and `Number.isFinite` calls. */
export const lowerNumberStaticCall = (method: string, args: readonly IrExpr[], ctx: ExprLowerCtx, line = 1): IrExpr | undefined => {
  const a0 = args[0]
  if (a0 === undefined) return undefined
  const t0 = inferExprType(a0, ctx)
  if (t0.kind === "unknown") return undefined
  if (method === "isSafeInteger") {
    if (t0.kind === "prim" && (t0.name === "int" || t0.name === "nat")) {
      ctx.usePrelude("IsSafeInt")
      return { kind: "call", name: "IsSafeInt", args: [a0] }
    }
    if (t0.kind === "prim" && t0.name === "real") {
      ctx.usePrelude("IsSafeInt")
      ctx.usePrelude("MathFloor")
      return {
        kind: "binop",
        op: "&&",
        left: { kind: "binop", op: "==", left: a0, right: { kind: "raw", code: `(MathFloor(${emitMiniExpr(a0)}) as real)` } },
        right: { kind: "call", name: "IsSafeInt", args: [{ kind: "call", name: "MathFloor", args: [a0] }] },
      }
    }
    return { kind: "bool", value: false }
  }
  if (method === "isInteger") {
    if (t0.kind === "prim" && (t0.name === "int" || t0.name === "nat" || t0.name === "real")) {
      ctx.addTrustNote({
        name: "Number.isInteger",
        reason: "Number.isInteger cannot be soundly assumed true for IEEE-754 numbers (NaN, Infinity, or fractional values).",
        line,
        filePath: ctx.filePath,
        kind: "float-semantics",
      })
      return { kind: "raw", code: "/* float-semantics: Number.isInteger */ __Unlowerable__" }
    }
    return { kind: "bool", value: false }
  }
  if (method === "isFinite") {
    if (t0.kind === "prim" && (t0.name === "int" || t0.name === "nat" || t0.name === "real")) {
      ctx.addTrustNote({
        name: "Number.isFinite",
        reason: "Number.isFinite cannot be soundly assumed true for IEEE-754 numbers (NaN or ±Infinity).",
        line,
        filePath: ctx.filePath,
        kind: "float-semantics",
      })
      return { kind: "raw", code: "/* float-semantics: Number.isFinite */ __Unlowerable__" }
    }
    return { kind: "bool", value: false }
  }
  return undefined
}

/** Lower `String(x)` and template literal interpolations for `string`, `int`/`nat`, and `bool`. */
export const lowerStringConversion = (arg: IrExpr, ctx: ExprLowerCtx): IrExpr | undefined => {
  if (isStringExpr(arg, ctx)) return arg
  const t = inferExprType(arg, ctx)
  if (t.kind === "prim" && (t.name === "int" || t.name === "nat")) {
    ctx.usePrelude("IntToString")
    return { kind: "call", name: "IntToString", args: [arg] }
  }
  if (t.kind === "prim" && t.name === "bool") {
    ctx.usePrelude("BoolToString")
    return { kind: "call", name: "BoolToString", args: [arg] }
  }
  return undefined
}
