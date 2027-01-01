import { payloadEquality } from "./lower-js-value"
import type { ExprLowerCtx } from "./lower-expr"
import { inferExprType } from "./lower-expr-types"
import { resolveTypeAlias } from "./lower-type-aliases"
import { mapOperands, visitExpression } from "./reference-call-ir"
import { evaluateSourceOnce } from "./source-evaluation"
import type { IrBinOp, IrExpr, IrType } from "./types"
import { UTF16_NUMBER } from "./utf16-model"

const integer = (value: number): IrExpr => ({ kind: "int", value })
const negate = (expr: IrExpr): IrExpr => ({ kind: "unop", op: "!", expr })
const utf16Call = (ctx: ExprLowerCtx, name: string, ...args: readonly IrExpr[]): IrExpr => {
  ctx.usePrelude(name)
  return { kind: "call", name, args }
}

const typeOf = (e: IrExpr, ctx: ExprLowerCtx): IrType => resolveTypeAlias(inferExprType(e, ctx), ctx.typeDecls)
const singleReceiver = async (expr: IrExpr, receiver: IrExpr, ctx: ExprLowerCtx): Promise<IrExpr> => {
  let uses = 0
  visitExpression(expr, (part) => {
    if (part === receiver) uses++
  })
  return uses < 2
    ? expr
    : await evaluateSourceOnce(
        receiver,
        ctx,
        "spStrReceiver",
        async (value) => {
          const replace = async (part: IrExpr): Promise<IrExpr> => (part === receiver ? value : await mapOperands(part, replace))
          return await replace(expr)
        },
        typeOf(receiver, ctx)
      )
}
const isString = (type: IrType): boolean => type.kind === "prim" && type.name === "string"
const isMaybeString = (type: IrType, ctx: ExprLowerCtx): boolean => type.kind === "option" && isString(resolveTypeAlias(type.inner, ctx.typeDecls))
export const isUtf16Number = (e: IrExpr, ctx: ExprLowerCtx): boolean => {
  const type = typeOf(e, ctx)
  return type.kind === "named" && UTF16_NUMBER.kind === "named" && type.name === UTF16_NUMBER.name
}

const numberLiteral = (e: IrExpr): number | undefined => {
  if (e.kind === "real" || (e.kind === "int" && e.raw === undefined)) return e.value
  if (e.kind !== "unop" || e.op !== "-") return undefined
  const inner = numberLiteral(e.expr)
  return inner === undefined ? undefined : -inner
}

const toNumberLiteral = (e: IrExpr): number | undefined => {
  if (e.kind === "null") return e.isUndefined === false ? 0 : NaN
  if (e.kind === "string" || e.kind === "bool") return Number(e.value)
  return numberLiteral(e)
}

const asExactInt = (e: IrExpr, ctx: ExprLowerCtx): IrExpr | undefined => {
  const type = typeOf(e, ctx)
  if (type.kind === "unknown" || (type.kind === "prim" && (type.name === "int" || type.name === "nat") && type.runtime !== "bigint")) {
    // The numeric pass checks the inputs, writes, branches and arithmetic that reach this use.
    return utf16Call(ctx, "SpUtf16IndexInput", e)
  }
  return undefined
}

const asPositionInput = (e: IrExpr, ctx: ExprLowerCtx): IrExpr | undefined => {
  const type = typeOf(e, ctx)
  if (type.kind !== "prim" || type.name !== "real") return asExactInt(e, ctx)
  ctx.usePrelude("SpUtf16IndexInput")
  return { kind: "call", name: "SpUtf16IndexInput", args: [e], parameterTypes: [type] }
}

export const lowerUtf16Position = (e: IrExpr, target: IrExpr, ctx: ExprLowerCtx, sliceEndpoint = false): IrExpr | undefined => {
  const constant = toNumberLiteral(e)
  if (constant !== undefined) {
    if (Number.isNaN(constant)) return integer(0)
    // The maximum ECMAScript string length is 2^53 - 1. Signed infinities and
    // larger magnitudes cannot select a code unit, even for relative positions.
    const outside = Number.MAX_SAFE_INTEGER
    const truncated = Math.trunc(constant)
    if (truncated < -outside) return sliceEndpoint ? integer(0) : { kind: "len", target }
    return truncated >= outside ? { kind: "len", target } : integer(truncated)
  }
  if (isUtf16Number(e, ctx)) return utf16Call(ctx, "SpUtf16IndexFromNumber", e)
  const type = typeOf(e, ctx)
  if (type.kind === "prim" && type.name === "bool") return { kind: "ternary", cond: e, thenExpr: integer(1), elseExpr: integer(0) }
  return asPositionInput(e, ctx)
}

const STRING_METHODS: Readonly<Record<string, string>> = {
  at: "SpUtf16At",
  charAt: "StrCharAt",
  charCodeAt: "SpUtf16CharCodeAt",
  codePointAt: "SpUtf16CodePointAt",
}
export const isUtf16Method = (method: string): boolean => Object.hasOwn(STRING_METHODS, method)
export const isUtf16SearchMethod = (method: string): boolean => method === "indexOf" || method === "lastIndexOf" || method === "includes"
export const isUtf16ClampedMethod = (method: string): boolean => method === "substring" || method === "startsWith" || method === "endsWith"

export const lowerUtf16ClampedMethod = async (target: IrExpr, method: string, args: readonly IrExpr[], ctx: ExprLowerCtx): Promise<IrExpr | undefined> => {
  if (!isString(typeOf(target, ctx)) || args.length > 2) return undefined
  const [first, second] = args
  const defaultEnd = second === undefined || (second.kind === "null" && second.isUndefined === true)
  const position = (arg: IrExpr): IrExpr | undefined => lowerUtf16Position(arg, target, ctx, true)
  if (method === "substring") {
    const start = first === undefined ? integer(0) : position(first)
    const end = defaultEnd ? { kind: "len" as const, target } : position(second)
    return start === undefined || end === undefined ? undefined : await singleReceiver(utf16Call(ctx, "StrSubstring", target, start, end), target, ctx)
  }
  if ((method !== "startsWith" && method !== "endsWith") || first === undefined || !isString(typeOf(first, ctx))) return undefined
  const helper = method === "startsWith" ? "StrStartsWith" : "StrEndsWith"
  if (second === undefined || (method === "endsWith" && defaultEnd)) return utf16Call(ctx, helper, target, first)
  const offset = position(second)
  return offset === undefined ? undefined : await singleReceiver(utf16Call(ctx, `${helper}At`, target, first, offset), target, ctx)
}

export const lowerUtf16Method = async (target: IrExpr, method: string, args: readonly IrExpr[], ctx: ExprLowerCtx): Promise<IrExpr | undefined> => {
  const helper = STRING_METHODS[method]
  if (helper === undefined || args.length > 1) return undefined
  let source = target
  let type = typeOf(target, ctx)
  if (type.kind === "option") {
    type = resolveTypeAlias(type.inner, ctx.typeDecls)
    if (type.kind === "prim" && type.name === "string") source = utf16Call(ctx, "SpUtf16ExactString", target)
  }
  if (type.kind !== "prim" || type.name !== "string") return undefined
  const pos = args[0] === undefined ? integer(0) : lowerUtf16Position(args[0], source, ctx)
  return pos !== undefined ? await singleReceiver(utf16Call(ctx, helper, source, pos), source, ctx) : undefined
}

export const lowerUtf16Search = async (target: IrExpr, method: string, args: readonly IrExpr[], ctx: ExprLowerCtx): Promise<IrExpr | undefined> => {
  if (args.length > 2) return undefined
  const [needle, offset] = args
  const constant = needle === undefined ? "undefined" : needle.kind === "null" ? (needle.isUndefined === false ? "null" : "undefined") : numberLiteral(needle)
  const sub: IrExpr = constant === undefined ? needle! : { kind: "string", value: String(constant) }
  if (!isString(typeOf(sub, ctx))) return undefined

  const last = method === "lastIndexOf"
  if (offset === undefined) return utf16Call(ctx, last ? "StrLastIndexOf" : method === "includes" ? "StrIncludes" : "StrIndexOf", target, sub)
  const pos =
    last && Number.isNaN(toNumberLiteral(offset))
      ? { kind: "len" as const, target }
      : last && isUtf16Number(offset, ctx)
        ? utf16Call(ctx, "SpUtf16LastPosFromNumber", target, offset)
        : lowerUtf16Position(offset, target, ctx, true)
  if (pos === undefined) return undefined
  const index = utf16Call(ctx, last ? "StrLastIndexOfClamp" : "StrIndexOfClamp", target, sub, pos)
  const result: IrExpr = method === "includes" ? { kind: "binop", op: ">=", left: index, right: integer(0) } : index
  return await singleReceiver(result, target, ctx)
}

const MAX_STRING_LENGTH = Number.MAX_SAFE_INTEGER
const canonicalStringKey = (key: string): number => {
  const parsed = Number(key)
  return Number.isSafeInteger(parsed) && parsed >= 0 && parsed < MAX_STRING_LENGTH && String(parsed) === key ? parsed : -1
}

/** Bracket access uses a canonical property key, not the method index's numeric truncation. */
export const lowerUtf16StringIndex = (target: IrExpr, key: IrExpr, ctx: ExprLowerCtx): IrExpr | undefined => {
  if (key.kind === "string") {
    if (key.value === "length") return { kind: "len", target }
    const index = canonicalStringKey(key.value)
    // An unknown named property may resolve via String.prototype.
    if (index === -1 && key.value !== "-0" && String(Number(key.value)) !== key.value) return undefined
    return utf16Call(ctx, "SpUtf16Index", target, integer(index))
  }
  const constant = numberLiteral(key)
  if (constant !== undefined) {
    return utf16Call(ctx, "SpUtf16Index", target, integer(Number.isInteger(constant) && 0 <= constant && constant < MAX_STRING_LENGTH ? constant : -1))
  }
  if (isUtf16Number(key, ctx)) return utf16Call(ctx, "SpUtf16Index", target, utf16Call(ctx, "SpUtf16KeyFromNumber", key))
  const index = asPositionInput(key, ctx)
  return index !== undefined ? utf16Call(ctx, "SpUtf16Index", target, index) : undefined
}

/** ToUint16 truncates first, then reduces modulo 2^16. */
export const lowerFromCharCode = (args: readonly IrExpr[], ctx: ExprLowerCtx): IrExpr | undefined => {
  let result: IrExpr | undefined
  for (const arg of args) {
    const constant = toNumberLiteral(arg)
    let unit: IrExpr
    if (constant !== undefined) {
      const truncated = Math.trunc(constant)
      const operand = Number.isSafeInteger(truncated) ? truncated : String.fromCharCode(constant).charCodeAt(0)
      unit = utf16Call(ctx, "SpUtf16FromCharCode", integer(operand))
    } else if (isUtf16Number(arg, ctx)) {
      unit = utf16Call(ctx, "SpUtf16FromCodeNumber", arg)
    } else {
      const type = typeOf(arg, ctx)
      const narrowed =
        type.kind === "prim" && type.name === "bool" ? { kind: "ternary" as const, cond: arg, thenExpr: integer(1), elseExpr: integer(0) } : asPositionInput(arg, ctx)
      if (narrowed === undefined) return undefined
      unit = utf16Call(ctx, "SpUtf16FromCharCode", narrowed)
    }
    result = result === undefined ? unit : { kind: "binop", op: "+", left: result, right: unit }
  }
  return result ?? { kind: "string", value: "" }
}

const wrapInt = (arg: IrExpr, ctx: ExprLowerCtx): IrExpr | undefined => {
  if (isUtf16Number(arg, ctx)) return arg
  const constant = numberLiteral(arg)
  if (constant !== undefined) {
    if (Number.isNaN(constant)) return utf16Call(ctx, "SpUtf16NumberNaN")
    if (Number.isSafeInteger(constant)) return utf16Call(ctx, "SpUtf16NumberFromInt", integer(constant))
    return undefined
  }
  const exact = asPositionInput(arg, ctx)
  return exact !== undefined ? utf16Call(ctx, "SpUtf16NumberFromInt", exact) : undefined
}

const FLIPPED_COMPARISON: Readonly<Partial<Record<IrBinOp, IrBinOp>>> = { "<": ">", ">": "<", "<=": ">=", ">=": "<=" }
const finite = (ctx: ExprLowerCtx, value: IrExpr): IrExpr => utf16Call(ctx, "SpUtf16NumberIsFinite", value)
const neverEqual = (ctx: ExprLowerCtx, value: IrExpr): IrExpr => utf16Call(ctx, "SpUtf16NumberEq", value, utf16Call(ctx, "SpUtf16NumberNaN"))

const compareLiteral = (value: IrExpr, op: IrBinOp, literal: number, ctx: ExprLowerCtx): IrExpr | undefined => {
  if (Number.isSafeInteger(literal)) return undefined
  if (op === "==" || op === "!=") {
    const unequal = neverEqual(ctx, value)
    return op === "==" ? unequal : negate(unequal)
  }
  if (Number.isNaN(literal)) return neverEqual(ctx, value)
  if (literal > Number.MAX_SAFE_INTEGER) return op === "<" || op === "<=" ? finite(ctx, value) : neverEqual(ctx, value)
  if (literal < Number.MIN_SAFE_INTEGER) return op === ">" || op === ">=" ? finite(ctx, value) : neverEqual(ctx, value)
  const threshold = wrapInt(integer(Math.floor(literal)), ctx)!
  return op === "<" || op === "<=" ? utf16Call(ctx, "SpUtf16NumberLe", value, threshold) : utf16Call(ctx, "SpUtf16NumberLt", threshold, value)
}

const compareStringOptions = (left: IrExpr, right: IrExpr, op: IrBinOp, strict: boolean, ctx: ExprLowerCtx): IrExpr | undefined => {
  if (op === "<" || op === "<=" || op === ">" || op === ">=") {
    // A TypeScript assertion at an out-of-range index still evaluates to
    // undefined. Retain both operands and their original evaluation order.
    const operand = (e: IrExpr): IrExpr | undefined => {
      if (e.kind === "field" && e.unwrapOption && isMaybeString(typeOf(e.target, ctx), ctx)) return e.target
      const t = typeOf(e, ctx)
      if (isMaybeString(t, ctx)) return e
      return isString(t) ? { kind: "call", name: "Some", args: [e] } : undefined
    }
    const a = operand(left),
      b = operand(right)
    if (a && b) return utf16Call(ctx, "SpUtf16StringOrder", a, b, { kind: "bool", value: op === ">" || op === ">=" }, { kind: "bool", value: op === "<=" || op === ">=" })
    return undefined
  }
  if (op !== "==" && op !== "!=") return undefined
  // JavaScript compares string code units when both values are present.
  // An absent value compares equal only to the same absence under ===.
  const l = typeOf(left, ctx)
  const r = typeOf(right, ctx)
  const leftOption = isMaybeString(l, ctx)
  const rightOption = isMaybeString(r, ctx)
  let eq: IrExpr
  if (leftOption && rightOption && (strict || (l.kind === "option" && r.kind === "option" && l.absence === "undefined" && r.absence === "undefined")))
    eq = { kind: "binop", op: "==", left, right, strict: true }
  else if (leftOption && rightOption) eq = utf16Call(ctx, "SpUtf16MaybeStringEq", left, right, { kind: "bool", value: strict })
  else if (leftOption && isString(r)) eq = utf16Call(ctx, "SpUtf16StringEq", left, right)
  else if (rightOption && isString(l)) eq = utf16Call(ctx, "SpUtf16StringEq", right, left)
  else return undefined
  return op === "==" ? eq : negate(eq)
}

export const lowerUtf16Binary = (left: IrExpr, right: IrExpr, op: IrBinOp, strict: boolean, ctx: ExprLowerCtx): IrExpr | undefined => {
  const leftIsCode = isUtf16Number(left, ctx)
  const rightIsCode = isUtf16Number(right, ctx)
  if (!leftIsCode && !rightIsCode) return compareStringOptions(left, right, op, strict, ctx)
  const other = leftIsCode ? right : left
  const value = leftIsCode ? left : right
  const comparison = op === "==" || op === "!=" || op === "<" || op === "<=" || op === ">" || op === ">="
  if (other.kind === "null" && (op === "==" || op === "!=")) {
    const unequal = neverEqual(ctx, value)
    return op === "==" ? unequal : negate(unequal)
  }
  const literal = strict ? numberLiteral(other) : toNumberLiteral(other)
  if (comparison && literal !== undefined) {
    const modeled = compareLiteral(value, leftIsCode ? op : (FLIPPED_COMPARISON[op] ?? op), literal, ctx)
    if (modeled !== undefined) return modeled
  }
  const otherType = typeOf(other, ctx)
  if (otherType.kind === "prim" && op === "+" && otherType.name === "string") return undefined
  if (strict && (op === "==" || op === "!=") && (other.kind === "string" || other.kind === "bool" || (other.kind === "int" && other.raw !== undefined))) {
    const unequal = neverEqual(ctx, value)
    return op === "==" ? unequal : negate(unequal)
  }
  const leftWrapped = !leftIsCode && comparison && !strict && literal !== undefined ? wrapInt(integer(literal), ctx) : wrapInt(left, ctx)
  const rightWrapped = !rightIsCode && comparison && !strict && literal !== undefined ? wrapInt(integer(literal), ctx) : wrapInt(right, ctx)
  if (leftWrapped === undefined || rightWrapped === undefined) return undefined
  if (op === "+" || (op === "-" && leftIsCode)) {
    return utf16Call(ctx, op === "+" ? "SpUtf16NumberAdd" : "SpUtf16NumberSub", leftWrapped, rightWrapped)
  }
  if (op === "==" || op === "!=") {
    const eq = utf16Call(ctx, "SpUtf16NumberEq", leftWrapped, rightWrapped)
    return op === "==" ? eq : negate(eq)
  }
  if (op === "<" || op === "<=") return utf16Call(ctx, op === "<" ? "SpUtf16NumberLt" : "SpUtf16NumberLe", leftWrapped, rightWrapped)
  if (op === ">" || op === ">=") return utf16Call(ctx, op === ">" ? "SpUtf16NumberLt" : "SpUtf16NumberLe", rightWrapped, leftWrapped)
  return undefined
}

export const lowerUtf16Predicate = (method: string, arg: IrExpr, ctx: ExprLowerCtx): IrExpr | undefined => {
  if (!isUtf16Number(arg, ctx)) return undefined
  if (method === "isNaN") return negate(finite(ctx, arg))
  if (method === "isSafeInteger" || method === "isInteger" || method === "isFinite") return finite(ctx, arg)
  return undefined
}

export const lowerUtf16SameValue = (left: IrExpr, right: IrExpr, ctx: ExprLowerCtx): IrExpr | undefined => {
  const dynamic = payloadEquality(left, right, true, ctx)
  if (dynamic) return dynamic
  const a = isUtf16Number(left, ctx)
  const b = isUtf16Number(right, ctx)
  if (a && b) return { kind: "binop", op: "==", left, right }
  if (!a && !b) return undefined
  const code = a ? left : right
  const other = a ? right : left
  const literal = numberLiteral(other)
  if (literal !== undefined) {
    if (Number.isNaN(literal)) return negate(finite(ctx, code))
    if (Object.is(literal, -0) || !Number.isSafeInteger(literal)) return neverEqual(ctx, code)
    return utf16Call(ctx, "SpUtf16NumberEq", code, wrapInt(other, ctx)!)
  }
  return undefined
}

export const lowerUtf16Condition = (arg: IrExpr, ctx: ExprLowerCtx): IrExpr => {
  if (arg.kind === "binop" && (arg.op === "&&" || arg.op === "||")) {
    return { ...arg, left: lowerUtf16Condition(arg.left, ctx), right: lowerUtf16Condition(arg.right, ctx) }
  }
  return isUtf16Number(arg, ctx) ? utf16Call(ctx, "SpUtf16NumberIsTruthy", arg) : arg
}

export const projectUtf16Value = (arg: IrExpr, expected: IrType | undefined, ctx: ExprLowerCtx): IrExpr => {
  const type = expected === undefined ? undefined : resolveTypeAlias(expected, ctx.typeDecls)
  if (type?.kind !== "prim" || type.runtime === "bigint") return arg
  if (arg.kind === "ternary") return { ...arg, thenExpr: projectUtf16Value(arg.thenExpr, expected, ctx), elseExpr: projectUtf16Value(arg.elseExpr, expected, ctx) }
  if (type.name === "string" && isMaybeString(typeOf(arg, ctx), ctx)) return utf16Call(ctx, "SpUtf16ExactString", arg)
  if (type.name !== "int" && type.name !== "nat" && type.name !== "real") return arg
  return isUtf16Number(arg, ctx) ? utf16Call(ctx, type.name === "real" ? "SpUtf16ExactReal" : "SpUtf16Exact", arg) : arg
}

export const lowerUtf16Iterator = (target: IrExpr, ctx: ExprLowerCtx): IrExpr | undefined => {
  const type = typeOf(target, ctx)
  return type.kind === "prim" && type.name === "string" ? utf16Call(ctx, "SpUtf16Iterator", target) : undefined
}

/** Methods in contract text are resolved after record projections and quantifier binders are typed. */
export const deferUtf16 = (operation: string, args: readonly IrExpr[]): IrExpr => ({ kind: "call", name: `@utf16:${operation}`, args })

export const lowerDeferredUtf16 = async (
  name: string,
  args: readonly IrExpr[],
  ctx: ExprLowerCtx,
  lowerMethod: (target: IrExpr, member: string, args: readonly IrExpr[]) => IrExpr | undefined | Promise<IrExpr | undefined>,
  lowerNumber: (member: string, args: readonly IrExpr[]) => IrExpr | undefined | Promise<IrExpr | undefined>
): Promise<IrExpr | undefined> => {
  if (!name.startsWith("@utf16:")) return undefined
  const operation = name.slice("@utf16:".length)
  const fail: IrExpr = { kind: "raw", code: "/* unlowerable UTF-16 contract operation */ __Unlowerable__" }
  if (operation === "String.fromCharCode") return lowerFromCharCode(args, ctx) ?? fail
  if (operation.startsWith("Number.")) return (await lowerNumber(operation.slice("Number.".length), args)) ?? fail
  if (operation === "Object.is" && args.length === 2) return lowerUtf16SameValue(args[0]!, args[1]!, ctx) ?? { kind: "call", name: "JsSameValue", args }
  if (args[0] === undefined) return fail
  return (await lowerMethod(args[0], operation, args.slice(1))) ?? fail
}
