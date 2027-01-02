import { flatMapAsync } from "../../lang/ts/async"
import type { Node } from "../../lang/ts"
import {
  branch,
  isCollection,
  isError,
  isMissing,
  isOpaque,
  NULL,
  opaque,
  scalar,
  select,
  UNDEFINED,
  type Branch,
  type RenderContext,
  type RenderState,
  type Value,
} from "./render-ir"
import { equal, FALSE, floatIsNaN, jsNumberToString, literal, not, op, or, representedInteger, TRUE, type Term } from "./terms"

const MAX_ARRAY_LENGTH = 0xffffffff

export const materialize = async (ctx: RenderContext, state: RenderState, value: Value, at: Node): Promise<Branch<Value>[]> => {
  if (value.tag !== "input") return [branch(state, value)]
  const { ts, checker } = ctx.program
  const { path, type } = value
  const flags = type.flags
  if (flags & ts.TypeFlags.StringLiteral) return [branch(state, scalar(literal(type.value as string)))]
  if (flags & ts.TypeFlags.NumberLiteral) return [branch(state, scalar(literal(type.value as number)))]
  if (flags & ts.TypeFlags.BooleanLiteral) return [branch(state, scalar(literal((await checker.typeToString(type)) === "true")))]
  if (flags & ts.TypeFlags.Boolean) return [branch(state, scalar(ctx.terms.variable("Bool", path)))]
  if (flags & ts.TypeFlags.String) return [branch(state, scalar(ctx.terms.variable("String", path)))]
  if (flags & ts.TypeFlags.Number) return [branch(state, scalar(ctx.terms.variable("Float64", path)))]
  if (flags & ts.TypeFlags.Undefined) return [branch(state, UNDEFINED)]
  if (flags & ts.TypeFlags.Null) return [branch(state, NULL)]
  if (type.isUnion()) {
    const alternatives = type.types
    if (alternatives.length > 12) return [branch(state, opaque(at, `Input ${path} has too many type alternatives.`))]
    const discriminator = ctx.terms.variable("Int", `${path}:type`, { range: [0, alternatives.length - 1] })
    return await flatMapAsync(
      alternatives,
      async (member, i) =>
        await select(
          state,
          equal(discriminator, literal(BigInt(i))),
          async (chosen) => await materialize(ctx, chosen, { tag: "input", path: `${path}|${i}`, type: member }, at),
          async () => []
        )
    )
  }
  if (await checker.isArrayType(type)) {
    const elementType = await checker.getIndexTypeOfType(type, ts.IndexKind.Number)
    if (elementType) {
      return [
        branch(state, {
          tag: "input-array",
          ref: `input:${path}`,
          length: ctx.terms.variable("Int", `${path}.length`, { range: [0, ctx.maxArrayLength ?? MAX_ARRAY_LENGTH] }),
          origin: path,
          indexPath: path,
          offset: literal(0n),
          bounded: false,
          elementType,
        }),
      ]
    }
  }
  if (await checker.isTupleType(type)) {
    const tuple = type
    const elements = await checker.getTypeArguments(tuple)
    const flags = tuple.tuple!.elementFlags
    if (flags.every((flag) => flag === ts.ElementFlags.Required)) {
      return [branch(state, { tag: "array", ref: `input:${path}`, items: elements.map((element, i) => ({ tag: "input", type: element, path: `${path}[${i}]` })) })]
    }
    return [branch(state, opaque(at, `Optional, rest, and variadic tuple input ${path} is not modeled.`))]
  }
  if (flags & ts.TypeFlags.Object || (type.isIntersection() && type.types.every((item) => Boolean(item.flags & ts.TypeFlags.Object)))) {
    return [branch(state, { tag: "object", ref: `input:${path}`, input: { path, type }, fields: new Map() })]
  }
  return [branch(state, opaque(at, `Input ${path} has no supported runtime domain (${await checker.typeToString(type)}).`))]
}

export const getInputProperty = async (ctx: RenderContext, object: Extract<Value, { tag: "object" }>, name: string, at: Node): Promise<Value> => {
  if (!object.input) return UNDEFINED
  const { ts, checker } = ctx.program
  const property = await checker.getPropertyOfType(object.input.type, name)
  if (property?.declarations?.some((decl) => ts.isGetAccessorDeclaration(decl) || ts.isSetAccessorDeclaration(decl)))
    return opaque(at, `Accessor ${name} can execute unmodeled code.`)
  const type = property
    ? await checker.getTypeOfSymbolAtLocation(property, property.valueDeclaration ?? property.declarations?.[0] ?? at)
    : await checker.getIndexTypeOfType(object.input.type, ts.IndexKind.String)
  if (type === undefined) return opaque(at, `No runtime input model for ${object.input.path}.${name}.`)
  return { tag: "input", type, path: /^[A-Za-z_$][\w$]*$/.test(name) ? `${object.input.path}.${name}` : `${object.input.path}[${JSON.stringify(name)}]` }
}

export const arrayItems = (state: RenderState, value: Extract<import("./render-ir").Collection, { tag: "array" }>): readonly (Value | undefined)[] => {
  const updates = state.writes.get(value.ref)
  if (!updates) return value.items
  const writtenLength = updates.get("length")
  const count =
    writtenLength?.tag === "scalar" && writtenLength.term.kind === "constant" && typeof writtenLength.term.value === "number" ? writtenLength.term.value : value.items.length
  return Array.from({ length: count }, (_, i) => updates.get(String(i)) ?? value.items[i])
}

export const arrayLength = (state: RenderState, array: import("./render-ir").Collection): Term => {
  if (array.tag === "array") return literal(BigInt(arrayItems(state, array).length))
  return array.tag === "input-array" ? array.length : array.source.length
}

export const objectFields = (state: RenderState, value: Extract<Value, { tag: "object" }>): ReadonlyMap<string, Value> =>
  new Map([...value.fields, ...(state.writes.get(value.ref) ?? [])])

export const conditionOf = (value: Value): Term | undefined => {
  if (isMissing(value)) return FALSE
  if (isOpaque(value) || isError(value) || value.tag === "input") return undefined
  if (value.tag !== "scalar") return TRUE
  switch (value.term.sort) {
    case "Bool":
      return value.term
    case "String":
      return not(equal(value.term, literal("")))
    case "Float64":
      return not(or(equal(value.term, literal(0)), floatIsNaN(value.term)))
    case "Int":
      return not(equal(value.term, literal(0n)))
  }
}

export const typeofValue = (value: Value): Term | undefined => {
  switch (value.tag) {
    case "undefined":
      return literal("undefined")
    case "scalar":
      return literal(value.term.sort === "Bool" ? "boolean" : value.term.sort === "String" ? "string" : value.term.sort === "Int" ? "bigint" : "number")
    case "builtin":
    case "function":
      return literal(value.tag === "builtin" && value.name.startsWith("browser.") ? "object" : "function")
    case "opaque":
    case "error":
    case "assumed-external":
    case "input":
      return undefined
    default:
      return literal("object")
  }
}

export const jsString = (value: Value): Term | undefined => {
  if (value.tag === "undefined") return literal("undefined")
  if (value.tag === "null") return literal("null")
  if (value.tag !== "scalar") return undefined
  switch (value.term.sort) {
    case "String":
      return value.term
    case "Float64":
      return jsNumberToString(value.term)
    case "Bool":
      return op("String", "ite", (v, a, b) => (v ? a : b), value.term, literal("true"), literal("false"))
    case "Int":
      return undefined
  }
}

export const jsEqual = (left: Value, right: Value): Term | undefined => {
  if (isOpaque(left) || isOpaque(right) || isError(left) || isError(right) || left.tag === "input" || right.tag === "input") return undefined
  if (left.tag === "scalar" && right.tag === "scalar") return equal(left.term, right.term)
  if (left.tag === "scalar" || right.tag === "scalar") return FALSE
  if (isMissing(left) || isMissing(right)) return literal(left.tag === right.tag)
  if ("ref" in left && "ref" in right) {
    if (left.ref === right.ref) return TRUE
    // Distinct input fields can refer to the same object even if their structural types differ.
    if (left.ref.startsWith("input:") && right.ref.startsWith("input:")) return undefined
    return FALSE
  }
  if (left.tag === "builtin" && right.tag === "builtin") return literal(left.name === right.name && left.receiver === right.receiver)
  return left === right ? TRUE : undefined
}

const floatTerm = (value: Value): Term | undefined => (value.tag === "scalar" && value.term.sort === "Float64" ? value.term : undefined)
const numericOp = (kind: number, left: Term, right: Term, ts: RenderContext["program"]["ts"]): Term | undefined => {
  const k = ts.SyntaxKind
  const l = representedInteger(left)
  const r = representedInteger(right)
  if (l && r) {
    switch (kind) {
      case k.GreaterThanToken:
        return op("Bool", ">", (a, b) => (a as bigint) > (b as bigint), l, r)
      case k.GreaterThanEqualsToken:
        return op("Bool", ">=", (a, b) => (a as bigint) >= (b as bigint), l, r)
      case k.LessThanToken:
        return op("Bool", "<", (a, b) => (a as bigint) < (b as bigint), l, r)
      case k.LessThanEqualsToken:
        return op("Bool", "<=", (a, b) => (a as bigint) <= (b as bigint), l, r)
    }
  }
  switch (kind) {
    case k.PlusToken:
      return op("Float64", "fp.add", (a, b) => (a as number) + (b as number), left, right)
    case k.MinusToken:
      return op("Float64", "fp.sub", (a, b) => (a as number) - (b as number), left, right)
    case k.AsteriskToken:
      return op("Float64", "fp.mul", (a, b) => (a as number) * (b as number), left, right)
    case k.SlashToken:
      return op("Float64", "fp.div", (a, b) => (a as number) / (b as number), left, right)
    case k.PercentToken:
      // JavaScript truncates the quotient, unlike IEEE fp.rem. Fold known
      // Float64 inputs directly, including fractions, signed zeros and NaN.
      if (left.kind === "constant" && right.kind === "constant" && typeof left.value === "number" && typeof right.value === "number") return literal(left.value % right.value)
      return undefined
    case k.GreaterThanToken:
      return op("Bool", "fp.gt", (a, b) => (a as number) > (b as number), left, right)
    case k.GreaterThanEqualsToken:
      return op("Bool", "fp.geq", (a, b) => (a as number) >= (b as number), left, right)
    case k.LessThanToken:
      return op("Bool", "fp.lt", (a, b) => (a as number) < (b as number), left, right)
    case k.LessThanEqualsToken:
      return op("Bool", "fp.leq", (a, b) => (a as number) <= (b as number), left, right)
    default:
      return undefined
  }
}

export const binaryTerm = (ctx: RenderContext, kind: number, left: Value, right: Value): Term | undefined => {
  const { ts } = ctx.program
  const k = ts.SyntaxKind
  if (kind === k.EqualsEqualsEqualsToken || kind === k.ExclamationEqualsEqualsToken || kind === k.EqualsEqualsToken || kind === k.ExclamationEqualsToken) {
    const loose = kind === k.EqualsEqualsToken || kind === k.ExclamationEqualsToken
    const samePrimitive = left.tag === "scalar" && right.tag === "scalar" && left.term.sort === right.term.sort
    const noCoercion = !loose || samePrimitive || (isMissing(left) && isMissing(right))
    if (!noCoercion) return undefined
    const same = loose && isMissing(left) && isMissing(right) ? TRUE : jsEqual(left, right)
    return same && (kind === k.ExclamationEqualsEqualsToken || kind === k.ExclamationEqualsToken ? not(same) : same)
  }
  if (kind === k.PlusToken && ((left.tag === "scalar" && left.term.sort === "String") || (right.tag === "scalar" && right.term.sort === "String"))) {
    const a = jsString(left)
    const b = jsString(right)
    return a && b ? op("String", "str.++", (x, y) => String(x) + String(y), a, b) : undefined
  }
  const a = floatTerm(left)
  const b = floatTerm(right)
  return a && b ? numericOp(kind, a, b, ts) : undefined
}

export const objectIsPrimitive = (left: Value, right: Value): Term | undefined => {
  if (left.tag !== "scalar" || right.tag !== "scalar") return jsEqual(left, right)
  if (left.term.sort !== "Float64" || right.term.sort !== "Float64") return equal(left.term, right.term)
  return op("Bool", "=", Object.is, left.term, right.term)
}

export const ownKeys = (state: RenderState, value: Value): readonly string[] | undefined => {
  if (value.tag === "object" && !value.input) return [...objectFields(state, value).keys()]
  if (value.tag === "array") return arrayItems(state, value).flatMap((item, i) => (item === undefined ? [] : [String(i)]))
  return undefined
}

export const method = (value: Value, name: string): Value => ({
  tag: "builtin",
  name: isCollection(value) ? `array.${name}` : `${value.tag}.${name}`,
  receiver: value,
})
