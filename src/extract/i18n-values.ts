import { flatMapAsync } from "../lang/ts/async"
import type * as ts from "../lang/ts"
import { legacyProperty } from "./i18n-binding"
import {
  allocate,
  arrayOf,
  asStringParts,
  cap,
  combine,
  concrete,
  fork,
  hasKind,
  negate,
  opaque,
  scalar,
  strictEqual,
  truthValue,
  type Context,
  type State,
  type Step,
  type Value,
} from "./i18n-model"

const MAX_TYPED_OBJECT_PROPERTIES = 32
const MAX_TYPED_INPUT_DEPTH = 5

const markInput = (state: State, name: string, value: Value): Step => {
  if (scalar(value)) state.inputs.set(name, String(value))
  return { state, value }
}

export const typedInput = async (ctx: Context, state: State, node: ts.Node, name: string, type: ts.Type, depth = 0): Promise<Step[]> => {
  const { ts: api, checker } = ctx.execution.program
  if (depth > MAX_TYPED_INPUT_DEPTH) return [{ state, value: opaque(`type nesting for "${name}" exceeds ${MAX_TYPED_INPUT_DEPTH}`) }]
  if (type.flags & api.TypeFlags.Never) return []
  if (type.flags & api.TypeFlags.StringLiteral) return [markInput(state, name, type.value as string)]
  if (type.flags & api.TypeFlags.NumberLiteral) return [markInput(state, name, type.value as number)]
  if (type.flags & api.TypeFlags.BigIntLiteral) {
    return [markInput(state, name, type.value as bigint)]
  }
  if (type.flags & api.TypeFlags.BooleanLiteral) return [markInput(state, name, (await checker.typeToString(type)) === "true")]
  if (type.flags & api.TypeFlags.Null) return [markInput(state, name, null)]
  if (type.flags & (api.TypeFlags.Undefined | api.TypeFlags.Void)) return [markInput(state, name, undefined)]
  if (type.isUnion()) return cap(ctx, node, await flatMapAsync(type.types, async (part) => await typedInput(ctx, fork(state), node, name, part, depth + 1)))
  if (type.flags & api.TypeFlags.Boolean) return [markInput(fork(state), name, true), markInput(fork(state), name, false)]
  const unboundedString = (world: State): Step => {
    world.constraints.set(name, { excludes: new Set() })
    return { state: world, value: { kind: "string", parts: [{ input: name }] } }
  }
  const external = (world: State, typeTag: "number" | "bigint" | "symbol" | "object" | "function"): Step => ({
    state: world,
    value: { ...opaque(`external input "${name}" of type ${typeTag}`), typeTag },
  })
  if (type.flags & api.TypeFlags.String) return [unboundedString(state)]
  if (type.flags & api.TypeFlags.Number) return [external(state, "number")]
  if (type.flags & api.TypeFlags.BigInt) return [external(state, "bigint")]
  if (type.flags & api.TypeFlags.ESSymbolLike) return [external(state, "symbol")]
  if (type.flags & (api.TypeFlags.Any | api.TypeFlags.Unknown)) {
    return cap(ctx, node, [
      unboundedString(fork(state)),
      markInput(fork(state), name, true),
      markInput(fork(state), name, false),
      markInput(fork(state), name, null),
      markInput(fork(state), name, undefined),
      ...(["number", "bigint", "symbol", "object", "function"] as const).map((kind) => external(fork(state), kind)),
    ])
  }
  if (type.isTypeParameter()) {
    const constraint = await checker.getBaseConstraintOfType(type)
    if (constraint && constraint !== type) return await typedInput(ctx, state, node, name, constraint, depth + 1)
  }

  if (await checker.isTupleType(type)) {
    const tuple = type
    const common = await checker.getTypeArguments(tuple)
    if (tuple.tuple!.elementFlags.every((flag) => flag === api.ElementFlags.Required)) {
      let variants: { state: State; values: Value[] }[] = [{ state, values: [] }]
      for (const [index, field] of common.entries()) {
        variants = cap(
          ctx,
          node,
          await flatMapAsync(variants, async (entry) =>
            (await typedInput(ctx, entry.state, node, `${name}.${index}`, field, depth + 1)).map((item) => ({ state: item.state, values: [...entry.values, item.value] }))
          )
        )
      }
      return variants.map((entry) => ({ state: entry.state, value: arrayOf(ctx, entry.state, entry.values) }))
    }
  }
  if (type.flags & api.TypeFlags.Object && !(await checker.isArrayType(type)) && !(await type.getCallSignatures()).length) {
    const properties = await checker.getPropertiesOfType(type)
    if (properties.length <= MAX_TYPED_OBJECT_PROPERTIES && (await checker.getIndexInfosOfType(type)).length === 0) {
      let variants: { state: State; fields: Map<string, Value> }[] = [{ state, fields: new Map() }]
      for (const field of properties) {
        const member = field.valueDeclaration ?? field.declarations?.[0]
        const legacy = legacyProperty(ctx, field.getName())
        const fieldType = member ? await checker.getTypeOfSymbolAtLocation(field, member) : await checker.getTypeOfSymbol(field)
        variants = cap(
          ctx,
          node,
          await flatMapAsync(variants, async (entry) => {
            const values = legacy ? [{ state: entry.state, value: legacy }] : await typedInput(ctx, entry.state, node, `${name}.${field.getName()}`, fieldType, depth + 1)
            return values.map((item) => ({ state: item.state, fields: new Map([...entry.fields, [field.getName(), item.value]]) }))
          })
        )
      }
      return variants.map((entry) => ({ state: entry.state, value: allocate(ctx, entry.state, entry.fields, undefined, `undeclared field of external argument "${name}"`) }))
    }
  }
  return [{ state, value: opaque(`external input "${name}" has unsupported type ${await checker.typeToString(type)}`) }]
}

const abstractPlus = (state: State, left: Value, right: Value): Value => {
  const a = asStringParts(state, left)
  const b = asStringParts(state, right)
  return a && b ? combine([...a, ...b]) : opaque("string coercion outside the modeled primitive language")
}

export const unary = (ctx: Context, state: State, operator: ts.SyntaxKind, raw: Value): Value => {
  const { SyntaxKind: k } = ctx.execution.program.ts
  const value = concrete(state, raw)
  if (operator === k.ExclamationToken) return negate(truthValue(state, value))
  if (!scalar(value)) return opaque("nonprimitive unary operand")
  if (operator === k.MinusToken) return typeof value === "bigint" ? -value : -Number(value)
  if (operator === k.PlusToken) return typeof value === "bigint" ? opaque("unary plus on a bigint throws") : Number(value)
  if (operator === k.TildeToken) return typeof value === "bigint" ? ~value : ~Number(value)
  return opaque("unsupported unary operator")
}

const looseEqual = (state: State, a: Value, b: Value): Value => {
  if (a === null || a === undefined)
    return b === null || b === undefined || scalar(b) ? b === null || b === undefined : hasKind(b, "opaque") ? opaque("unresolved nullish operand") : false
  if (b === null || b === undefined) return looseEqual(state, b, a)
  if ((typeof a === "string" && typeof b === "string") || typeof a === typeof b) return strictEqual(state, a, b)
  if (hasKind(a, "string") && typeof b === "string") return strictEqual(state, a, b)
  if (hasKind(b, "string") && typeof a === "string") return strictEqual(state, a, b)
  if (typeof a === "boolean") return looseEqual(state, Number(a), b)
  if (typeof b === "boolean") return looseEqual(state, a, Number(b))
  if (typeof a === "number" && typeof b === "string") return a === Number(b)
  if (typeof b === "number" && typeof a === "string") return b === Number(a)
  return opaque("loose equality requires unmodeled coercion")
}

export const binary = (ctx: Context, state: State, operator: ts.SyntaxKind, rawLeft: Value, rawRight: Value): Value => {
  const { SyntaxKind: k } = ctx.execution.program.ts
  const left = concrete(state, rawLeft)
  const right = concrete(state, rawRight)
  if (operator === k.EqualsEqualsEqualsToken || operator === k.ExclamationEqualsEqualsToken) {
    const equality = strictEqual(state, left, right)
    return operator === k.EqualsEqualsEqualsToken ? equality : negate(equality)
  }
  if (operator === k.EqualsEqualsToken || operator === k.ExclamationEqualsToken) {
    const equality = looseEqual(state, left, right)
    return operator === k.EqualsEqualsToken ? equality : negate(equality)
  }
  if (operator === k.PlusToken && (typeof left === "string" || typeof right === "string" || hasKind(left, "string") || hasKind(right, "string"))) {
    return abstractPlus(state, left, right)
  }
  if (!scalar(left) || !scalar(right)) return opaque("binary operator has an unmodeled operand")
  // Keep the actual JS comparison coercions (including NaN and signed zero).
  const a = left as number
  const b = right as number
  if (operator === k.LessThanToken) return a < b
  if (operator === k.LessThanEqualsToken) return a <= b
  if (operator === k.GreaterThanToken) return a > b
  if (operator === k.GreaterThanEqualsToken) return a >= b
  if (typeof left === "bigint" || typeof right === "bigint") return opaque("binary bigint arithmetic is outside the modeled language")
  const x = Number(left)
  const y = Number(right)
  switch (operator) {
    case k.PlusToken:
      return x + y
    case k.MinusToken:
      return x - y
    case k.AsteriskToken:
      return x * y
    case k.SlashToken:
      return x / y
    case k.PercentToken:
      return x % y
    case k.AsteriskAsteriskToken:
      return x ** y
    case k.AmpersandToken:
      return x & y
    case k.BarToken:
      return x | y
    case k.CaretToken:
      return x ^ y
    case k.LessThanLessThanToken:
      return x << y
    case k.GreaterThanGreaterThanToken:
      return x >> y
    case k.GreaterThanGreaterThanGreaterThanToken:
      return x >>> y
    default:
      return opaque("unsupported binary operator")
  }
}

export const compoundOperator = (ctx: Context, operator: ts.SyntaxKind): ts.SyntaxKind | undefined => {
  const { SyntaxKind: k } = ctx.execution.program.ts
  switch (operator) {
    case k.PlusEqualsToken:
      return k.PlusToken
    case k.MinusEqualsToken:
      return k.MinusToken
    case k.AsteriskEqualsToken:
      return k.AsteriskToken
    case k.SlashEqualsToken:
      return k.SlashToken
    case k.PercentEqualsToken:
      return k.PercentToken
    case k.AsteriskAsteriskEqualsToken:
      return k.AsteriskAsteriskToken
    case k.AmpersandEqualsToken:
      return k.AmpersandToken
    case k.BarEqualsToken:
      return k.BarToken
    case k.CaretEqualsToken:
      return k.CaretToken
    case k.LessThanLessThanEqualsToken:
      return k.LessThanLessThanToken
    case k.GreaterThanGreaterThanEqualsToken:
      return k.GreaterThanGreaterThanToken
    case k.GreaterThanGreaterThanGreaterThanEqualsToken:
      return k.GreaterThanGreaterThanGreaterThanToken
    default:
      return undefined
  }
}

export const typeOf = (state: State, raw: Value): Value => {
  const value = concrete(state, raw)
  if (scalar(value)) return typeof value
  if (hasKind(value, "string")) return "string"
  if (hasKind(value, "condition")) return "boolean"
  if (hasKind(value, "opaque") && value.typeTag) return value.typeTag
  if (hasKind(value, "ref") || hasKind(value, "module") || hasKind(value, "promise")) return "object"
  if (hasKind(value, "closure") || hasKind(value, "translator") || hasKind(value, "native")) return "function"
  return opaque("unmodeled typeof operand")
}

export const propertyKey = (state: State, value: Value): string | undefined => {
  const exact = concrete(state, value)
  return scalar(exact) ? String(exact) : undefined
}

export const integerIndex = (key: string): number | undefined => {
  const parsed = Number(key)
  return Number.isInteger(parsed) && parsed >= 0 && parsed < 2 ** 32 - 1 && String(parsed) === key ? parsed : undefined
}
