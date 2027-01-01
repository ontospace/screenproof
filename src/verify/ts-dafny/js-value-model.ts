// JS values that the program can carry and compare without inspecting
// their internals. A key is an uninterpreted identity token represented by
// a mathematical string, never by contents, a hash, or a source name.
// Equal primitives share a key. Every object or symbol has its own key.
// The other constructors make SameValue, Strict Equality and ToBoolean
// distinguish exactly the required cases, including the two signed zeros.
import { resolveTypeAlias } from "./lower-type-aliases"
import type { TypeEnv } from "./lower-types"
import type { IrType, IrVariant } from "./types"

const token = (name: string): IrVariant => ({ name, fields: [{ name: "spValueKey", type: { kind: "prim", name: "string" } }] })
const unit = (name: string): IrVariant => ({ name, fields: [] })
const models = {
  SpJsPayload: [token("SpJsTruthy"), unit("SpJsNaN"), unit("SpJsPlusZero"), unit("SpJsMinusZero"), unit("SpJsFalse"), unit("SpJsZeroBigInt"), unit("SpJsEmpty")],
  SpJsObject: [token("SpJsReference")],
  SpTextOrObject: [token("SpStringPayload"), token("SpObjectPayload")],
}
type Model = keyof typeof models
export const JS_VALUE_SYMBOLS = [
  ...Object.keys(models),
  ...Object.values(models)
    .flat()
    .map((v) => v.name),
]
export const payloadType = (name: Model, env: TypeEnv): IrType => {
  env.decls.set(name, { kind: "datatype", name, variants: models[name], typeParams: [] })
  const inner: IrType = { kind: "named", name }
  return name === "SpJsPayload" ? { kind: "option", inner, absence: "both" } : inner
}

export const payloadModel = (t: IrType, decls?: ReadonlyMap<string, import("./types").IrTypeDecl>): Model | undefined => {
  const type = resolveTypeAlias(t, decls)
  const data = type.kind === "option" ? resolveTypeAlias(type.inner, decls) : type
  return data.kind === "named" && Object.hasOwn(models, data.name) ? (data.name as Model) : undefined
}

export const textObjectUnion = (types: readonly IrType[], env: TypeEnv): IrType | undefined => {
  if (types.length !== 2 || !types.some((t) => t.kind === "prim" && t.name === "string")) return undefined
  if (!types.some((t) => t.kind === "named" && (t.name === "SpJsObject" || (t.name === "Date" && env.decls.get(t.name)?.kind === "opaque")))) return undefined
  return payloadType("SpTextOrObject", env)
}

const predicate = (name: string, params: string, body: string) => ({ deps: ["Option"], code: `predicate ${name}(${params}) { ${body} }` })
const pair = "x: Option<SpJsPayload>, y: Option<SpJsPayload>"
export const JS_VALUE_PRELUDE = {
  SpInvokedAnswer: { deps: ["Option"], code: "predicate SpInvokedAnswer(reply:bool, key:Option<string>) requires key.Some? {reply}" },
  SpObservedAnswer: {
    deps: ["Option"],
    code: "predicate SpObservedAnswer(reply:bool, reached:bool, actual:Option<string>, requested:Option<string>) requires reached && actual.Some? && actual == requested {reply}",
  },
  SpJsSameValue: predicate("SpJsSameValue", pair, "x == y"),
  SpJsStrictEqual: predicate(
    "SpJsStrictEqual",
    pair,
    "if x.Some? && y.Some? then !x.value.SpJsNaN? && (x == y || ((x.value.SpJsPlusZero? || x.value.SpJsMinusZero?) && (y.value.SpJsPlusZero? || y.value.SpJsMinusZero?))) else x == y"
  ),
  SpJsIsTruthy: predicate("SpJsIsTruthy", "x: Option<SpJsPayload>", "x.Some? && x.value.SpJsTruthy?"),
  SpTextIsTruthy: predicate("SpTextIsTruthy", "x: Option<SpTextOrObject>", "x.Some? && (x.value.SpObjectPayload? || |x.value.spValueKey| > 0)"),
  SpTextEqualsString: predicate("SpTextEqualsString", "x: Option<SpTextOrObject>, y: string", "x.Some? && x.value.SpStringPayload? && x.value.spValueKey == y"),
}
