import { flatMapAsync } from "../../lang/ts/async"
import type { Node, Type } from "../../lang/ts"
import { equal, literal } from "../hydration/terms"
import {
  bounded,
  builtin,
  done,
  EMPTY_PROPS,
  guard,
  NIL,
  opaque,
  path,
  scalar,
  select,
  setField,
  UNDEFINED,
  type Model,
  type Path,
  type Props,
  type State,
  type Value,
} from "./model"

export const inputValue = async (model: Model, state: State, type: Type, label: string, depth = 0): Promise<Path[]> => {
  const { ts } = model.program
  const flags = type.flags
  if (flags & ts.TypeFlags.BooleanLiteral) return done(state, scalar(literal((type as Type & { readonly intrinsicName: string }).intrinsicName === "true")))
  if (flags & ts.TypeFlags.Boolean) return done(state, scalar(model.terms.variable("Bool", label)))
  if (type.isStringLiteral() || type.isNumberLiteral()) return done(state, scalar(literal(type.value)))
  if (flags & ts.TypeFlags.String) return done(state, scalar(model.terms.variable("String", label)))
  if (flags & ts.TypeFlags.Number) return done(state, scalar(model.terms.variable("Float64", label)))
  if (flags & (ts.TypeFlags.Undefined | ts.TypeFlags.Void)) return done(state, UNDEFINED)
  if (flags & ts.TypeFlags.Null) return done(state, NIL)
  if (type.isUnion() && type.types.length <= 32 && depth < 4) {
    const selector = model.terms.variable("Int", `${label} choice`, { domain: type.types.map((_, i) => BigInt(i)) })
    return await flatMapAsync(type.types, async (branch, i) => {
      const next = guard(state, equal(selector, literal(BigInt(i))))
      return next ? await inputValue(model, next, branch, `${label}#${i}`, depth + 1) : []
    })
  }
  if ((await type.getCallSignatures()).length > 0) return done(state, builtin(`input:${label}`))
  if (flags & ts.TypeFlags.Object) return done(state, { kind: "input-record", type, label })
  return done(state, opaque(`The runtime value of ${label} is not bounded by a modeled parameter type.`))
}

type InputRecord = Extract<Value, { kind: "input-record" }>

const declaredField = async (model: Model, state: State, record: InputRecord, key: string, at: Node, absent: (state: State) => Path[] | Promise<Path[]>): Promise<Path[]> => {
  const { checker, ts } = model.program
  const property = await checker.getPropertyOfType(record.type, key)
  if (!property) return done(state, opaque(`Additional input field ${record.label}.${key} has no closed type.`))
  const type = await checker.getTypeOfSymbolAtLocation(property, property.valueDeclaration ?? property.declarations?.[0] ?? at)
  const label = `${record.label}.${key}`
  const present = async (next: State) => await inputValue(model, next, type, label)
  return (property.flags & ts.SymbolFlags.Optional) === 0 ? await present(state) : await select(state, model.terms.variable("Bool", `${label} present`), present, absent)
}

export const readInputField = async (model: Model, state: State, record: InputRecord, key: string, at: Node): Promise<Path[]> =>
  await declaredField(model, state, record, key, at, async (next) => done(next, UNDEFINED))

const RELEVANT_PROPERTIES = new Set([
  "href",
  "src",
  "action",
  "formAction",
  "dangerouslySetInnerHTML",
  "onClick",
  "onDoubleClick",
  "onPress",
  "role",
  "onKeyDown",
  "onKeyUp",
  "onKeyPress",
  "type",
])

export const readInputProps = async (model: Model, state: State, record: InputRecord, at: Node): Promise<Path<Props>[]> => {
  const all = await model.program.checker.getPropertiesOfType(record.type)
  const keys = all.length <= 24 ? all : all.filter((sym) => RELEVANT_PROPERTIES.has(sym.name))
  let paths = done<Props>(state, { ...EMPTY_PROPS, open: { node: at, value: opaque(`Spread ${record.label} can supply additional props.`) } })
  const absentValue: Value = opaque("Absent input field sentinel.")
  for (const { name } of keys) {
    paths = bounded(
      model,
      at,
      await flatMapAsync(paths, async (prior) =>
        (await declaredField(model, prior.state, record, name, at, async (next) => done(next, absentValue))).map((result) => {
          if (result.value === absentValue) return path(result.state, { ...prior.value, absent: new Set(prior.value.absent).add(name) })
          return path(result.state, setField(prior.value, name, result.value, at))
        })
      )
    )
  }
  return paths
}
