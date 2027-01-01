import { flatMapAsync } from "../../lang/ts/async"
import type { BindingName, Expression, Node, ObjectLiteralExpression, PropertyName } from "../../lang/ts"
import { unwrapExpr } from "../ast-utils"
import { literal, op } from "../hydration/terms"
import { bindingSlot, functionValue, readExport, readName } from "./bindings"
import type { Execution } from "./execution-types"
import { readInputField, readInputProps } from "./inputs"
import {
  ARRAY_HOLE,
  bounded,
  builtin,
  constant,
  copyFields,
  done,
  EMPTY_PROPS,
  heap,
  nullish,
  opaque,
  ownField,
  path,
  scalar,
  setField,
  slot,
  thrown,
  UNDEFINED,
  unknownEffects,
  type Path,
  type Props,
  type State,
  type Value,
} from "./model"
import { knownInState } from "./operators"

export const allocateRecord = (state: State, props: Props, arrayLength?: number): Path => {
  const id = state.nextId
  return path(heap({ ...state, nextId: id + 1 }, id, props), { kind: "record", id, ...(arrayLength === undefined ? {} : { arrayLength }) })
}

const KNOWN_PROTOTYPE_KEYS = new Set(["__proto__", "constructor", "toString", "toLocaleString", "valueOf", "hasOwnProperty", "isPrototypeOf", "propertyIsEnumerable"])
const ARRAY_METHODS = new Set(["map", "flatMap", "filter", "forEach"])

export const readMember = async (ex: Execution, state: State, receiver: Value, name: string, at: Node): Promise<Path[]> => {
  if (receiver.kind === "throw" || receiver.kind === "opaque") return done(state, receiver)
  if (receiver.kind === "input-record") return await readInputField(ex.model, state, receiver, name, at)
  if (receiver.kind === "record") {
    const record = state.heap.get(receiver.id)
    const field = record && ownField(record, name)
    if (field) return done(field.accessor ? unknownEffects(state, `Accessing ${name} can invoke an unmodeled getter.`) : state, field.value)
    if (receiver.arrayLength !== undefined) {
      if (name === "length") return done(state, scalar(literal(receiver.arrayLength)))
      if (ARRAY_METHODS.has(name)) return done(state, builtin(`array.${name}`, receiver))
    }
    return done(state, KNOWN_PROTOTYPE_KEYS.has(name) ? opaque(`Inherited property ${name} has no execution model.`) : UNDEFINED)
  }
  if (receiver.kind === "builtin") {
    if (receiver.name.startsWith("module:")) {
      const source = ex.model.program.getSourceFile(receiver.name.slice(7))
      if (source) return await readExport(ex.model, state, source, name)
    }
    if (
      receiver.name === "react" ||
      receiver.name === "jsx-runtime" ||
      receiver.name === "react-dom" ||
      receiver.name === "react-dom.root" ||
      receiver.name === "String" ||
      receiver.name === "Object" ||
      receiver.name === "JSON" ||
      receiver.name === "Array" ||
      receiver.name === "Math"
    ) {
      return done(state, builtin(`${receiver.name}.${name}`))
    }
  }
  if (receiver.kind === "scalar" && receiver.term.sort === "String") {
    const text = constant(receiver)
    const index = Number(name)
    if (Number.isInteger(index) && index >= 0 && String(index) === name && typeof text === "string") {
      return done(state, index < text.length ? scalar(literal(text.charAt(index))) : UNDEFINED)
    }
    if (name === "length") {
      // str.len counts UTF-16 units in this encoding. Converting through an FP
      // value keeps JavaScript's Number semantics in later comparisons.
      const len = op("Int", "str.len", (value) => BigInt(String(value).length), receiver.term)
      return done(state, scalar(op("Float64", "((_ to_fp 11 53) RNE (to_real", (value) => Number(value), len)))
    }
    return done(state, builtin(`string.${name}`, receiver))
  }
  if (nullish(receiver)) return done(state, thrown(`Cannot read ${name} from a nullish value.`))
  return done(state, opaque(`Property ${name} is outside the modeled value shape.`))
}

export const spreadProps = async (ex: Execution, state: State, value: Value, at: Node): Promise<Path<Props>[]> => {
  if (nullish(value)) return done(state, EMPTY_PROPS)
  if (value.kind === "record") {
    const props = state.heap.get(value.id) ?? EMPTY_PROPS
    if ([...props.fields.values()].some((field) => field.accessor)) {
      const reason = "Copying this record may invoke unmodeled getters."
      return done(unknownEffects(state, reason), { ...EMPTY_PROPS, open: { node: at, value: opaque(reason) } })
    }
    return done(state, props)
  }
  if (value.kind === "input-record") return await readInputProps(ex.model, state, value, at)
  if (value.kind === "scalar") {
    const raw = constant(value)
    if (typeof raw === "string") {
      const fields = new Map(Array.from({ length: raw.length }, (_, i) => [String(i), { node: at, value: scalar(literal(raw.charAt(i))) }]))
      return done(state, { fields })
    }
    // Even an unbounded string can only contribute numeric own keys.
    return done(state, EMPTY_PROPS)
  }
  return done(state, { ...EMPTY_PROPS, open: { node: at, value: opaque(value.kind === "opaque" ? value.reason : "Spread operand has an unresolved enumerable shape.") } })
}

export const attrName = async (ex: Execution, state: State, name: PropertyName): Promise<Path<string | undefined>[]> => {
  const { ts } = ex.model.program
  if (ts.isIdentifier(name) || ts.isStringLiteralLike(name)) return done(state, name.text)
  if (ts.isNumericLiteral(name)) return done(state, String(Number(name.text)))
  if (ts.isComputedPropertyName(name)) {
    return (await ex.evaluate(state, name.expression)).map(({ state: next, value }) => {
      const raw = knownInState(next, value)
      return path(next, nullish(value) ? (value.kind === "null" ? "null" : "undefined") : raw === undefined ? undefined : String(raw))
    })
  }
  return done(state, undefined)
}

const unknownFields = (props: Props, at: Node, reason: string): Props => copyFields(props, { ...EMPTY_PROPS, open: { node: at, value: opaque(reason) } }, at)

export const objectLiteral = async (ex: Execution, state: State, node: ObjectLiteralExpression): Promise<Path[]> => {
  const { ts } = ex.model.program
  let paths = done<Props | Value>(state, EMPTY_PROPS)
  for (const property of node.properties) {
    paths = bounded(
      ex.model,
      property,
      await flatMapAsync(paths, async (prior) => {
        if ("kind" in prior.value) return [prior]
        const shape = prior.value
        if (ts.isSpreadAssignment(property)) {
          return await flatMapAsync(await ex.evaluate(prior.state, property.expression), async (read): Promise<Path<Props | Extract<Value, { kind: "throw" }>>[]> =>
            read.value.kind === "throw"
              ? [path(read.state, read.value)]
              : (await spreadProps(ex, read.state, read.value, property)).map((spread) => path(spread.state, copyFields(shape, spread.value, property)))
          )
        }
        if (!property.name) return done(prior.state, unknownFields(shape, property, "Object property has no resolved key."))
        return await flatMapAsync(await attrName(ex, prior.state, property.name), async (key) => {
          if (ts.isGetAccessorDeclaration(property) || ts.isSetAccessorDeclaration(property)) {
            return done(
              key.state,
              key.value === undefined
                ? unknownFields(shape, property, "Computed accessor key is unresolved.")
                : {
                    ...shape,
                    fields: new Map(shape.fields).set(key.value, {
                      value: opaque("Executing a user-defined accessor is outside the record model."),
                      node: property,
                      accessor: true,
                    }),
                  }
            )
          }
          const values = ts.isShorthandPropertyAssignment(property)
            ? await readName(ex.model, key.state, property.name, true)
            : ts.isPropertyAssignment(property)
              ? await ex.evaluate(key.state, property.initializer)
              : ts.isMethodDeclaration(property)
                ? [functionValue(key.state, property, key.state.frame)]
                : done(key.state, opaque("Unsupported object property."))
          return values.map((read) => {
            if (read.value.kind === "throw") return read
            if (key.value === undefined) return path(read.state, unknownFields(shape, property, "Computed object key is unresolved."))
            if (key.value === "__proto__" && ts.isPropertyAssignment(property) && !ts.isComputedPropertyName(property.name)) {
              return path(
                read.state,
                read.value.kind === "null" || read.value.kind === "scalar" ? shape : unknownFields(shape, property, "An object literal sets a dynamic prototype.")
              )
            }
            return path(read.state, setField(shape, key.value, read.value, property))
          })
        })
      })
    )
  }
  return paths.map(({ state: next, value }) => ("kind" in value ? path(next, value) : allocateRecord(next, value)))
}

export const recordFromArray = (state: State, values: readonly Value[], at: Node): Path => {
  const fields = new Map(values.flatMap((value, i) => (value === ARRAY_HOLE ? [] : [[String(i), { value, node: at }] as const])))
  return allocateRecord(state, { fields }, values.length)
}

export const readArray = (state: State, value: Value): readonly Value[] | undefined => {
  if (value.kind !== "record" || value.arrayLength === undefined) return undefined
  const props = state.heap.get(value.id)
  if (!props || props.open) return undefined
  return Array.from({ length: value.arrayLength }, (_, i) => props.fields.get(String(i))?.value ?? UNDEFINED)
}

export const writeMember = (state: State, receiver: Value, name: string | undefined, value: Value, at: Node): Path => {
  if (receiver.kind === "throw") return path(state, receiver)
  if (value.kind === "throw") return path(state, value)
  if (receiver.kind === "record") {
    const props = state.heap.get(receiver.id) ?? EMPTY_PROPS
    const arrayIndex = name === undefined ? NaN : Number(name)
    const changesLength =
      receiver.arrayLength !== undefined && (name === "length" || (Number.isInteger(arrayIndex) && arrayIndex >= receiver.arrayLength && String(arrayIndex) === name))
    if (name !== undefined && props.fields.get(name)?.accessor) return path(unknownEffects(state, `Assigning ${name} can invoke an unmodeled setter.`), value)
    const updated =
      name === undefined || name === "__proto__" || changesLength
        ? unknownFields(props, at, "Dynamic record write, prototype write, or array resize.")
        : setField(props, name, value, at)
    return path(heap(state, receiver.id, updated), value)
  }
  if (nullish(receiver)) return path(state, thrown("Cannot write to a nullish receiver."))
  return path(unknownEffects(state, "A write to an unresolved or externally supplied object may change later reads."), value)
}

export const writeName = async (ex: Execution, state: State, target: Expression, value: Value): Promise<Path> => {
  const { ts } = ex.model.program
  const node = unwrapExpr(ts, target)
  if (value.kind === "throw") return path(state, value)
  if (!ts.isIdentifier(node)) return path({ ...state, uncertain: state.uncertain ?? "The assignment target is not a modeled single binding." }, value)
  const key = await bindingSlot(ex.model, state, node)
  const declaration = (await ex.model.program.symbolOf(node))?.valueDeclaration
  if (declaration && ts.isVariableDeclaration(declaration) && (declaration.parent.flags & ts.NodeFlags.Const) !== 0)
    return path(state, thrown("Cannot assign to a constant binding."))
  if (!key) return path({ ...state, uncertain: state.uncertain ?? `The assignment to ${node.text} has no resolved binding.` }, value)
  return path(slot(state, key, value), value)
}

export const bindPattern = async (ex: Execution, state: State, binding: BindingName, value: Value): Promise<Path[]> => {
  const { ts } = ex.model.program
  if (value.kind === "throw") return done(state, value)
  if (ts.isIdentifier(binding)) {
    const key = await bindingSlot(ex.model, state, binding)
    return done(key ? slot(state, key, value) : { ...state, uncertain: state.uncertain ?? `No storage slot for ${binding.text}.` }, UNDEFINED)
  }
  if (nullish(value)) return done(state, thrown("Cannot destructure a nullish value."))
  type BindingProgress = { readonly outcome: Value; readonly consumed?: ReadonlySet<string> }
  let paths = done<BindingProgress>(state, { outcome: UNDEFINED, consumed: new Set<string>() })
  for (const [index, element] of binding.elements.entries()) {
    if (!ts.isBindingElement(element)) continue
    paths = bounded(
      ex.model,
      element,
      await flatMapAsync(paths, async (prior) => {
        if (prior.value.outcome.kind === "throw") return [prior]
        const consumed = prior.value.consumed
        const save = (step: Path, keys = consumed): Path<BindingProgress> => path(step.state, { outcome: step.value, ...(keys ? { consumed: keys } : {}) })
        if (element.dotDotDotToken) {
          if (ts.isArrayBindingPattern(binding)) {
            const all = readArray(prior.state, value)
            const rest = all ? recordFromArray(prior.state, all.slice(index), element) : path(prior.state, opaque("Destructuring rest requires a modeled array."))
            return (await bindPattern(ex, rest.state, element.name!, rest.value)).map((step) => save(step))
          }
          if (!consumed) return (await bindPattern(ex, prior.state, element.name!, opaque("Destructured rest follows an unresolved computed key."))).map((step) => save(step))
          return await flatMapAsync(await spreadProps(ex, prior.state, value, element), async (item) => {
            const shape = {
              ...item.value,
              fields: new Map([...item.value.fields].filter(([name]) => !consumed.has(name))),
              absent: new Set([...(item.value.absent ?? []), ...consumed]),
            }
            const rest = allocateRecord(item.state, shape)
            return (await bindPattern(ex, rest.state, element.name!, rest.value)).map((step) => save(step))
          })
        }
        const prop = element.propertyName ?? element.name!
        const keys = ts.isArrayBindingPattern(binding)
          ? done(prior.state, String(index))
          : ts.isIdentifier(prop) || ts.isStringLiteralLike(prop) || ts.isNumericLiteral(prop)
            ? done(prior.state, prop.text)
            : ts.isComputedPropertyName(prop)
              ? await attrName(ex, prior.state, prop)
              : done(prior.state, undefined)
        return await flatMapAsync(keys, async (key) => {
          if (key.value === undefined)
            return (await bindPattern(ex, key.state, element.name!, opaque("Destructuring key is unresolved."))).map((step) => path(step.state, { outcome: step.value }))
          const keys = consumed ? new Set(consumed).add(key.value) : undefined
          return await flatMapAsync(await readMember(ex, key.state, value, key.value, element), async (read) => {
            const values = read.value.kind === "undefined" && element.initializer ? await ex.evaluate(read.state, element.initializer) : [read]
            return await flatMapAsync(values, async (item) => (await bindPattern(ex, item.state, element.name!, item.value)).map((step) => save(step, keys)))
          })
        })
      })
    )
  }
  return paths.map((progress) => path(progress.state, progress.value.outcome))
}
