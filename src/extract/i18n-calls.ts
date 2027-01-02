import { flatMapAsync } from "../lang/ts/async"
import type * as ts from "../lang/ts"
import { callI18nAdapter, callTranslation, nextIntlHas, selectorKey } from "./i18n-adapters"
import { packageBinding } from "./i18n-binding"
import { invokeClosure, invokeExternalClosure } from "./i18n-flow"
import {
  allocate,
  arrayOf,
  asStringParts,
  assume,
  cap,
  combine,
  concrete,
  disjunction,
  fork,
  hasKind,
  listOf,
  markOpen,
  opaque,
  scalar,
  strictEqual,
  type Context,
  type NativeMethod,
  type State,
  type Step,
  type Translator,
  type Value,
} from "./i18n-model"
import { propertyKey, typedInput } from "./i18n-values"

const fulfilled = (state: State, value: Value): Step[] => [{ state, value }]

const functionValue = (value: Value): boolean => hasKind(value, "closure") || hasKind(value, "translator") || hasKind(value, "native") || hasKind(value, "adapter")

const taint = (state: State, value: Value, seen: Set<number>): void => {
  if (!hasKind(value, "ref") || seen.has(value.id)) return
  seen.add(value.id)
  const data = state.heap.get(value.id)
  if (!data) return
  const reason = "object escaped to an unmodeled call"
  const fields = new Map<string, Value>()
  for (const item of data.collection?.values ?? []) taint(state, item, seen)
  for (const [key, entry] of data.fields) {
    taint(state, entry, seen)
    fields.set(key, opaque(reason, functionValue(entry)))
  }
  if (!data.frozen || data.collection) state.heap.set(value.id, { fields, open: reason })
}

export const observeEscapedCallback = async (ctx: Context, state: State, node: ts.Node, value: Value): Promise<void> => {
  if (!hasKind(value, "closure")) return
  if (ctx.depth >= 24) {
    markOpen(ctx, node, "Callback recursion exceeds the translation analysis depth.")
    return
  }
  const trial = fork(state)
  trial.provisional = true
  const after = await invokeExternalClosure(ctx, trial, value)
  const affectedCells = new Set<number>()
  const affectedObjects = new Set<number>()
  for (const outcome of after) {
    for (const [id, before] of state.cells) if (outcome.state.cells.get(id) !== before) affectedCells.add(id)
    for (const [id, before] of state.heap) if (outcome.state.heap.get(id) !== before) affectedObjects.add(id)
  }
  for (const id of affectedCells) {
    state.cells.set(id, opaque("binding can be mutated by an escaped callback", functionValue(state.cells.get(id))))
  }
  for (const id of affectedObjects) taint(state, { kind: "ref", id }, new Set())
  // Check the next invocation with its mutable input state over-approximated.
  if (affectedCells.size || affectedObjects.size) {
    const repeated = fork(state)
    repeated.provisional = true
    await invokeExternalClosure(ctx, repeated, value)
  }
}

const callCallbackArray = async (
  ctx: Context,
  state: State,
  node: ts.Node,
  method: NativeMethod,
  values: readonly Value[],
  args: readonly Value[],
  callee: string
): Promise<Step[]> => {
  const fn = args[0]
  type Iteration = { state: State; result: readonly Value[]; done?: Step }
  let variants: Iteration[] = [{ state, result: [] }]
  for (let i = 0; i < values.length; i++) {
    variants = cap(
      ctx,
      node,
      await flatMapAsync(variants, async (row): Promise<Iteration[]> => {
        if (row.done) return [row]
        const current = hasKind(method.receiver, "ref") ? row.state.heap.get(method.receiver.id) : undefined
        const item = current?.fields.get(String(i))
        if (current?.open) {
          const value = opaque("array mutated outside the modeled callback")
          return [{ ...row, done: { state: row.state, value } }]
        }
        if (!current?.fields.has(String(i)) && method.name !== "find") return [row]
        const results = await invokeValue(ctx, row.state, node, fn, [item, i, method.receiver], callee, args[1])
        return results.flatMap((result): Iteration[] => {
          if (result.thrown) return [{ ...row, state: result.state, done: result }]
          if (method.name === "map") {
            const mapped = row.result.slice()
            mapped[i] = result.value
            return [{ state: result.state, result: mapped }]
          }
          return [true, false].flatMap((truth) =>
            assume(ctx, result.state, result.value, truth, node).map((branch) => {
              if (method.name === "some" && truth) return { ...row, state: branch, done: { state: branch, value: true } }
              if (method.name === "every" && !truth) return { ...row, state: branch, done: { state: branch, value: false } }
              if (method.name === "find" && truth) return { ...row, state: branch, done: { state: branch, value: item } }
              return { state: branch, result: method.name === "filter" && truth ? [...row.result, item] : row.result }
            })
          )
        })
      })
    )
  }
  return variants.map(
    (row) =>
      row.done ?? {
        state: row.state,
        value:
          method.name === "some"
            ? false
            : method.name === "every"
              ? true
              : method.name === "find"
                ? undefined
                : arrayOf(ctx, row.state, method.name === "map" ? Object.assign(Array<Value>(values.length), row.result) : row.result),
      }
  )
}

const callStringMethod = (ctx: Context, state: State, method: NativeMethod, args: readonly Value[]): Step[] => {
  const value = concrete(state, method.receiver)
  const exact = args.map((arg) => concrete(state, arg))
  if (method.name === "concat") {
    const parts = [value, ...exact].map((arg) => asStringParts(state, arg))
    if (parts.every((part) => part !== undefined)) return fulfilled(state, combine(parts.flat()))
  }
  if (typeof value !== "string" || !exact.every(scalar) || exact.some((arg) => typeof arg === "bigint")) {
    return fulfilled(state, opaque(`nonliteral input to String.${method.name}`))
  }
  const [first, second] = exact
  if ((method.name === "padEnd" || method.name === "padStart") && Number(first) > 65_536) {
    return fulfilled(state, opaque("string padding exceeds 65,536 code units"))
  }
  try {
    switch (method.name) {
      case "at":
        return fulfilled(state, value.at(Number(first)))
      case "charAt":
        return fulfilled(state, value.charAt(Number(first)))
      case "endsWith":
        return fulfilled(state, value.endsWith(String(first), second === undefined ? undefined : Number(second)))
      case "includes":
        return fulfilled(state, value.includes(String(first), second === undefined ? undefined : Number(second)))
      case "indexOf":
        return fulfilled(state, value.indexOf(String(first), second === undefined ? undefined : Number(second)))
      case "padEnd":
        return fulfilled(state, value.padEnd(Number(first), second === undefined ? undefined : String(second)))
      case "padStart":
        return fulfilled(state, value.padStart(Number(first), second === undefined ? undefined : String(second)))
      case "replace":
        return fulfilled(state, value.replace(String(first), String(second)))
      case "slice":
        return fulfilled(state, value.slice(Number(first), second === undefined ? undefined : Number(second)))
      case "split":
        return fulfilled(state, arrayOf(ctx, state, first === undefined ? [value] : value.split(String(first), second === undefined ? undefined : Number(second))))
      case "startsWith":
        return fulfilled(state, value.startsWith(String(first), second === undefined ? undefined : Number(second)))
      case "substring":
        return fulfilled(state, value.substring(Number(first), second === undefined ? undefined : Number(second)))
      case "toLowerCase":
        return fulfilled(state, value.toLowerCase())
      case "toUpperCase":
        return fulfilled(state, value.toUpperCase())
      case "trim":
        return fulfilled(state, value.trim())
      case "trimEnd":
        return fulfilled(state, value.trimEnd())
      case "trimStart":
        return fulfilled(state, value.trimStart())
      default:
        return fulfilled(state, opaque(`unsupported String.${method.name}`))
    }
  } catch {
    return [{ state, value: opaque(`String.${method.name} throws`), thrown: true }]
  }
}

const callArrayMethod = async (ctx: Context, state: State, node: ts.Node, method: NativeMethod, args: readonly Value[], callee: string): Promise<Step[]> => {
  const values = listOf(state, method.receiver)
  if (!values) return fulfilled(state, opaque(`unknown array contents at .${method.name}`))
  const [first, second] = args.map((arg) => concrete(state, arg))
  const data = hasKind(method.receiver, "ref") ? state.heap.get(method.receiver.id) : undefined
  const sparse = Array<Value>(values.length)
  values.forEach((value, index) => {
    if (data?.fields.has(String(index))) sparse[index] = value
  })
  if (method.name === "map" || method.name === "filter" || method.name === "some" || method.name === "find" || method.name === "every") {
    return await callCallbackArray(ctx, state, node, method, values, args, callee)
  }
  if (method.name === "includes" || method.name === "indexOf") {
    if (second !== undefined || (!scalar(first) && !hasKind(first, "string"))) return fulfilled(state, opaque(`unmodeled parameters for Array.${method.name}`))
    const matches = (method.name === "includes" ? values : sparse).map((value) =>
      Number.isNaN(value) && Number.isNaN(first) && method.name === "includes" ? true : strictEqual(state, value, first)
    )
    if (method.name === "includes") return fulfilled(state, disjunction(matches))
    return fulfilled(state, matches.every((match) => typeof match === "boolean") ? matches.indexOf(true) : opaque("symbolic array index"))
  }
  if (method.name === "at" || method.name === "slice") {
    if (scalar(first) && scalar(second) && typeof first !== "bigint" && typeof second !== "bigint") {
      return fulfilled(state, method.name === "at" ? values.at(Number(first)) : arrayOf(ctx, state, sparse.slice(Number(first), second === undefined ? undefined : Number(second))))
    }
    return fulfilled(state, opaque(`unknown index at Array.${method.name}`))
  }
  if (method.name === "concat") {
    let items = sparse.slice()
    for (const arg of args) {
      const array = listOf(state, arg)
      if (!array || !hasKind(arg, "ref")) items.push(arg)
      else {
        const record = state.heap.get(arg.id)!
        const copy = Array<Value>(array.length)
        array.forEach((item, index) => {
          if (record.fields.has(String(index))) copy[index] = item
        })
        items = items.concat(copy)
      }
    }
    return fulfilled(state, arrayOf(ctx, state, items))
  }
  if (method.name === "join") {
    if (!scalar(first)) return fulfilled(state, opaque("unknown Array.join separator"))
    const separator = first === undefined ? "," : String(first)
    const parts = values.flatMap((value, index) => {
      const string = value === null || value === undefined ? [""] : asStringParts(state, value)
      return string ? [index === 0 ? "" : separator, ...string] : [undefined]
    })
    return fulfilled(state, parts.every((part) => part !== undefined) ? combine(parts) : opaque("unsupported Array.join element"))
  }
  if (hasKind(method.receiver, "ref")) {
    const data = state.heap.get(method.receiver.id)!
    if (data.frozen) return [{ state, value: opaque("mutation of a frozen array"), thrown: true }]
    let result: Value
    if (method.name === "shift") result = sparse.shift()
    else if (method.name === "pop") result = sparse.pop()
    else if (method.name === "unshift") result = sparse.unshift(...args)
    else if (method.name === "push") result = sparse.push(...args)
    else return fulfilled(state, opaque(`unmodeled array operation ${method.name}`))
    const fields = new Map([...data.fields].filter(([key]) => !/^(?:0|[1-9]\d*)$/.test(key)))
    sparse.forEach((value, index) => fields.set(String(index), value))
    state.heap.set(method.receiver.id, { ...data, fields, length: sparse.length })
    return fulfilled(state, result)
  }
  return fulfilled(state, opaque("unsupported array method receiver"))
}

const callStandard = (ctx: Context, state: State, node: ts.Node, name: string | undefined, args: readonly Value[]): Step[] | undefined => {
  const first = args[0]
  const value = concrete(state, first)
  if ((name === "require" || name === "import") && typeof value === "string") {
    const imported = packageBinding(value)
    return fulfilled(state, name === "import" ? { kind: "promise", value: imported } : imported)
  }
  if (name === "String") {
    const parts = asStringParts(state, args.length === 0 ? "" : value)
    return fulfilled(state, parts ? combine(parts) : opaque("unsupported coercion through String"))
  }
  if (name === "Number") return fulfilled(state, scalar(value) ? Number(args.length ? value : 0) : opaque("unsupported coercion through Number"))
  if (name === "Boolean") {
    const options = [true, false].flatMap((holds) => assume(ctx, state, value, holds, node).map((branch) => ({ state: branch, value: holds })))
    return cap(ctx, node, options)
  }
  if (name === "Array.isArray")
    return fulfilled(state, hasKind(value, "ref") ? state.heap.get(value.id)?.length !== undefined : scalar(value) ? false : opaque("external array identity"))
  if (name === "Number.isInteger") return fulfilled(state, scalar(value) ? Number.isInteger(value) : opaque("external numeric value"))
  if (name === "Number.isFinite") return fulfilled(state, scalar(value) ? Number.isFinite(value) : opaque("external numeric value"))
  if (name === "Promise.resolve") return fulfilled(state, hasKind(value, "promise") ? value : { kind: "promise", value })
  if (name === "Object.freeze" && hasKind(first, "ref")) {
    const data = state.heap.get(first.id)
    if (data) state.heap.set(first.id, { ...data, frozen: true })
    return fulfilled(state, first)
  }
  if (name === "Object.assign" && hasKind(first, "ref")) {
    const before = state.heap.get(first.id)
    const copies = args.slice(1).map((arg) => (hasKind(arg, "ref") ? state.heap.get(arg.id) : undefined))
    if (
      before &&
      !before.open &&
      !before.frozen &&
      !before.collection &&
      before.length === undefined &&
      copies.every((record) => record && !record.open && !record.fields.has("__proto__"))
    ) {
      const fields = new Map(before.fields)
      for (const record of copies) for (const [key, item] of record!.fields) fields.set(key, item)
      state.heap.set(first.id, { ...before, fields })
      return fulfilled(state, first)
    }
  }
  const data = hasKind(first, "ref") ? state.heap.get(first.id) : undefined
  if (data && !data.open) {
    const keys = Object.keys(Object.fromEntries(data.fields))
    if (name === "Object.keys") return fulfilled(state, arrayOf(ctx, state, keys))
    if (name === "Object.values")
      return fulfilled(
        state,
        arrayOf(
          ctx,
          state,
          keys.map((key) => data.fields.get(key))
        )
      )
    if (name === "Object.entries")
      return fulfilled(
        state,
        arrayOf(
          ctx,
          state,
          keys.map((key) => arrayOf(ctx, state, [key, data.fields.get(key)]))
        )
      )
    if (name === "Object.hasOwn") {
      const key = propertyKey(state, args[1])
      const ownKeys = data.length === undefined ? keys : [...keys, "length"]
      return fulfilled(state, key === undefined ? disjunction(ownKeys.map((candidate) => strictEqual(state, args[1], candidate))) : ownKeys.includes(key))
    }
  }
  return undefined
}

const escape = async (ctx: Context, state: State, node: ts.Node, value: Value, seen: Set<number>): Promise<void> => {
  if (hasKind(value, "ref")) {
    if (seen.has(value.id)) return
    const fields = state.heap.get(value.id)?.fields
    taint(state, value, new Set())
    seen.add(value.id)
    for (const field of fields?.values() ?? []) await escape(ctx, state, node, field, seen)
  } else if (hasKind(value, "closure")) {
    await observeEscapedCallback(ctx, state, node, value)
  } else if (hasKind(value, "translator") || (hasKind(value, "adapter") && value.name === "t")) {
    markOpen(ctx, node, "Translation function escapes to an unmodeled caller.")
  }
}

const setCompare = (state: State, left: Value, right: Value): Value =>
  typeof left === "number" && typeof right === "number" && Number.isNaN(left) && Number.isNaN(right) ? true : strictEqual(state, left, right)

const callSet = (ctx: Context, state: State, node: ts.Node, method: NativeMethod, args: readonly Value[]): Step[] => {
  const receiver = method.receiver
  if (!hasKind(receiver, "ref")) return fulfilled(state, opaque("unknown Set receiver"))
  const record = state.heap.get(receiver.id)!
  const items = record.collection?.values
  if (!items) return fulfilled(state, opaque("unknown Set contents"))
  const value = args[0]
  const match = disjunction(items.map((item) => setCompare(state, item, value)))
  if (method.name === "has") return fulfilled(state, match)
  if (method.name === "clear") {
    state.heap.set(receiver.id, { ...record, collection: { kind: "set", values: [] } })
    return fulfilled(state, undefined)
  }
  return [true, false].flatMap((hit) =>
    assume(ctx, state, match, hit, node).map((branch) => {
      if (method.name === "add" && !hit) branch.heap.set(receiver.id, { ...record, collection: { kind: "set", values: [...items, value] } })
      if (method.name === "delete" && hit) {
        const index = items.findIndex((item) => setCompare(branch, item, value) === true)
        if (index < 0) branch.heap.set(receiver.id, { ...record, open: "Set deletion has an unmodeled element identity" })
        else branch.heap.set(receiver.id, { ...record, collection: { kind: "set", values: items.filter((_, i) => i !== index) } })
      }
      return { state: branch, value: method.name === "add" ? receiver : hit }
    })
  )
}

export const constructValue = async (ctx: Context, state: State, node: ts.Node, callee: Value, args: readonly Value[]): Promise<Value> => {
  if (hasKind(callee, "adapter") && callee.packageName === "standard" && callee.name === "Set") {
    const input = concrete(state, args[0])
    const items = input === undefined || input === null ? [] : typeof input === "string" ? [...input] : listOf(state, input)
    if (items?.every((item) => scalar(item) || hasKind(item, "ref") || hasKind(item, "closure"))) {
      const set = allocate(ctx, state, new Map())
      state.heap.set(set.id, { fields: new Map(), collection: { kind: "set", values: [...new Set(items)] } })
      return set
    }
    return opaque("Set constructor iterable is outside the finite language")
  }
  for (const arg of args) await observeEscapedCallback(ctx, state, node, arg)
  return opaque("opaque constructor result")
}

const invokeTranslation = async (ctx: Context, state: State, node: ts.Node, translator: Translator, args: readonly Value[], callee: string): Promise<Step[]> => {
  const finish = async (path: State, keys: Value): Promise<Step[]> => fulfilled(path, await callTranslation(ctx, path, node, translator, [keys, ...args.slice(1)], callee))
  if (translator.api !== "i18next") return await finish(state, args[0])
  const array = listOf(state, args[0])
  const candidates = array ?? [args[0]]
  if (!candidates.some((candidate) => hasKind(candidate, "closure"))) return await finish(state, args[0])
  let paths: { state: State; keys: Value[] }[] = [{ state, keys: [] }]
  const exceptions: Step[] = []
  for (const key of candidates) {
    paths = cap(
      ctx,
      node,
      await flatMapAsync(paths, async (row) => {
        if (!hasKind(key, "closure")) return [{ ...row, keys: [...row.keys, key] }]
        const id = ctx.execution.nextId++
        row.state.selectors.set(id, { version: 0, segments: [] })
        return await flatMapAsync(await invokeClosure(ctx, row.state, node, key, [{ kind: "selector", id, version: 0 }]), async (selected) => {
          if (selected.thrown) {
            exceptions.push(selected)
            return []
          }
          const model = await selectorKey(ctx, selected.state, translator, selected.value, args)
          selected.state.selectors.delete(id)
          return [{ state: selected.state, keys: [...row.keys, model] }]
        })
      })
    )
  }
  return [...exceptions, ...(await flatMapAsync(paths, async (row) => await finish(row.state, array ? arrayOf(ctx, row.state, row.keys) : row.keys[0])))]
}

export const invokeValue = async (ctx: Context, state: State, node: ts.Node, value: Value, args: readonly Value[], callee: string, receiver?: Value): Promise<Step[]> => {
  if (hasKind(value, "closure")) return await invokeClosure(ctx, state, node, value, args, receiver)
  if (hasKind(value, "translator")) return await invokeTranslation(ctx, state, node, value, args, callee)
  if (hasKind(value, "native")) {
    if (value.name === "has" && hasKind(value.receiver, "translator")) return fulfilled(state, nextIntlHas(state, value.receiver, args[0]))
    if (hasKind(value.receiver, "ref") && state.heap.get(value.receiver.id)?.collection?.kind === "set") return callSet(ctx, state, node, value, args)
    return hasKind(value.receiver, "ref") ? await callArrayMethod(ctx, state, node, value, args, callee) : callStringMethod(ctx, state, value, args)
  }
  if (hasKind(value, "adapter")) {
    if (value.packageName === "standard") {
      const result = callStandard(ctx, state, node, value.name, args)
      if (result) return result
    } else if (value.packageName === "react") {
      const name = value.name
      const callback = args[0]
      if (name === "useMemo" && hasKind(callback, "closure")) return await invokeClosure(ctx, state, node, callback, [])
      if (name === "useCallback") return fulfilled(state, callback)
      if (name === "useEffect" || name === "useLayoutEffect") {
        await observeEscapedCallback(ctx, state, node, callback)
        return fulfilled(state, undefined)
      }
      if (name === "useRef") return fulfilled(state, allocate(ctx, state, new Map([["current", opaque("React mutable ref value across renders")]])))
      if (name === "useState") {
        const { ts: api, checker } = ctx.execution.program
        const type = api.isCallExpression(node) ? node.typeArguments?.[0] : undefined
        if (!type) return fulfilled(state, arrayOf(ctx, state, [opaque("React state may change across renders"), opaque("React state setter")]))
        state.provisional = true
        return (await typedInput(ctx, state, node, `state@${node.getStart()}`, await checker.getTypeAtLocation(type))).map((row) => ({
          state: row.state,
          value: arrayOf(ctx, row.state, [row.value, opaque("React state setter")]),
        }))
      }
    } else {
      const result = await callI18nAdapter(ctx, state, node, value, args, callee)
      if (!(typeof result === "object" && result !== null && result.kind === "unhandled")) return fulfilled(state, result)
    }
  }
  if (hasKind(value, "opaque") && value.translation) markOpen(ctx, node, `Cannot resolve translation callee "${callee}": ${value.reason}.`, callee)
  if (scalar(value)) return [{ state, value: opaque("call target is not callable"), thrown: true }]
  const seen = new Set<number>()
  for (const arg of args) await escape(ctx, state, node, arg, seen)
  await escape(ctx, state, node, receiver, seen)
  const result = opaque(`return value of ${callee} is outside the modeled language`)
  if (!ctx.catchUnknown) return fulfilled(state, result)
  const thrown = fork(state)
  thrown.provisional = true
  return [
    { state, value: result },
    { state: thrown, value: opaque(`${callee} may throw`), thrown: true },
  ]
}
