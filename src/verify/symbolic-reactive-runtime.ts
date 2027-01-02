import { mapAsync } from "../lang/ts/async"
import type { Atom, ReactiveFunction, ReactiveObject, ReactiveProgram, ReactiveStatement, ReactiveValue, Term } from "./symbolic-reactive-program"
import { binary, intrinsic, unary } from "./symbolic-reactive-primitives"

interface ReadEvent {
  readonly kind: "read"
  readonly id: string
  readonly tracked: boolean
  readonly value: ReactiveValue
}
interface WriteEvent {
  readonly kind: "write"
  readonly id: string
  readonly previous: ReactiveValue
  readonly value: ReactiveValue
  readonly changed: boolean
}
export type ReactiveEvent = ReadEvent | WriteEvent | { readonly kind: "await" | "begin-batch" | "end-batch" }

export class OpaqueReactiveExecution extends Error {}
class ReactiveThrow {
  constructor(readonly value: ReactiveValue) {}
}

export interface ReactiveRuntime {
  readonly values: Map<string, ReactiveValue>
  properties?: {
    readonly read: (object: ReactiveObject, key: string) => void
    readonly write: (object: ReactiveObject, key: string, value: ReactiveValue) => void
    readonly absent: (term: Term) => Promise<boolean>
  }
  deferredRequest?: (name: string, args: readonly ReactiveValue[]) => Promise<ReactiveValue>
  externalLimit?: (value: number, limit: ReactiveObject) => boolean
  readonly externals: ReadonlyMap<string, ReactiveValue>
  readonly events: ReactiveEvent[]
  readonly cells: ReactiveProgram["cells"]
  readonly derived: ReactiveProgram["derived"]
  readonly derivedValues: Map<string, ReactiveValue>
  readonly shared: Map<string, ReactiveValue>
  readonly evaluating: Set<string>
  nextIdentity: number
  tracking: boolean
  fuel: number
}

interface Frame {
  readonly locals: Map<string, ReactiveValue>
  readonly parent?: Frame
}

export const isReactiveObject = (val: ReactiveValue): val is ReactiveObject => typeof val === "object" && val !== null
const primitive = (v: ReactiveValue): Atom => {
  if (isReactiveObject(v)) throw new OpaqueReactiveExecution("Object-to-primitive conversion may execute user code")
  return v
}
const realSame = (a: ReactiveValue, b: ReactiveValue): boolean => Object.is(a, b)
export const equalReactiveValue = (a: ReactiveValue, b: ReactiveValue, mode: "strict" | "object-is" | "always"): boolean =>
  mode === "strict" ? a === b : mode === "object-is" && realSame(a, b)

const consume = (ctx: ReactiveRuntime): void => {
  if (--ctx.fuel < 0) throw new OpaqueReactiveExecution("Reactive callback exceeded its expression budget")
}

export const reactiveRuntime = (program: ReactiveProgram, externals: ReadonlyMap<string, ReactiveValue> = new Map()): ReactiveRuntime => ({
  values: new Map(),
  externals,
  events: [],
  cells: program.cells,
  derived: program.derived,
  derivedValues: new Map(),
  shared: new Map(),
  evaluating: new Set(),
  nextIdentity: 0,
  tracking: true,
  fuel: 25_000,
})

const localScope = (id: string, frame: Frame): Frame | undefined => {
  for (let current: Frame | undefined = frame; current; current = current.parent) if (current.locals.has(id)) return current
  return undefined
}

const readSlot = (id: string, frame: Frame, ctx: ReactiveRuntime): ReactiveValue => {
  const scope = localScope(id, frame)
  if (scope) return scope.locals.get(id)
  if (ctx.externals.has(id)) return ctx.externals.get(id)
  throw new OpaqueReactiveExecution("Read from a symbolic external or unbound variable")
}

export const makeRecord = (ctx: ReactiveRuntime, fields: ReadonlyMap<string, ReactiveValue>, array: boolean): ReactiveObject => ({
  identity: ctx.nextIdentity++,
  fields,
  array,
})

const signal = (id: string, ctx: ReactiveRuntime): ReactiveValue => {
  if (!ctx.values.has(id)) throw new OpaqueReactiveExecution("Read before establishment of a modeled reactive cell")
  const v = ctx.values.get(id)
  ctx.events.push({ kind: "read", id, tracked: ctx.tracking, value: v })
  return v
}

const assign = (id: string, cell: boolean, value: ReactiveValue, ctx: ReactiveRuntime, frame: Frame): ReactiveValue => {
  if (cell) {
    const storage = ctx.cells.get(id)
    if (!storage || !ctx.values.has(id)) throw new OpaqueReactiveExecution("Write to an uninitialized reactive cell")
    const previous = ctx.values.get(id)
    const changed = !equalReactiveValue(value, previous, storage.mode)
    ctx.events.push({ kind: "write", id, previous, value, changed })
    if (changed) ctx.values.set(id, value)
  } else {
    const scope = localScope(id, frame)
    if (!scope) throw new OpaqueReactiveExecution("Mutation of unbound or shared storage")
    scope.locals.set(id, value)
  }
  return value
}

const evaluateBinary = async (term: Extract<Term, { kind: "binary" }>, ctx: ReactiveRuntime, frame: Frame): Promise<ReactiveValue> => {
  const a = await evaluate(term.left, ctx, frame)
  if (term.op === "&&") return a ? await evaluate(term.right, ctx, frame) : a
  if (term.op === "||") return a ? a : await evaluate(term.right, ctx, frame)
  if (term.op === "??") return a ?? (await evaluate(term.right, ctx, frame))
  const b = await evaluate(term.right, ctx, frame)
  if (term.op === ",") return b
  if (term.op === "<" && typeof a === "number" && isReactiveObject(b) && ctx.externalLimit) return ctx.externalLimit(a, b)
  if (term.op === "===" || term.op === "!==") return term.op === "===" ? a === b : a !== b
  if ((term.op === "==" || term.op === "!=") && isReactiveObject(a) && isReactiveObject(b)) return term.op === "==" ? a === b : a !== b
  return binary(term.op, primitive(a), primitive(b))
}

const OBJECT_PROTOTYPE: ReactiveObject = { identity: -1, fields: new Map(), array: false }
const ARRAY_PROTOTYPE: ReactiveObject = { identity: -2, fields: new Map(), array: false }
const STRING_PROTOTYPE: ReactiveObject = { identity: -3, fields: new Map(), array: false }
const NUMBER_PROTOTYPE: ReactiveObject = { identity: -4, fields: new Map(), array: false }
const BOOLEAN_PROTOTYPE: ReactiveObject = { identity: -5, fields: new Map(), array: false }

const record = async (term: Extract<Term, { kind: "record" }>, ctx: ReactiveRuntime, frame: Frame): Promise<ReactiveValue> => {
  const fields = new Map<string, ReactiveValue>()
  let length = 0
  for (const field of term.fields) {
    if (field.hole && term.array) {
      length++
      continue
    }
    const value = await evaluate(field.value, ctx, frame)
    if (!field.spread) fields.set(term.array ? String(length++) : field.key, value)
    else if (isReactiveObject(value)) {
      if (term.array && !value.array) throw new OpaqueReactiveExecution("Spread of a value with unknown iterator")
      for (const [key, item] of value.fields) {
        if (!value.array || key !== "length") fields.set(term.array ? String(length++) : key, item)
      }
    } else if (term.array && typeof value === "string") {
      for (const item of value) fields.set(String(length++), item)
    } else if (term.array) throw new OpaqueReactiveExecution("Spread of a non-iterable value")
    else if (typeof value === "string") for (let i = 0; i < value.length; i++) fields.set(String(i), value[i])
  }
  if (term.array) fields.set("length", length)
  return makeRecord(ctx, fields, term.array)
}

export const evaluate = async (term: Term, ctx: ReactiveRuntime, frame: Frame = { locals: new Map() }): Promise<ReactiveValue> => {
  consume(ctx)
  switch (term.kind) {
    case "literal":
      return term.value
    case "slot":
      return readSlot(term.id, frame, ctx)
    case "shared":
      if (ctx.deferredRequest && ctx.shared.has(term.id)) return ctx.shared.get(term.id)
      throw new OpaqueReactiveExecution("Read of shared mutable state across callbacks")
    case "signal":
      return signal(term.id, ctx)
    case "derive": {
      if (ctx.derivedValues.has(term.id)) {
        const v = ctx.derivedValues.get(term.id)
        ctx.events.push({ kind: "read", id: term.id, tracked: ctx.tracking, value: v })
        return v
      }
      const fn = ctx.derived.get(term.id)
      if (!fn || ctx.evaluating.has(term.id)) throw new OpaqueReactiveExecution("Recursive or inaccessible derivation")
      ctx.evaluating.add(term.id)
      try {
        return await executeReactiveFunction(ctx, fn, [])
      } finally {
        ctx.evaluating.delete(term.id)
      }
    }
    case "unary": {
      const value = await evaluate(term.value, ctx, frame)
      if (term.op === "!") return !value
      if (term.op === "typeof") return typeof value
      if (term.op === "void") return undefined
      return unary(term.op, primitive(value))
    }
    case "binary":
      return await evaluateBinary(term, ctx, frame)
    case "choose":
      return await evaluate((await evaluate(term.test, ctx, frame)) ? term.yes : term.no, ctx, frame)
    case "assign":
      if (term.shared && ctx.deferredRequest && ctx.shared.has(term.id)) {
        const v = await evaluate(term.value, ctx, frame)
        ctx.shared.set(term.id, v)
        return v
      }
      if (term.shared) throw new OpaqueReactiveExecution("Write of shared mutable state across callbacks")
      return assign(term.id, term.signal, await evaluate(term.value, ctx, frame), ctx, frame)
    case "increment": {
      if (term.shared && ctx.deferredRequest && ctx.shared.has(term.id)) {
        const previous = Number(primitive(ctx.shared.get(term.id)))
        const updated = previous + term.delta
        ctx.shared.set(term.id, updated)
        return term.prefix ? updated : previous
      }
      if (term.shared) throw new OpaqueReactiveExecution("Increment of shared mutable state across callbacks")
      const old = Number(primitive(term.signal ? signal(term.id, ctx) : readSlot(term.id, frame, ctx)))
      const result = assign(term.id, term.signal, old + term.delta, ctx, frame)
      return term.prefix ? result : old
    }
    case "invoke":
      throw new OpaqueReactiveExecution("Indirect call cannot run in the flush model")
    case "closure":
      throw new OpaqueReactiveExecution("Function value escapes synchronous reactive execution")
    case "operation": {
      if (term.operation === "external-await") {
        if (!ctx.deferredRequest) throw new OpaqueReactiveExecution("External request has no modeled result")
        return await ctx.deferredRequest(term.name, await mapAsync(term.args, async (arg) => await evaluate(arg, ctx, frame)))
      }
      if (term.operation === "either") {
        const value = (await mapAsync(term.args, async (arg) => await evaluate(arg, ctx, frame)))[0]
        if (term.name === "Either.isLeft" || term.name === "Either.isRight") {
          if (!isReactiveObject(value)) throw new OpaqueReactiveExecution("Unknown Either argument")
          return value.fields.get("_tag") === (term.name === "Either.isLeft" ? "Left" : "Right")
        }
        const left = term.name === "Either.left"
        return makeRecord(
          ctx,
          new Map<string, ReactiveValue>([
            ["_tag", left ? "Left" : "Right"],
            [left ? "left" : "right", value],
          ]),
          false
        )
      }
      if (term.operation === "batch") {
        const cb = term.args[0]
        if (cb?.kind !== "closure") throw new OpaqueReactiveExecution("Batch callback did not resolve")
        ctx.events.push({ kind: "begin-batch" })
        try {
          return await executeReactiveFunction(ctx, cb.fn, [], frame)
        } finally {
          ctx.events.push({ kind: "end-batch" })
        }
      }
      if (term.operation === "prototype") {
        return term.name === "Array" ? ARRAY_PROTOTYPE : OBJECT_PROTOTYPE
      }
      if (term.operation === "array-map" || term.operation === "array-reduce") {
        const isMap = term.operation === "array-map"
        if (term.args.length > (isMap ? 2 : 3)) throw new OpaqueReactiveExecution("Array method with extra arguments is not modeled")
        const receiver = await evaluate(term.args[0]!, ctx, frame)
        const cb = term.args[1]
        if (!isReactiveObject(receiver) || !receiver.array) throw new OpaqueReactiveExecution(`Receiver of .${term.name} is not a modeled array`)
        if (cb?.kind !== "closure") throw new OpaqueReactiveExecution(`Array .${term.name} callback is not resolved`)
        const length = Number(receiver.fields.get("length"))
        if (!Number.isSafeInteger(length) || length < 0 || length > 64) throw new OpaqueReactiveExecution(`Array .${term.name} length exceeds bound`)
        const hasInit = !isMap && term.args.length >= 3
        if (!isMap && !hasInit && length === 0) throw new ReactiveThrow("TypeError: Reduce of empty array with no initial value")
        let acc: ReactiveValue = hasInit ? await evaluate(term.args[2]!, ctx, frame) : receiver.fields.get("0")
        const out = new Map<string, ReactiveValue>()
        for (let i = !isMap && !hasInit ? 1 : 0; i < length; i++) {
          const key = String(i)
          if (!receiver.fields.has(key)) continue
          const elem = receiver.fields.get(key)
          const callArgs = isMap ? [elem, i, receiver] : [acc, elem, i, receiver]
          const res = await executeReactiveFunction(ctx, cb.fn, callArgs, frame)
          if (isMap) out.set(key, res)
          else acc = res
        }
        if (!isMap) return acc
        out.set("length", length)
        return makeRecord(ctx, out, true)
      }
      for (const arg of term.args) if (arg.kind !== "closure") await evaluate(arg, ctx, frame)
      if (term.operation === "rxjs") throw new OpaqueReactiveExecution("RxJS scheduling lies outside a synchronous signal flush")
      if (term.operation === "defer" || term.operation === "fetch" || term.operation === "controller" || term.operation === "response-text" || term.operation === "abort") {
        throw new OpaqueReactiveExecution(`Async operation ${term.name} can suspend this flush`)
      }
      return undefined
    }
    case "mutate":
      if (ctx.properties && term.op === "=" && term.args.length === 2) {
        const object = await evaluate(term.receiver, ctx, frame)
        const key = String(primitive(await evaluate(term.args[0]!, ctx, frame)))
        const value = await evaluate(term.args[1]!, ctx, frame)
        if (!isReactiveObject(object)) throw new OpaqueReactiveExecution("Non-object receiver in property replay")
        ctx.properties.write(object, key, value)
        return value
      }
      if (ctx.deferredRequest && term.op === "push-spread") {
        const dst = await evaluate(term.receiver, ctx, frame)
        const src = await evaluate(term.args[0]!, ctx, frame)
        if (isReactiveObject(dst) && dst.array && dst.fields instanceof Map && isReactiveObject(src) && src.array) {
          let length = Number(dst.fields.get("length"))
          const added = Number(src.fields.get("length"))
          if (Number.isSafeInteger(added) && added >= 0 && length + added < 10000) {
            for (let i = 0; i < added; i++) dst.fields.set(String(length++), src.fields.get(String(i)))
            dst.fields.set("length", length)
            return length
          }
        }
      }
      throw new OpaqueReactiveExecution("Heap mutation can affect reactive tracking outside the primitive cell model")
    case "record":
      return await record(term, ctx, frame)
    case "property": {
      const base = await evaluate(term.object, ctx, frame)
      if (term.optional && base == null) return undefined
      const key = String(primitive(await evaluate(term.key, ctx, frame)))
      if (isReactiveObject(base) && base.fields.has(key)) {
        ctx.properties?.read(base, key)
        return base.fields.get(key)
      }
      if (typeof base === "string" && key === "length") return base.length
      // The runtime prototype could be observable through a missing own property.
      throw new OpaqueReactiveExecution(`Property ${key} is not a known own property`)
    }
    case "call":
      return await executeReactiveFunction(ctx, term.fn, await mapAsync(term.args, async (arg) => await evaluate(arg, ctx, frame)), frame)
    case "intrinsic": {
      const args = await mapAsync(term.args, async (arg) => await evaluate(arg, ctx, frame))
      if (term.name === "encodeURIComponent") {
        const value = primitive(args[0])
        try {
          return encodeURIComponent(String(value))
        } catch {
          throw new OpaqueReactiveExecution("Malformed UTF-16 caused encodeURIComponent to throw")
        }
      }
      if (term.name === "Object.is") return Object.is(args[0], args[1])
      if (term.name === "Array.isArray") return isReactiveObject(args[0]) && args[0].array
      if (term.name === "Object.getPrototypeOf") {
        const val = args[0]
        if (val == null) throw new ReactiveThrow("TypeError: Cannot convert undefined or null to object")
        if (isReactiveObject(val)) return val.array ? ARRAY_PROTOTYPE : OBJECT_PROTOTYPE
        if (typeof val === "string") return STRING_PROTOTYPE
        if (typeof val === "number") return NUMBER_PROTOTYPE
        if (typeof val === "boolean") return BOOLEAN_PROTOTYPE
        throw new OpaqueReactiveExecution("Unsupported Object.getPrototypeOf operand")
      }
      if (term.name === "Boolean") return Boolean(args[0])
      if (term.name === "Number.isNaN") return typeof args[0] === "number" && Number.isNaN(args[0])
      if (term.name === "Number.isFinite") return typeof args[0] === "number" && Number.isFinite(args[0])
      return intrinsic(term.name, args.map(primitive))
    }
    case "untrack": {
      const previous = ctx.tracking
      ctx.tracking = false
      try {
        return await evaluate(term.value, ctx, frame)
      } finally {
        ctx.tracking = previous
      }
    }
    case "await": {
      const v = await evaluate(term.value, ctx, frame)
      ctx.events.push({ kind: "await" })
      ctx.tracking = false
      return v
    }
    case "opaque": {
      if (await ctx.properties?.absent(term)) return undefined
      for (const arg of term.args ?? []) await evaluate(arg, ctx, frame)
      throw new OpaqueReactiveExecution(term.reason)
    }
  }
}

interface Returned {
  readonly value: ReactiveValue
  readonly exitLoop?: true
}
const executeBlock = async (body: readonly ReactiveStatement[], ctx: ReactiveRuntime, frame: Frame): Promise<Returned | undefined> => {
  for (const s of body) {
    if (s.kind === "break") return { value: undefined, exitLoop: true }
    if (s.kind === "if") {
      const val = await executeBlock((await evaluate(s.test, ctx, frame)) ? s.yes : s.no, ctx, frame)
      if (val) return val
    } else if (s.kind === "loop") {
      while (await evaluate(s.test, ctx, frame)) {
        const val = (await executeBlock(s.body, ctx, frame)) ?? (await executeBlock(s.after, ctx, frame))
        if (val?.exitLoop) break
        if (val !== undefined) return val
      }
    } else if (s.kind === "try") {
      let pending: Returned | undefined
      let failure: { error: unknown } | undefined
      try {
        pending = await executeBlock(s.body, ctx, frame)
      } catch (error) {
        if (!(error instanceof ReactiveThrow) || s.catchBody === undefined) failure = { error }
        else {
          if (s.catchId !== undefined) frame.locals.set(s.catchId, error.value)
          try {
            pending = await executeBlock(s.catchBody, ctx, frame)
          } catch (failureInCatch) {
            failure = { error: failureInCatch }
          }
        }
      }
      if (failure?.error instanceof OpaqueReactiveExecution) throw failure.error
      if (s.finallyBody !== undefined) {
        const final = await executeBlock(s.finallyBody, ctx, frame)
        if (final !== undefined) return final
      }
      if (failure !== undefined) throw failure.error
      if (pending !== undefined) return pending
    } else {
      const v = await evaluate(s.value, ctx, frame)
      if (s.kind === "local") frame.locals.set(s.id, v)
      if (s.kind === "throw") throw new ReactiveThrow(v)
      if (s.kind === "return") return { value: v }
    }
  }
  return undefined
}

export const executeReactiveFunction = async (ctx: ReactiveRuntime, fn: ReactiveFunction, args: readonly ReactiveValue[], parent?: Frame): Promise<ReactiveValue> => {
  const frame: Frame = { locals: new Map(fn.params.map((id, i) => [id, args[i]])), ...(parent !== undefined ? { parent } : {}) }
  return (await executeBlock(fn.body, ctx, frame))?.value
}

export const isReactiveThrow = (error: unknown): boolean => error instanceof ReactiveThrow
