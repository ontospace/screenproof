import { applyRxOperation } from "./symbolic-reactive-rx"
import type { Flow, Operation, PathModel, PathState } from "./symbolic-reactive-path-state"
import { copyPath, symbol, unresolved } from "./symbolic-reactive-path-state"
import { constantValue, pathValue, unknown, type PathFrame, type PathValue } from "./symbolic-reactive-path-values"

type Invoke = (state: PathState, fn: import("./symbolic-reactive-program").ReactiveFunction, args: readonly PathValue[], parent?: PathFrame) => readonly Flow[]
const done = (state: PathState, value: PathValue = pathValue(undefined)): readonly Flow[] => [{ value, state }]

export const reactivePathProperty = (m: PathModel, base: PathValue, key: PathValue, state: PathState): PathValue => {
  const p = constantValue(key)
  if (p === undefined) return unknown("Computed access to a symbolic property")
  const name = String(p.value)
  if (base.kind === "unknown" && base.jsonRoot !== undefined) {
    // Each combination of truth values of distinct top-level fields has
    // a concrete JSON object representative. Do not assume Boolean types.
    const test = symbol(m, `json:${base.jsonRoot}:${name}`, "Bool", `JSON.${name} is truthy`)
    if (test.kind === "scalar") return { kind: "unknown", reason: "JSON field value beyond truthiness", truthTest: test.term }
  }
  if (base.kind === "record") return (state.heap.get(base.id) ?? base.fields).get(name) ?? pathValue(undefined)
  if (base.kind === "controller" && name === "signal") return { kind: "signal", id: base.id }
  if (base.kind === "signal" && name === "aborted") return pathValue(state.aborted.has(base.id))
  if (base.kind === "response") {
    if (name === "status") return symbol(m, `status:${base.id}`, "Float64", "response.status")
    if (name === "ok") return symbol(m, `ok:${base.id}`, "Bool", "response.ok")
  }
  const literal = constantValue(base)
  if (typeof literal?.value === "string" && name === "length") return pathValue(literal.value.length)
  if (base.kind === "unknown" && base.valueId !== undefined) {
    return { kind: "unknown", valueId: `${base.valueId}.${name}`, reason: `Unmodeled property "${name}"` }
  }
  return unknown(`Unmodeled property "${name}"`)
}

const listenerOperation = (m: PathModel, op: Operation, args: readonly PathValue[], state: PathState): readonly Flow[] => {
  const [target, event, handler, options] = args
  const name = event !== undefined ? constantValue(event)?.value : undefined
  if (target?.kind !== "event-target" || typeof name !== "string" || handler?.kind !== "closure") {
    return [unresolved(state, "Event listener target, event name, or callback identity is unresolved")]
  }
  const captureFlag = options?.kind === "record" ? options.fields.get("capture") : options
  const capture = captureFlag !== undefined ? constantValue(captureFlag) : { value: false }
  if (capture === undefined) return [unresolved(state, "Event listener capture option is symbolic")]
  const key = JSON.stringify([target.id, name, handler.token, Boolean(capture.value)])
  const live = state.listeners.get(key)
  if (op.operation === "unlisten") {
    if (live !== undefined) state.live.delete(live.id)
    state.listeners.delete(key)
  } else if (live === undefined) {
    const signal = options?.kind === "record" ? options.fields.get("signal") : undefined
    if (signal !== undefined && signal.kind !== "signal") return [unresolved(state, "Event listener AbortSignal is unresolved")]
    if (signal === undefined || !state.aborted.has(signal.id)) {
      const id = m.nextId++
      state.listeners.set(key, { id, ...(signal !== undefined ? { controller: signal.id } : {}) })
      state.live.set(id, `listener:${name}`)
      state.events.push({ kind: "acquire", target: name, value: { kind: "resource", id, name: "event-listener" } })
    }
  }
  return done(state)
}

const eitherOperation = (m: PathModel, op: Operation, first: PathValue, state: PathState): readonly Flow[] => {
  if (op.name === "Either.left" || op.name === "Either.right") {
    const left = op.name === "Either.left"
    const fields = new Map<string, PathValue>([
      ["_tag", pathValue(left ? "Left" : "Right")],
      [left ? "left" : "right", first],
    ])
    return done(state, { kind: "record", id: m.nextId++, array: false, fields })
  }
  if (first.kind === "literal" && first.value == null) return [{ state, value: unknown("TypeError"), completion: "throw" }]
  if (first.kind === "unknown") return [unresolved(state, "Unknown Either argument")]
  if (first.kind === "record") {
    const tag = (state.heap.get(first.id) ?? first.fields).get("_tag") ?? pathValue(undefined)
    const c = constantValue(tag)
    if (c === undefined) return [unresolved(state, "Unresolved Either _tag field")]
    return done(state, pathValue(c.value === (op.name === "Either.isLeft" ? "Left" : "Right")))
  }
  return done(state, pathValue(false))
}

const promiseAllOperation = (m: PathModel, first: PathValue, state: PathState): readonly Flow[] => {
  if (first.kind !== "record" || !first.array) {
    if (m.allowOpaqueAwait) {
      state.unknown.push("Promise.all argument is not a known array")
      return done(state, unknown("Promise.all result"))
    }
    return [unresolved(state, "Promise.all argument is not a known array")]
  }
  const src = state.heap.get(first.id) ?? first.fields
  const lenVal = constantValue(src.get("length") ?? pathValue(0))
  if (typeof lenVal?.value !== "number" || !Number.isSafeInteger(lenVal.value) || lenVal.value < 0 || lenVal.value > 64) {
    return [unresolved(state, "Promise.all length is symbolic or exceeds bound")]
  }
  const fields = new Map<string, PathValue>()
  let canReject = false
  for (let i = 0; i < lenVal.value; i++) {
    const item = src.get(String(i)) ?? pathValue(undefined)
    if (item.kind === "promise") {
      if (item.rejected) return done(state, item)
      if (item.controller !== undefined && state.aborted.has(item.controller)) {
        return done(state, { kind: "promise", rejected: true, value: unknown("AbortError") })
      }
      if (item.controller !== undefined || item.value.kind === "response") canReject = true
      fields.set(String(i), item.value)
    } else {
      fields.set(String(i), item)
    }
  }
  fields.set("length", pathValue(lenVal.value))
  const resolved = done(state, { kind: "promise", value: { kind: "record", id: m.nextId++, array: true, fields } })
  if (!canReject) return resolved
  return [...resolved, ...done(copyPath(state), { kind: "promise", rejected: true, value: unknown("Promise.all rejected") })]
}

const arrayIterOperation = (m: PathModel, op: Operation, args: readonly PathValue[], state: PathState, invoke: Invoke): readonly Flow[] => {
  const isMap = op.operation === "array-map"
  const [receiver, cb, init] = args
  if (args.length > (isMap ? 2 : 3)) return [unresolved(state, "Array method with extra arguments is not modeled")]
  if (cb?.kind !== "closure") return [unresolved(state, `Array .${op.name} callback is not resolved`)]
  const hasInit = !isMap && args.length >= 3
  const symbolicBranches = (st: PathState): readonly Flow[] => {
    const empty: readonly Flow[] = isMap
      ? done(copyPath(st), { kind: "record", id: m.nextId++, array: true, fields: new Map([["length", pathValue(0)]]) })
      : hasInit
        ? done(copyPath(st), init!)
        : [{ state: copyPath(st), value: unknown("TypeError"), completion: "throw" }]
    const nonEmptyElem: PathValue = { kind: "unknown", valueId: `elem:${m.nextId++}`, reason: `Symbolic array element for .${op.name}` }
    const callArgs: readonly PathValue[] = isMap
      ? [nonEmptyElem, unknown("Symbolic array index"), receiver!]
      : [hasInit ? init! : unknown("Symbolic initial accumulator"), nonEmptyElem, unknown("Symbolic array index"), receiver!]
    const nonEmpty = invoke(copyPath(st), cb.fn, callArgs, cb.frame).map((r) =>
      r.completion !== undefined ? r : { state: r.state, value: unknown(`Array .${op.name} result over symbolic-length array`) }
    )
    return [...empty, ...nonEmpty]
  }
  if (receiver?.kind === "unknown") return symbolicBranches(state)
  if (receiver?.kind !== "record" || !receiver.array) return [unresolved(state, `Receiver of .${op.name} is not an array`)]
  if (receiver.mutableLength) return symbolicBranches(state)
  const fields = state.heap.get(receiver.id) ?? receiver.fields
  const lenVal = constantValue(fields.get("length") ?? pathValue(0))
  if (typeof lenVal?.value !== "number" || !Number.isSafeInteger(lenVal.value) || lenVal.value < 0 || lenVal.value > 64) {
    return symbolicBranches(state)
  }
  const length = lenVal.value
  if (!isMap && !hasInit && length === 0) return [{ state, value: unknown("TypeError: Reduce of empty array with no initial value"), completion: "throw" }]
  let flows: readonly Flow[] = [{ state, value: hasInit ? init! : pathValue(undefined) }]
  const start = !isMap && !hasInit ? 1 : 0
  if (!isMap && !hasInit) flows = [{ state, value: fields.get("0") ?? pathValue(undefined) }]
  const results = new Map<string, PathValue>()
  const step = (index: number, cur: Flow, acc: PathValue, out: ReadonlyMap<string, PathValue>): readonly Flow[] => {
    if (cur.completion !== undefined) return [cur]
    if (index >= length) {
      if (!isMap) return done(cur.state, acc)
      const mapped = new Map(out)
      mapped.set("length", pathValue(length))
      return done(cur.state, { kind: "record", id: m.nextId++, array: true, fields: mapped })
    }
    const key = String(index)
    if (!fields.has(key)) return step(index + 1, cur, acc, out)
    const elem = fields.get(key)!
    const callArgs: readonly PathValue[] = isMap ? [elem, pathValue(index), receiver] : [acc, elem, pathValue(index), receiver]
    return invoke(cur.state, cb.fn, callArgs, cb.frame).flatMap((r) => {
      if (r.completion !== undefined) return [r]
      if (isMap) {
        const nextOut = new Map(out)
        nextOut.set(key, r.value)
        return step(index + 1, r, acc, nextOut)
      }
      return step(index + 1, r, r.value, out)
    })
  }
  return flows.flatMap((flow) => step(start, flow, flow.value, results))
}

export const applyReactivePathOperation = (m: PathModel, op: Operation, args: readonly PathValue[], state: PathState, invoke: Invoke): readonly Flow[] => {
  const first = args[0] ?? pathValue(undefined)
  switch (op.operation) {
    case "target":
      return done(state, { kind: "event-target", id: op.name })
    case "prototype":
      return done(state, { kind: "prototype", name: op.name as "Object" | "Array" })
    case "external-await":
      return [unresolved(state, `No general response contract for ${op.name}`)]
    case "either":
      return eitherOperation(m, op, first, state)
    case "array-map":
    case "array-reduce":
      return arrayIterOperation(m, op, args, state, invoke)
    case "listen":
    case "unlisten":
      return listenerOperation(m, op, args, state)
    case "rxjs":
      return applyRxOperation(m, op, args, state)
    case "batch":
      return first.kind === "closure" ? invoke(state, first.fn, [], first.frame) : [unresolved(state, "Batch callback did not resolve")]
    case "hook": {
      if (first.kind !== "closure") return [unresolved(state, `Callback for ${op.name} did not resolve`)]
      state.events.push({ kind: "hook", name: op.name })
      return done(state)
    }
    case "register": {
      state.events.push({ kind: "register", name: op.name })
      if (first.kind !== "closure") return [unresolved(state, `Cleanup callback for ${op.name} did not resolve`)]
      if (!state.suspended) state.cleanups.push(first)
      return done(state)
    }
    case "token":
      return done(state, { kind: "record", id: m.nextId++, array: false, fields: new Map() })
    case "controller":
      return done(state, { kind: "controller", id: m.nextId++ })
    case "abort":
      if (first.kind !== "controller") return [unresolved(state, "Abort receiver is not a modeled AbortController")]
      state.aborted.add(first.id)
      for (const [key, listener] of state.listeners) {
        if (listener.controller === first.id) {
          state.live.delete(listener.id)
          state.listeners.delete(key)
        }
      }
      state.events.push({ kind: "abort", target: String(first.id), value: first })
      return done(state)
    case "promise":
      if (op.name === "all") return promiseAllOperation(m, first, state)
      return done(state, first.kind === "promise" ? first : { kind: "promise", value: first })
    case "fetch": {
      const options = args[1]
      const signal = options?.kind === "record" ? options.fields.get("signal") : undefined
      if (options?.kind === "unknown" || (signal !== undefined && signal.kind !== "signal")) return [unresolved(state, "Fetch uses unmodeled options or AbortSignal")]
      return done(state, { kind: "promise", value: { kind: "response", id: m.nextId++ }, ...(signal !== undefined ? { controller: signal.id } : {}) })
    }
    case "response-text": {
      if (first.kind !== "response") return [unresolved(state, "Unknown response body source")]
      const failure: PathValue = { kind: "promise", rejected: true, value: unknown("Response body rejected") }
      if (state.consumed.has(first.id)) return done(state, failure)
      state.consumed.add(first.id)
      const rejected = done(copyPath(state), failure)
      if (op.name !== "json") return [...done(state, { kind: "promise", value: unknown("Response body contents") }), ...rejected]
      // Parsing can reject, yield null (property access throws), or produce a
      // non-null JSON value whose fields are only observed by truthiness.
      const value: PathValue = { kind: "unknown", reason: "Unmodeled JSON value", jsonRoot: first.id }
      return [...done(state, { kind: "promise", value }), ...done(copyPath(state), { kind: "promise", value: pathValue(null) }), ...rejected]
    }
    case "acquire": {
      const handle: PathValue = { kind: "resource", name: op.name, id: m.nextId++ }
      state.live.set(handle.id, op.name)
      state.events.push({ kind: "acquire", target: op.name, value: handle })
      return done(state, handle)
    }
    case "release": {
      if (first.kind === "unknown") return [unresolved(state, "Teardown handle cannot be resolved")]
      if (
        first.kind === "resource" &&
        (first.name === op.name || (first.name === "connection" && op.name === "close") || [first.name, op.name].every((s) => s === "timeout" || s === "interval"))
      )
        state.live.delete(first.id)
      state.events.push({ kind: "release", target: op.name, value: first })
      return done(state)
    }
    case "defer": {
      if (first.kind !== "closure") return [unresolved(state, "Async callback cannot be resolved")]
      const at = state.events.length
      return invoke(copyPath(state), first.fn, args.slice(1), first.frame).map((entry) => {
        const deferred = entry.state.events.slice(at)
        const effect = deferred.some((event) => event.kind === "write" || event.kind === "acquire" || event.kind === "release")
        return {
          state: {
            ...state,
            facts: entry.state.facts,
            events: [...state.events, ...deferred],
            unknown: [...entry.state.unknown, ...(effect ? ["State or resource changes inside a detached asynchronous callback"] : [])],
          },
          value: pathValue(undefined),
        }
      })
    }
  }
}
