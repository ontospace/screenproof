import { heapAlloc, heapKey, readMember, writeMember } from "./bindings"
import { api, atom, chain, done, fresh, literal, UNDEFINED, type RunState, type Value, type RuntimeAdapter } from "./model"
import { executeResourceCall } from "./resources"
import { calc, choose, concrete } from "./values"

const BODY_READS = new Set(["json", "text", "arrayBuffer", "bytes", "formData", "blob"])
export const requestMember: NonNullable<RuntimeAdapter["member"]> = (_rt, state, target, key) => {
  if (target.kind !== "heap") return undefined
  if (target.intrinsic === "HostElement" && (key === "addEventListener" || key === "removeEventListener")) return api("member:" + key, target)
  if (target.intrinsic !== "Response") return undefined
  if (BODY_READS.has(key) || key === "clone") return api("response:" + key, target)
  const status = state.heap.get(heapKey(target.id, "status"))
  if (key === "ok" && status) return calc("and", calc(">=", status, literal(200)), calc("<=", status, literal(299)))
  if (key === "status") return status
  if (key === "bodyUsed") return state.heap.get(heapKey(target.id, "bodyUsed"))
  return undefined
}

// Each request and body consumption operation settles once. The resolved
// promise follows aliases, returns and awaits, including a chained Action.
const handleRequest =
  (defer: boolean): NonNullable<RuntimeAdapter["call"]> =>
  async (rt, state, frame, node, target, args) => {
    if (target.kind !== "api") return undefined
    const response = (s: RunState, status: Value, head: Value) => ({
      ...heapAlloc(s, "object", [
        ["bodyUsed", literal(false)],
        ["status", status],
        ["@@head", head],
      ]),
      intrinsic: "Response" as const,
    })
    if (target.name === "global:fetch" && state.phase !== "render" && state.phase !== "memo") {
      const calls = await executeResourceCall(rt, state, frame, node, target, args)
      if (!calls) return undefined
      return await chain(calls, async (s, promise) => {
        if (promise.kind !== "promise") return done(s, promise)
        const options = concrete(args[1] ?? UNDEFINED)
        const init = async (key: string) => (options.kind === "literal" ? UNDEFINED : concrete(await readMember(rt, s, options, key, node)))
        const method = await init("method")
        const head = method.kind === "literal" ? literal(String(method.value).toUpperCase() === "HEAD") : atom(promise.id + ":head", "request method is HEAD", "input", "boolean")
        const mode = await init("mode"),
          redirect = await init("redirect")
        const filter = mode.kind !== "literal" || mode.value === "no-cors" || redirect.kind !== "literal" || redirect.value === "manual"
        const status = { ...atom(promise.id + ":status", "response.status", "input", "number"), intrinsic: filter ? ("filtered-status" as const) : ("response-status" as const) }
        const result = response(s, status, head)
        const owner = promise.resource === undefined ? undefined : s.resources.get(promise.resource)?.controller
        const aborted = owner === undefined ? undefined : s.heap.get(heapKey(owner, "aborted"))
        // Effect queues choose the outcome when the continuation runs.
        // The tree host also supports reads of a settled resource in render.
        if (defer && promise.resource && !(aborted?.kind === "literal" && aborted.value === true)) return done<Value>(s, { ...promise, result })
        const fulfilled = aborted?.kind === "literal" && aborted.value === true ? literal(false) : atom(promise.id + ":response", "fetch delivered a response", "input", "boolean")
        return await chain(choose(s, fulfilled), async (out, ok) => {
          const value = ok ? result : literal(aborted?.kind === "literal" && aborted.value === true ? "AbortError" : "NetworkError")
          out.settled.set(promise.id, { kind: ok ? "fulfilled" : "rejected", value })
          return done<Value>(out, { ...promise, result: value, rejected: !ok })
        })
      })
    }
    const recv = target.receiver
    if (!target.name.startsWith("response:") || recv?.kind !== "heap" || recv.intrinsic !== "Response") return undefined
    const method = target.name.slice(9)
    const status = await readMember(rt, state, recv, "status", node)
    const head = state.heap.get(heapKey(recv.id, "@@head")) ?? UNDEFINED
    const consumed = concrete(await readMember(rt, state, recv, "bodyUsed", node))
    const used = consumed.kind === "literal" && consumed.value === true
    if (method === "clone") {
      if (used) return [{ kind: "throw", state, value: literal("TypeError: body already consumed") }]
      return done(state, response(state, status, head))
    }
    // A null body is neither read nor disturbed. The Fetch body mixin
    // converts an empty byte sequence on every subsequent consumption.
    const empty = [0, 204, 205, 304].reduce((a: Value, n) => calc("or", a, calc("===", status, literal(n))), head)
    return await chain(choose(state, empty), async (s, isNull) => {
      if (!isNull && !used) writeMember(s, recv, "bodyUsed", literal(true), node)
      const id = fresh(s, "response read")
      const success = used
        ? literal(false)
        : isNull
          ? literal(method !== "json" && method !== "formData")
          : atom(id + ":decoded", "response." + method + "() fulfilled", "input", "boolean")
      return await chain(choose(s, success), async (out, ok) => {
        const result = ok
          ? isNull && method === "text"
            ? literal("")
            : atom(id + ":payload", "response payload", "input", method === "text" ? "string" : "unknown")
          : literal(used ? "body already consumed" : method === "json" ? "invalid JSON" : "body read failed")
        return done<Value>(out, { kind: "promise", id, result, rejected: !ok })
      })
    })
  }

export const requestCall = handleRequest(false)
export const deferredRequestCall = handleRequest(true)
