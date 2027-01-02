import type { Node } from "../../../lang/ts"
import { RuntimeThrow, callable, isRef, type Code, type PromiseState, type Ref, type Value } from "./model"
import { asPromise, newPromise, settle } from "./scheduler"
import type { Vm } from "./vm"

const upon = (vm: Vm, promise: Ref, node: Node, name: string, captures: readonly Value[], run: (status: "resolved" | "rejected", value: Value) => Code<Value> | Value): void => {
  const r = vm.runtime
  const entry = r.object(promise).promise!
  entry.observed = true
  const context = r.stores
  const intended = r.intended
  const request = r.request
  const deliver = r.internal(name, [promise, ...captures], (args) => run(args[0] === true ? "rejected" : "resolved", args[1]))
  const queue = (state: PromiseState): void => {
    const old = r.request
    r.request = request
    r.enqueue("Microtask", deliver, [state.status === "rejected", state.result], node, 0, context, intended)
    r.request = old
  }
  if (entry.status === "pending") entry.reactions.push(queue)
  else queue(entry)
}

export const invokePromise = (vm: Vm, receiver: Value, name: string, args: readonly Value[], node: Node): Ref => {
  const r = vm.runtime
  if (!isRef(receiver) || r.object(receiver).promise === undefined) return r.unsupported(node, "Promise method requires a modeled promise identity.")
  const next = newPromise(r)
  const onFulfilled = name === "catch" ? undefined : args[0]
  const onRejected = name === "catch" ? args[0] : args[1]
  upon(vm, receiver, node, "internal promise reaction", [next, ...args], async function* (status, value) {
    const fn = name === "finally" ? args[0] : status === "resolved" ? onFulfilled : onRejected
    try {
      if (!callable(fn)) settle(r, next, status, value)
      else if (name === "finally") {
        const result = yield* vm.invoke(fn, [], undefined, node)
        const finished = asPromise(r, result)
        upon(vm, finished, node, "internal finally completion", [next, value], (cleanup, reason) => {
          if (cleanup === "rejected") settle(r, next, "rejected", reason)
          else settle(r, next, status, value)
          return undefined
        })
      } else {
        const result = yield* vm.invoke(fn, [value], undefined, node)
        if (status === "rejected" && isRef(value) && r.inspectedErrors.has(value.id)) r.handledErrors.add(value.id)
        settle(r, next, "resolved", result)
      }
    } catch (error) {
      if (!(error instanceof RuntimeThrow)) throw error
      settle(r, next, "rejected", error.value)
    }
    return undefined
  })
  return next
}

export const staticPromise = (vm: Vm, name: string, args: readonly Value[], node: Node): Ref => {
  const r = vm.runtime
  if (name === "resolve") return asPromise(r, args[0])
  const result = newPromise(r)
  if (name === "reject") {
    settle(r, result, "rejected", args[0])
    return result
  }
  const inputs = vm.iterable(args[0], node)
  const output: Value[] = []
  let remaining = inputs.length
  if (remaining === 0) settle(r, result, "resolved", r.alloc("array", { items: output }))
  for (let index = 0; index < inputs.length; index++) {
    upon(vm, asPromise(r, inputs[index]), node, "internal Promise.all completion", [result, index], (status, value) => {
      if (status === "rejected") settle(r, result, "rejected", value)
      else {
        output[index] = value
        if (--remaining === 0) settle(r, result, "resolved", r.alloc("array", { items: output }))
      }
      return undefined
    })
  }
  return result
}
