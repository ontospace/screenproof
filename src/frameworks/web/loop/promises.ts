import type { Node } from "../../../lang/ts"
import { Opaque } from "../storage/model"
import { Builtin, Future, ListValue, RecordValue, ScriptThrow, undef, type Completion, type Run, type Value } from "../storage/values"
import type { Frame } from "../storage/vm"
import type { Site } from "./model"
import type { LoopVm } from "./vm"

class Resolver extends Builtin {
  constructor(
    readonly promise: Future,
    readonly latch: { called: boolean },
    readonly fulfill: boolean,
    readonly node: Node,
    readonly frame: Frame
  ) {
    super(fulfill ? "LoopResolve" : "LoopReject")
  }
}

export const resolverFingerprint = (value: object): readonly unknown[] | undefined => (value instanceof Resolver ? [value.name, value.promise, value.latch.called] : undefined)

const propagated = (value: Value): Completion => ({ ok: true, value })

export class LoopPromises {
  constructor(readonly vm: LoopVm) {}

  make(site: Site): Future {
    const future = new Future()
    this.vm.loop.record(future, site)
    return future
  }

  private reject(future: Future, value: Value): void {
    this.vm.loop.settle(future, { ok: false, error: new ScriptThrow(value) })
  }

  private async *settle(resolver: Resolver, value: Value): Run<Value> {
    if (resolver.latch.called) return undef
    resolver.latch.called = true
    if (resolver.fulfill) yield* this.resolve(resolver.promise, value, resolver.node, resolver.frame)
    else this.reject(resolver.promise, value)
    return undef
  }

  private async *resolve(future: Future, value: Value, node: Node, frame: Frame): Run<void> {
    if (value instanceof RecordValue && value.properties.has("then")) {
      const then = yield* this.vm.get(value, "then", node, frame)
      if (this.vm.callable(then)) {
        const site = this.vm.site(node)
        const latch = { called: false }
        const resolve = new Resolver(future, latch, true, node, frame)
        const reject = new Resolver(future, latch, false, node, frame)
        this.vm.loop.enqueue(
          frame.realm,
          "Microtask",
          "Adopt thenable",
          async function* (this: LoopPromises) {
            try {
              yield* this.vm.invoke(then, [resolve, reject], value, node, frame)
            } catch (error) {
              if (!(error instanceof ScriptThrow)) throw error
              yield* this.settle(reject, error.value)
            }
          }.bind(this),
          { site, signature: () => [then, value, resolve, reject] }
        )
        return
      }
    }
    this.vm.loop.resolve(future, value)
  }

  private async *toPromise(value: Value, node: Node, frame: Frame): Run<Future> {
    if (value instanceof Future) return value
    const future = this.make(this.vm.site(node))
    yield* this.resolve(future, value, node, frame)
    return future
  }

  private async *create(executor: Value, node: Node, frame: Frame): Run {
    if (!this.vm.callable(executor)) throw new ScriptThrow(undefined, "TypeError", "Promise executor must be callable.")
    const future = this.make(this.vm.site(node))
    const latch = { called: false }
    const resolve = new Resolver(future, latch, true, node, frame)
    const reject = new Resolver(future, latch, false, node, frame)
    try {
      yield* this.vm.invoke(executor, [resolve, reject], undef, node, frame)
    } catch (error) {
      if (!(error instanceof ScriptThrow)) throw error
      yield* this.settle(reject, error.value)
    }
    return future
  }

  private addReaction(parent: Future, first: Value, second: Value, isFinally: boolean, node: Node, frame: Frame): Future {
    const site = this.vm.site(node)
    const next = this.make(site)
    next.dependencies = [parent]
    this.vm.loop.observe(parent, (completion) => {
      const callback = isFinally || completion.ok ? first : second
      const payload = completion.ok ? completion.value : completion.error.value
      this.vm.loop.enqueue(
        frame.realm,
        "Microtask",
        "Run promise reaction",
        async function* (this: LoopPromises) {
          if (!this.vm.callable(callback)) {
            this.vm.loop.settle(next, completion)
            return
          }
          try {
            const value = yield* this.vm.invoke(callback, isFinally ? [] : [payload], undef, node, frame)
            if (!isFinally) {
              yield* this.resolve(next, value, node, frame)
              return
            }
            const cleanup = yield* this.toPromise(value, node, frame)
            const restoration = this.make(site)
            this.vm.loop.observe(cleanup, (after) => {
              this.vm.loop.enqueue(
                frame.realm,
                "Microtask",
                "Restore promise after finally",
                () => {
                  this.vm.loop.settle(restoration, after.ok ? completion : after)
                },
                { site }
              )
            })
            this.vm.loop.resolve(next, restoration)
          } catch (error) {
            if (!(error instanceof ScriptThrow)) throw error
            this.vm.loop.settle(next, { ok: false, error })
          }
        }.bind(this),
        { site, signature: () => [callback, completion.ok, payload, next, isFinally] }
      )
    })
    return next
  }

  private async *combine(mode: string, input: Value, node: Node, frame: Frame): Run {
    if (!(input instanceof ListValue)) throw new Opaque(node, "Promise combinators require a lowered array iterator.")
    const site = this.vm.site(node)
    const next = this.make(site)
    const outcomes: Value[] = []
    let remaining = input.elements.length
    const failAny = (): void => {
      const error = new RecordValue("error")
      error.setProperty("errors", new ListValue(outcomes))
      this.reject(next, error)
    }
    if (remaining === 0) {
      if (mode === "any") failAny()
      else if (mode !== "race") this.vm.loop.settle(next, propagated(new ListValue([])))
    }
    for (const [index, value] of input.elements.entries()) {
      const parent = yield* this.toPromise(value, node, frame)
      next.dependencies.push(parent)
      this.vm.loop.observe(parent, (completion) => {
        this.vm.loop.enqueue(
          frame.realm,
          "Microtask",
          "Run Promise." + mode + " input reaction",
          () => {
            if (mode === "race" || (mode === "all" && !completion.ok) || (mode === "any" && completion.ok)) {
              this.vm.loop.settle(next, completion)
              return
            }
            const payload = completion.ok ? completion.value : completion.error.value
            if (mode === "allSettled") {
              const record = new RecordValue()
              record.setProperty("status", this.vm.scalar(completion.ok ? "fulfilled" : "rejected"))
              record.setProperty(completion.ok ? "value" : "reason", payload)
              outcomes[index] = record
            } else outcomes[index] = payload
            remaining -= 1
            if (remaining !== 0) return
            if (mode === "any") failAny()
            else this.vm.loop.settle(next, propagated(new ListValue(outcomes)))
          },
          { site }
        )
      })
    }
    return next
  }

  handles(target: Builtin): boolean {
    return target instanceof Resolver || target.name === "Promise" || target.name.startsWith("Promise.") || target.name.startsWith("promise.")
  }

  async *call(target: Builtin, args: readonly Value[], receiver: Value, node: Node, frame: Frame, constructing: boolean): Run {
    const first = args[0] ?? undef
    if (target instanceof Resolver) {
      if (constructing) throw new ScriptThrow(undefined, "TypeError", "Promise resolvers are not constructors.")
      return yield* this.settle(target, first)
    }
    if (target.name === "Promise") {
      if (!constructing) throw new ScriptThrow(undefined, "TypeError", "Promise requires new.")
      return yield* this.create(first, node, frame)
    }
    if (constructing) throw new ScriptThrow(undefined, "TypeError", "A promise method cannot be constructed.")
    if (target.name.startsWith("promise.")) {
      if (!(receiver instanceof Future)) throw new ScriptThrow(undefined, "TypeError", "Promise method receiver is not a native promise.")
      if (target.name === "promise.then") return this.addReaction(receiver, first, args[1] ?? undef, false, node, frame)
      if (target.name === "promise.catch") return this.addReaction(receiver, undef, first, false, node, frame)
      if (target.name === "promise.finally") return this.addReaction(receiver, first, undef, true, node, frame)
      throw new Opaque(node, "The promise method is unavailable in the native projection.")
    }
    if (!(receiver instanceof Builtin) || receiver.name !== "Promise")
      throw new ScriptThrow(undefined, "TypeError", "Promise static method receiver is not the intrinsic constructor.")
    const method = target.name.slice("Promise.".length)
    if (method === "resolve") return yield* this.toPromise(first, node, frame)
    if (method === "reject") {
      const next = this.make(this.vm.site(node))
      this.reject(next, first)
      return next
    }
    if (["all", "allSettled", "race", "any"].includes(method)) return yield* this.combine(method, first, node, frame)
    if (method === "withResolvers") {
      const next = this.make(this.vm.site(node))
      const latch = { called: false }
      const record = new RecordValue()
      record.setProperty("promise", next)
      record.setProperty("resolve", new Resolver(next, latch, true, node, frame))
      record.setProperty("reject", new Resolver(next, latch, false, node, frame))
      return record
    }
    throw new Opaque(node, "The Promise static operation is outside the local projection.")
  }
}
