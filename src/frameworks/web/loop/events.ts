import type { Node } from "../../../lang/ts"
import { Opaque } from "../storage/model"
import { Closure, RecordValue, Scope, ScriptThrow, isScalar, truth, undef, type Realm, type Run, type Value } from "../storage/values"
import type { Frame } from "../storage/vm"
import { LoopElement, LoopEvent, LoopTarget, field } from "./dom-values"
import type { Site } from "./model"
import type { LoopVm } from "./vm"

export interface ProtectedRoot {
  readonly site: Site
  readonly cause: number
  readonly event: string
  readonly target: number
}

const readOption = (source: Value, key: string, node: Node): boolean => {
  const entry = field(source, key)
  return entry !== undefined && truth(entry, node)
}

export class LoopEvents {
  readonly protectedRoots: ProtectedRoot[] = []
  readonly knownTargets: LoopTarget[] = []

  constructor(
    readonly vm: LoopVm,
    readonly window: LoopTarget,
    readonly document: LoopTarget
  ) {}

  private policy(callback: Value, registration: Node, target: LoopTarget, event: string): boolean {
    const { ts } = this.vm
    if (target instanceof LoopElement) {
      const marked = target.attrs.get("data-screenproof-no-effects")
      if (marked !== undefined && (marked === "" || marked.split(" ").includes(event))) return true
    }
    const nodes = [registration, registration.parent]
    if (callback instanceof Closure) {
      nodes.push(callback.node, callback.node.parent)
      const owner = callback.node.parent
      if (ts.isVariableDeclaration(owner) && ts.isVariableDeclarationList(owner.parent)) nodes.push(owner.parent.parent)
    }
    return nodes.some((node) => node !== undefined && ts.getJSDocTags(node).some((tag) => tag.tagName.text === "screenproof-no-effects"))
  }

  listen(target: LoopTarget, type: string, callback: Value, options: Value, node: Node, property = false): void {
    const capture = options instanceof RecordValue ? readOption(options, "capture", node) : truth(options, node)
    const index = target.listeners.findIndex(
      (item) => !item.removed && item.event === type && (property ? item.property === true : item.callback === callback && item.capture === capture)
    )
    if (property && index >= 0) {
      target.listeners[index]!.removed = true
    } else if (index >= 0) return
    if (isScalar(callback) && callback.raw == null) return
    if (!(this.vm.callable(callback) || callback instanceof RecordValue)) throw new ScriptThrow(undefined, "TypeError", "Event listener is not callable or an object.")
    if (field(options, "signal") !== undefined) throw new Opaque(node, "Event listener lifetime needs an unmodeled AbortSignal.")
    const record = {
      event: type,
      callback,
      capture,
      node,
      site: this.vm.site(node),
      once: readOption(options, "once", node),
      passive: readOption(options, "passive", node),
      registrar: this.vm.loop.cause,
      removed: false,
      property,
      protected: this.policy(callback, node, target, type),
    }
    if (property && index >= 0) target.listeners.splice(index, 0, record)
    else target.listeners.push(record)
    if (!this.knownTargets.includes(target)) this.knownTargets.push(target)
    this.vm.loop.mark("register " + type + " listener", record.site, { receiver: target.id, capture })
  }

  remove(target: LoopTarget, type: string, callback: Value, options: Value, node: Node): void {
    const capture = options instanceof RecordValue ? readOption(options, "capture", node) : truth(options, node)
    const listener = target.listeners.find((item) => !item.removed && item.event === type && item.callback === callback && item.capture === capture)
    if (listener !== undefined) listener.removed = true
  }

  private parents(target: LoopTarget): LoopTarget[] {
    const ancestors: LoopTarget[] = []
    let current: LoopTarget | undefined = target
    while (current !== undefined) {
      const parent: LoopTarget | undefined = current instanceof LoopElement ? current.parent : current === this.document ? this.window : undefined
      if (parent === undefined) break
      ancestors.push(parent)
      current = parent
    }
    return ancestors
  }

  private async *visit(target: LoopTarget, event: LoopEvent, capture: boolean, phase: number, realm: Realm, native: boolean): Run<void> {
    if (event.stopped || this.vm.loop.stopped) return
    const listeners = [...target.listeners]
    event.current = target
    event.phase = phase
    for (const listener of listeners) {
      if (event.immediatelyStopped || this.vm.loop.stopped) return
      if (listener.removed || listener.event !== event.event || listener.capture !== capture) continue
      if (listener.once) listener.removed = true
      event.passive = listener.passive
      const { vm, protectedRoots } = this
      yield* vm.loop.withCause("Handle " + event.event, listener.site, listener.registrar, async function* () {
        if (listener.protected) protectedRoots.push({ site: listener.site, cause: vm.loop.cause, event: event.event, target: target.id })
        vm.loop.mark("invoke " + event.event + " listener", listener.site, { receiver: target.id, eventTarget: event.target?.id, phase, capture })
        const frame = vm.frame(realm, new Scope())
        const callable = listener.callback instanceof RecordValue ? yield* vm.get(listener.callback, "handleEvent", listener.node, frame) : listener.callback
        try {
          const value = yield* vm.invoke(callable, [event], listener.callback instanceof RecordValue ? listener.callback : target, listener.node, frame)
          if (listener.property && isScalar(value) && value.raw === false && event.cancelable && !listener.passive) event.prevented = true
        } catch (error) {
          if (!(error instanceof ScriptThrow)) throw error
          vm.loop.mark("event listener threw", listener.site, { name: error.name })
        }
        if (native) await vm.loop.callbackCheckpoint(realm)
      })
    }
  }

  async *dispatch(target: LoopTarget, event: LoopEvent, realm: Realm, native = false): Run<boolean> {
    if (event.dispatching || event.event === "") throw new ScriptThrow(undefined, "InvalidStateError", "The event cannot be dispatched.")
    event.target = target
    event.dispatching = true
    this.vm.loop.mark("dispatch " + event.event, undefined, { receiver: target.id, trusted: event.trusted })
    const towardsRoot = this.parents(target)
    try {
      for (const parent of towardsRoot.toReversed()) yield* this.visit(parent, event, true, 1, realm, native)
      yield* this.visit(target, event, true, 2, realm, native)
      // stopPropagation at the target still permits same-target listeners.
      const stopped = event.stopped
      if (!event.immediatelyStopped && event.current === target) event.stopped = false
      yield* this.visit(target, event, false, 2, realm, native)
      event.stopped ||= stopped
      if (event.bubbles) for (const parent of towardsRoot) yield* this.visit(parent, event, false, 3, realm, native)
      return !event.prevented
    } finally {
      event.current = undefined
      event.phase = 0
      event.dispatching = false
      event.stopped = false
      event.immediatelyStopped = false
      event.passive = false
    }
  }

  frameFor(realm: Realm): Frame {
    return this.vm.frame(realm, new Scope(), undef)
  }

  fingerprint(target: LoopTarget): readonly unknown[] {
    return target.listeners
      .filter((listener) => !listener.removed)
      .map((listener) => [listener.event, listener.callback, listener.capture, listener.passive, listener.once, listener.property])
  }
}
