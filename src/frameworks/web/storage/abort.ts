import type { Node } from "../../../lang/ts"
import { EventTargetValue, dispatch } from "./events"
import { Opaque } from "./model"
import type { Scheduler } from "./scheduler"
import { Builtin, RecordValue, ScriptThrow, isScalar, raw, scalar, undef, type Run, type Value } from "./values"
import { unhandled, type Frame, type Unhandled, type Vm } from "./vm"

export class SignalValue extends EventTargetValue {
  reason?: Value
  readonly changes = new Set<(reason: Value) => void>()

  constructor() {
    super("AbortSignal")
  }

  abort(reason: Value): boolean {
    if (this.reason !== undefined) return false
    this.reason = reason
    for (const change of this.changes) change(reason)
    this.changes.clear()
    return true
  }
}

class ControllerValue extends RecordValue {
  readonly signal = new SignalValue()

  constructor() {
    super("AbortController")
  }
}

export class Signals {
  constructor(readonly schedule: Scheduler) {}

  get(receiver: Value, key: string): Value | Unhandled {
    if (receiver instanceof ControllerValue) {
      if (key === "signal") return receiver.signal
      if (key === "abort") return new Builtin("controller.abort", receiver)
    }
    if (receiver instanceof SignalValue) {
      if (key === "aborted") return scalar(receiver.reason !== undefined)
      if (key === "reason") return receiver.reason ?? undef
      if (key === "throwIfAborted") return new Builtin("signal.throwIfAborted", receiver)
    }
    return unhandled
  }

  async *call(method: Builtin, receiver: Value, args: readonly Value[], node: Node, frame: Frame, vm: Vm, construct: boolean): Run<Value | Unhandled> {
    const name = method.name
    if (name === "AbortController") {
      if (!construct) throw new ScriptThrow(undefined, "TypeError", "AbortController is a constructor")
      return new ControllerValue()
    }
    if (name === "controller.abort" || name === "signal.throwIfAborted") {
      if (method.receiver !== receiver) throw new ScriptThrow(undefined, "TypeError", "Illegal AbortController or AbortSignal invocation")
      if (receiver instanceof SignalValue) {
        if (receiver.reason !== undefined) throw new ScriptThrow(receiver.reason)
      } else if (receiver instanceof ControllerValue) {
        const first = args[0] ?? undef
        const reason = isScalar(first) && first.raw === undefined ? new ScriptThrow(undefined, "AbortError", "Operation aborted").value : first
        if (receiver.signal.abort(reason)) yield* dispatch(vm, receiver.signal, "abort", frame, node)
      }
      return undef
    }
    if (name === "AbortSignal.abort" || name === "AbortSignal.timeout") {
      if (construct) throw new ScriptThrow(undefined, "TypeError", "AbortSignal factory is not a constructor")
      const signal = new SignalValue()
      if (name === "AbortSignal.abort") {
        const first = args[0] ?? undef
        signal.abort(isScalar(first) && first.raw === undefined ? new ScriptThrow(undefined, "AbortError", "Operation aborted").value : first)
      } else {
        const delay = Number(raw(args[0] ?? undef, node))
        if (!Number.isSafeInteger(delay) || delay < 0) throw new Opaque(node, "AbortSignal.timeout delay must be a bounded non-negative integer.")
        this.schedule.task(frame.realm, "Dispatch AbortSignal timeout", "abort-timeout", async function* () {
          if (signal.abort(new ScriptThrow(undefined, "TimeoutError", "Operation timed out").value)) yield* dispatch(vm, signal, "abort", frame, node)
        })
      }
      return signal
    }
    return unhandled
  }
}
