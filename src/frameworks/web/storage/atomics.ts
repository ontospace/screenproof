import type { Node } from "../../../lang/ts"
import { RACE, WAIT, Opaque, seq, siteOf, type Projection } from "./model"
import { View, detachedError, nativeSize, typedNumber, type Element, type Mode } from "./memory-values"
import type { Memory } from "./memory"
import { Builtin, Future, RecordValue, ScriptThrow, isScalar, raw, scalar, undef, type Realm, type Run, type Value } from "./values"
import { unhandled, type Unhandled } from "./vm"

interface NotifyEvent {
  readonly block: number
  readonly byte: number
  readonly order: number
  readonly count: number
  readonly awakened: readonly number[]
  readonly site: ReturnType<typeof siteOf>
}

interface WaitEvent {
  readonly id: number
  readonly order: number
  readonly agent: number
  readonly realm: Realm
  readonly block: number
  readonly byte: number
  readonly expected: Element
  readonly observed?: Element
  readonly timeout: number
  readonly asynchronous: boolean
  readonly site: ReturnType<typeof siteOf>
  readonly future: Future
  state: "Refused" | "Mismatch" | "Pending" | "Awoken" | "TimedOut"
}

const operations = new Set(["add", "and", "compareExchange", "exchange", "load", "or", "store", "sub", "xor"])

export class AtomicWaits {
  readonly waits: WaitEvent[] = []
  readonly notifications: NotifyEvent[] = []
  private eventOrder = 0
  private clock: Realm | undefined

  constructor(readonly memory: Memory) {}

  async *call(target: Builtin, args: readonly Value[], node: Node, realm: Realm): Run<Value | Unhandled> {
    if (!target.name.startsWith("Atomics.")) return unhandled
    const name = target.name.slice("Atomics.".length)
    if (name === "isLockFree") {
      const value = raw(args[0] ?? undef, node)
      if (typeof value === "bigint") throw new ScriptThrow(undefined, "TypeError", "Lock-free size must be a number")
      const number = Math.trunc(Number(value))
      if (number === 1 || number === 2) throw new Opaque(node, "One- or two-byte lock-free atomics depend on the host implementation.", RACE)
      return scalar(number === 4 || number === 8)
    }
    const view = args[0]
    const wait = name === "wait" || name === "waitAsync"
    const notify = name === "notify"
    if (!(view instanceof View) || (wait || notify ? !view.waitable : !view.atomic))
      throw new ScriptThrow(undefined, "TypeError", "This Atomics operation needs a compatible integer typed array")
    this.memory.transfer.use(view.buffer, target.name, node)
    if (view.buffer.detached) throw detachedError()
    if (wait && !view.buffer.block.shared) throw new ScriptThrow(undefined, "TypeError", "Atomics.wait requires a shared block")
    const index = nativeSize(args[1] ?? undef, node)
    if (index < 0 || index >= view.length) throw new ScriptThrow(undefined, "RangeError", "Atomics index is out of range")
    if (view.buffer.block.shared) yield { kind: "pause" }
    if (wait) return yield* this.wait(view, index, name === "waitAsync", args[2] ?? undef, args[3] ?? undef, node, realm)
    if (notify) {
      const countValue = args[2] ?? undef
      if (isScalar(countValue) && countValue.weak) throw new Opaque(node, "Notifier capacity depends on an unresolved weak-memory read.", WAIT)
      const value = raw(countValue, node)
      if (typeof value === "bigint") throw new ScriptThrow(undefined, "TypeError", "Invalid Atomics.notify count")
      const count = value === undefined ? Infinity : Math.max(0, Math.trunc(Number(value) || 0))
      return scalar(this.notify(view, index, count, node))
    }
    if (!operations.has(name)) throw new Opaque(node, `Unsupported Atomics operation '${name}'.`, RACE)
    const operation = Reflect.get(Atomics, name) as (...args: unknown[]) => Element
    const values = name === "load" ? [] : [typedNumber(view, args[2] ?? undef, node)]
    if (name === "compareExchange") values.push(typedNumber(view, args[3] ?? undef, node))
    const result = operation(view.bytes, index, ...values)
    const mode: Mode = name === "load" ? "Read" : name === "store" ? "Write" : "Rmw"
    this.memory.event(view, node, view.address(index), view.width, mode, "SeqCst", result)
    return scalar(
      result,
      args.flatMap((value) => (isScalar(value) ? value.reads : [])),
      args.some((value) => isScalar(value) && value.weak)
    )
  }

  private async *wait(view: View, index: number, asynchronous: boolean, expectedValue: Value, timeoutValue: Value, node: Node, realm: Realm): Run<Value> {
    if ((isScalar(expectedValue) && expectedValue.weak) || (isScalar(timeoutValue) && timeoutValue.weak))
      throw new Opaque(node, "Wait eligibility depends on an unresolved weak-memory read.", WAIT)
    const input = typedNumber(view, expectedValue, node)
    const expected = typeof input === "bigint" ? BigInt.asIntN(64, input) : input | 0
    const timeoutRaw = raw(timeoutValue, node)
    if (typeof timeoutRaw === "bigint") throw new ScriptThrow(undefined, "TypeError", "Atomics.wait timeout must be numeric")
    const requested = Number(timeoutRaw)
    const timeout = Number.isNaN(requested) ? Infinity : Math.max(0, requested)
    const id = ++this.eventOrder
    const allowed = asynchronous || realm.type !== "window"
    const observed = allowed ? view.element(index) : undefined
    const event: WaitEvent = {
      id,
      order: id,
      agent: realm.agent,
      realm,
      block: view.buffer.block.id,
      byte: view.address(index),
      expected,
      observed,
      timeout,
      asynchronous,
      site: siteOf(node),
      future: new Future(),
      state: !allowed ? "Refused" : observed !== expected ? "Mismatch" : asynchronous && timeout === 0 ? "TimedOut" : "Pending",
    }
    this.waits.push(event)
    this.memory.schedule.note("Attempt Atomics wait", node, { wait: id, block: event.block, byte: event.byte, expected: expected.toString(), state: event.state })
    if (!allowed) throw new ScriptThrow(undefined, "TypeError", "The current agent cannot block")
    this.memory.event(view, node, event.byte, view.width, "Read", "SeqCst", observed)
    if (event.state === "Mismatch") return this.waitResult(asynchronous, false, scalar("not-equal"))
    if (event.state === "TimedOut") return this.waitResult(asynchronous, false, scalar("timed-out"))
    if (Number.isFinite(timeout)) {
      const schedule = this.memory.schedule
      // Clock expiry can wake a blocked worker without executing JavaScript in that worker.
      this.clock ??= { ...realm, agent: schedule.addAgent() }
      const clocks = asynchronous ? realm : this.clock
      schedule.task(clocks, "Run Atomics timeout", "atomic-timeout:" + id, () => {
        if (event.state === "Pending") {
          event.state = "TimedOut"
          schedule.resolve(event.future, scalar("timed-out"))
        }
      })
    }
    if (asynchronous) return this.waitResult(true, true, event.future)
    return yield { kind: "block", future: event.future }
  }

  private waitResult(asynchronous: boolean, pending: boolean, result: Value): Value {
    if (!asynchronous) return result
    const record = new RecordValue()
    record.properties.set("async", scalar(pending))
    record.properties.set("value", result)
    return record
  }

  private notify(view: View, index: number, count: number, node: Node): number {
    if (!view.buffer.block.shared) return 0
    const address = view.address(index)
    const block = view.buffer.block.id
    const order = ++this.eventOrder
    const awakened = this.waits.filter((wait) => wait.state === "Pending" && wait.block === block && wait.byte === address).slice(0, count)
    const event = { block, byte: address, order, count, awakened: awakened.map((wait) => wait.id), site: siteOf(node) }
    this.notifications.push(event)
    const schedule = this.memory.schedule
    schedule.note("Notify Atomics waiters", node, { block, byte: address, count: Number.isFinite(count) ? count : "all", awakened: event.awakened })
    for (const wait of awakened) {
      wait.state = "Awoken"
      if (wait.asynchronous && schedule.agent !== wait.agent) {
        schedule.task(wait.realm, "Resolve notified waitAsync", "atomics-wake", () => {
          schedule.resolve(wait.future, scalar("ok"))
        })
      } else schedule.resolve(wait.future, scalar("ok"))
    }
    return awakened.length
  }

  projections(): Projection[] {
    return this.waits.flatMap((wait) => {
      const peers = this.notifications.filter((event) => event.block === wait.block && event.byte === wait.byte)
      const suspended = wait.state === "Pending" && (!wait.asynchronous || wait.future.reactions.length > 0)
      const host = wait.realm.type === "window" ? "WindowAgent" : "WorkerAgent"
      const finite = Number.isFinite(wait.timeout)
      const observation = wait.observed === undefined ? "NoRead" : `WaitRead(${wait.observed})`
      const data = `WaitEvent(${host}, ${wait.asynchronous}, ${wait.id}, ${wait.order}, ${wait.block}, ${wait.byte}, ${wait.expected}, ${observation}, ${finite}, ${wait.state}, ${suspended})`
      const signal = seq(
        this.notifications.map(
          (event) => `NotifyEvent(${event.block}, ${event.byte}, ${event.order}, ${Number.isFinite(event.count) ? event.count : -1}, [${event.awakened.join(",")}])`
        )
      )
      return [
        {
          rule: WAIT,
          site: wait.site,
          property: "This wait is legal in its agent and no prior notification is discarded before it blocks indefinitely in this execution.",
          violation: "The agent cannot block, or a matching notification runs before this wait enters its waiter list and leaves it pending.",
          formula: `WaitSafe(${data}, ${signal})`,
          witness: {
            agent: wait.realm.type,
            asynchronous: wait.asynchronous,
            block: wait.block,
            byte: wait.byte,
            expected: wait.expected.toString(),
            observed: wait.observed?.toString(),
            timeout: finite ? wait.timeout : "infinite",
            state: wait.state,
            notifications: peers,
          },
        } satisfies Projection,
      ]
    })
  }
}
