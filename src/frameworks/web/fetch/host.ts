import { forEachChildAsync } from "../../../lang/ts/async"
import { errorObject, runtimeThrow } from "./errors"
import type { Identifier, Node } from "../../../lang/ts"
import type { DataflowProgram } from "../../../verify/ts-dataflow"
import { Boundary, type Decisions, type Site } from "../nav/model"
import { jsonValue, ordinaryMember } from "../nav/primitives"
import { isCallable } from "../nav/vm"
import { FetchVM } from "./vm"
import { BrowserPromise, Closure, JavaScriptThrow, Native, ParsedURL, RecordValue, asPrimitive, type Value } from "../nav/values"
import { AbortModel, ControllerValue, SignalValue } from "./abort"
import { Decoders } from "./decoders"
import { createHeaders, HeaderValue, headersMember } from "./headers"
import { type FetchRule, type Issue, type Member, type NativeMethod, type Observation } from "./model"
import { Network } from "./network"
import { OriginPart, Origins } from "./origins"
import { BlobValue, BodyValue, ByteValue, StreamIterator, StreamValue, Streams } from "./streams"
import { FetchSchedule, timerDelay } from "./timing"
import { binaryMember, byteArray, createBlob } from "./host-bytes"
import type { FetchConfiguration } from "./configuration"

export class FetchHost {
  readonly schedule: FetchSchedule
  readonly vm: FetchVM
  readonly abort: AbortModel
  readonly streams: Streams
  readonly network: Network
  readonly decoders: Decoders
  readonly origins: Origins
  readonly rows: Observation[] = []
  readonly issues: Issue[] = []
  readonly globalObject = new RecordValue("Window")
  readonly constructorProperties = new Map<Value, Map<string, Value>>()
  readonly retained = new Set<Value>()
  readonly observable = new Set<Value>()
  readonly retainedClosures = new Map<Closure, boolean>()
  readonly publicHeap = new Set<Value>()
  readonly publicCells = new Set<string>()
  readonly lineage = new WeakMap<object, SignalValue>()
  readonly byteBuffers = new WeakMap<ArrayBufferLike, ByteValue>()
  readonly objectIdentity = new WeakMap<object, number>()
  private serial = 0

  constructor(
    readonly program: DataflowProgram,
    readonly config: FetchConfiguration,
    readonly decisions: Decisions,
    readonly site: (node: Node) => Site,
    readonly active: ReadonlySet<FetchRule>,
    signal: AbortSignal | undefined,
    fuel: number
  ) {
    this.schedule = new FetchSchedule(decisions, fuel, signal, config.timerSlackMs)
    this.vm = new FetchVM(program, this.schedule, this, site, fuel)
    this.abort = new AbortModel(this)
    this.streams = new Streams(this)
    this.network = new Network(this)
    this.decoders = new Decoders(this)
    this.origins = new Origins(this, config.base, config.sandboxed)
    this.install()
  }

  id(): number {
    return ++this.serial
  }

  identity(value: Value): number {
    if (typeof value !== "object" || value === null) throw new TypeError("Host callback identity requires an object.")
    const known = this.objectIdentity.get(value)
    if (known !== undefined) return known
    const id = this.id()
    this.objectIdentity.set(value, id)
    return id
  }

  emit(row: Observation): void {
    if (this.active.has(row.rule)) this.rows.push(row)
  }

  issue(rule: FetchRule, node: Node, reason: string): void {
    if (this.active.has(rule)) this.issues.push({ rule, site: this.site(node), reason })
  }

  callable = isCallable
  method: NativeMethod = (receiver, name, action) =>
    new Native(name, async (args, site, self) => {
      if (self !== receiver) throw runtimeThrow("TypeError")
      return await action(args, site)
    })

  async field(value: Value, key: string, site: Node): Promise<Value> {
    if (value == null || typeof value !== "object") return undefined
    return await this.vm.read(value, key, site)
  }

  string(value: Value, site: Node): string {
    if (value instanceof OriginPart) return value.origin.serialized
    if (value instanceof ParsedURL && value.url !== undefined) return value.url.href
    return String(asPrimitive(value, site))
  }

  number(value: Value, site: Node): number {
    if (typeof value === "bigint") throw runtimeThrow("TypeError")
    return Number(asPrimitive(value, site))
  }

  header(receiver: Value, field: string): string | null {
    return receiver instanceof HeaderValue ? receiver.values.get(field) : null
  }

  async namespace(_node: Identifier): Promise<Value | undefined> {
    return undefined
  }

  global(name: string, node: Node): Value {
    if (this.globalObject.fields.has(name)) return this.globalObject.fields.get(name)
    throw new Boundary(`Runtime binding '${name}' is outside the local Fetch projection.`, node)
  }

  async read(receiver: Value, key: string, node: Node): Promise<Member> {
    if (receiver instanceof BodyValue) this.network.statusInput(receiver, key, node)
    if (receiver === this.globalObject && key === "origin") return { value: new OriginPart(this.origins.location.url, this.origins.document) }
    if (Array.isArray(receiver) && this.publicHeap.has(receiver) && ["push", "unshift", "pop", "shift"].includes(key)) {
      const original = ordinaryMember(this.vm, receiver, key, node)?.value
      return {
        value: this.method(receiver, key, async (values, site) => {
          const length = receiver.length
          const result = await this.vm.invoke(original, values, site, receiver)
          if (length !== receiver.length) {
            for (const value of values) this.expose(value, true)
            this.commit(values.length === 1 ? values[0] : undefined, site)
          }
          return result
        }),
      }
    }
    const statics = this.constructorProperties.get(receiver)
    if (statics?.has(key)) return { value: statics.get(key) }
    return (
      this.network.read(receiver, key) ??
      this.streams.read(receiver, key) ??
      this.abort.read(receiver, key) ??
      this.origins.read(receiver, key, node) ??
      this.decoders.read(receiver, key) ??
      headersMember(this, receiver, key) ??
      binaryMember(this, receiver, key, node)
    )
  }

  write(receiver: Value, key: string, value: Value, node: Node): boolean {
    if (receiver instanceof ByteValue && !receiver.bufferOnly && String(Number(key)) === key) {
      receiver.bytes[Number(key)] = this.number(value, node)
      return true
    }
    if (receiver === this.globalObject) {
      if (key === "origin" || key === "location") throw new Boundary("Assigning the global location or origin changes the document context.", node)
      receiver.fields.set(key, value)
      this.expose(value, true)
      this.commit(value, node)
      return true
    }
    if (this.publicHeap.has(receiver)) {
      if (receiver instanceof RecordValue && receiver.type === "Object" && key !== "__proto__") {
        receiver.fields.set(key, value)
      } else if (Array.isArray(receiver) && Number.isInteger(Number(key)) && String(Number(key)) === key && Number(key) >= 0 && Number(key) < 8192) {
        receiver[Number(key)] = value
      } else {
        throw new Boundary("This observable property assignment is outside the projected state heap.", node)
      }
      this.expose(value, true)
      this.commit(value, node)
      return true
    }
    return false
  }

  compare(left: Value, right: Value, node: Node): boolean | undefined {
    return this.origins.compare(left, right, node)
  }

  instanceOf(left: Value, right: Value, node: Node): boolean {
    if (right === this.globalObject.fields.get("Response")) return left instanceof BodyValue && left.role === "Response"
    if (right === this.globalObject.fields.get("Request")) return left instanceof BodyValue && left.role === "Request"
    if (right === this.globalObject.fields.get("ReadableStream")) return left instanceof StreamValue
    if (right === this.globalObject.fields.get("AbortSignal")) return left instanceof SignalValue
    if (right === this.globalObject.fields.get("AbortController")) return left instanceof ControllerValue
    if (right === this.globalObject.fields.get("URL")) return left instanceof ParsedURL
    if (right === this.globalObject.fields.get("Promise")) return left instanceof BrowserPromise
    if (right === this.globalObject.fields.get("Uint8Array")) return left instanceof ByteValue && !left.bufferOnly
    if (right === this.globalObject.fields.get("ArrayBuffer")) return left instanceof ByteValue && left.bufferOnly
    for (const name of ["Error", "TypeError", "RangeError", "SyntaxError", "DOMException"]) {
      if (right !== this.globalObject.fields.get(name)) continue
      return left instanceof RecordValue && (left.type === name || (name === "Error" && ["RangeError", "TypeError", "SyntaxError", "DOMException"].includes(left.type)))
    }
    throw new Boundary("This instanceof constructor has no native receiver projection.", node)
  }

  fromJSON(value: unknown, site: Node, depth = 0): Value {
    if (depth > 16) throw new Boundary("The JSON body exceeds the projected nesting limit.", site)
    if (value == null || typeof value === "string" || typeof value === "boolean" || typeof value === "number") return value as Value
    if (Array.isArray(value)) return value.map((item: unknown) => this.fromJSON(item, site, depth + 1))
    const record = new RecordValue()
    for (const [key, part] of Object.entries(value as Record<string, unknown>)) record.fields.set(key, this.fromJSON(part, site, depth + 1))
    return record
  }

  toJSON = jsonValue

  payload(value: Value, signal: SignalValue | undefined): Value {
    if (signal !== undefined && typeof value === "object" && value !== null) this.lineage.set(value, signal)
    return value
  }

  private commit(value: Value, node: Node): void {
    this.abort.commit(node, typeof value === "object" && value !== null ? this.lineage.get(value) : undefined)
  }

  async assign(node: Identifier, value: Value): Promise<void> {
    const id = await this.program.symbolId(node)
    if (id !== undefined && this.publicCells.has(id)) {
      this.expose(value, true)
      this.commit(value, node)
    }
  }

  expose(value: Value, observable = false): void {
    const boundaryValues = observable ? this.observable : this.retained
    if (boundaryValues.has(value)) return
    boundaryValues.add(value)
    this.retained.add(value)
    if (observable && (Array.isArray(value) || (value instanceof RecordValue && value.type === "Object"))) this.publicHeap.add(value)
    if (value instanceof SignalValue && observable) value.outlives = true
    if (value instanceof ControllerValue) this.expose(value.signal, observable)
    if (value instanceof StreamIterator) this.expose(value.reader, observable)
    if (value instanceof Closure) this.retainedClosures.set(value, observable || this.retainedClosures.get(value) === true)
    if (Array.isArray(value)) for (const item of value) this.expose(item, observable)
    if (value instanceof RecordValue && value.type === "Object") for (const item of value.fields.values()) this.expose(item, observable)
  }

  private async captureOwnedClosures(): Promise<void> {
    const ts = this.program.ts
    for (const [closure, observable] of this.retainedClosures) {
      const capture = async (node: Node): Promise<void> => {
        if (ts.isIdentifier(node)) {
          const key = await this.program.symbolId(node)
          const cell = key === undefined ? undefined : closure.scope.cell(key)
          if (cell !== undefined && typeof cell.value !== "symbol") this.expose(cell.value, observable)
        }
        await forEachChildAsync(node, capture)
      }
      if (closure.node.body !== undefined) await capture(closure.node.body)
    }
  }

  async finishLifecycle(returned: Value): Promise<void> {
    this.expose(returned)
    await this.captureOwnedClosures()
    this.streams.finish(this.retained)
    this.abort.finishListeners(this.retained)
  }

  finishBehavior(): void {
    this.decoders.finish()
    this.abort.finishWorkflows()
  }

  private install(): void {
    const add = (name: string, value: Value): void => {
      this.globalObject.fields.set(name, value)
    }
    const plain = (values: Record<string, Value>): RecordValue => {
      const record = new RecordValue()
      for (const [key, value] of Object.entries(values)) record.fields.set(key, value)
      return record
    }
    const native = (name: string, action: (args: readonly Value[], site: Node) => Value | Promise<Value>): Native => new Native(name, action)
    const ctor = (name: string, action: (args: readonly Value[], site: Node) => Value | Promise<Value>, statics?: Record<string, Value>): void => {
      const callable = new Native(name, async (args, node) => {
        if (!this.program.ts.isNewExpression(node)) throw runtimeThrow("TypeError")
        return await action(args, node)
      })
      add(name, callable)
      if (statics !== undefined) this.constructorProperties.set(callable, new Map(Object.entries(statics)))
    }
    add("undefined", undefined)
    add("globalThis", this.globalObject)
    add("self", this.globalObject)
    add("window", this.globalObject)
    add("location", this.origins.location)
    add(
      "fetch",
      native("fetch", async ([input, init], site) => await this.network.fetch(input, init, site))
    )
    ctor("Response", async ([input, init], site) => await this.network.response(input, init, site), {
      json: native("Response.json", async ([value, init], site) => await this.network.response(value, init, site, true)),
      error: native("Response.error", async () => this.network.errorResponse()),
      redirect: native("Response.redirect", async ([url, status], site) => this.network.redirectResponse(url, status, site)),
    })
    ctor("Request", async ([input, init], site) => await this.network.request(input, init, site))
    ctor("Headers", async ([init], site) => createHeaders(this, init, site))
    ctor("ReadableStream", async ([source, strategy], site) => await this.streams.create(source, strategy, site))
    ctor("AbortController", async () => new ControllerValue(this.abort.signal()))
    ctor(
      "AbortSignal",
      async () => {
        throw runtimeThrow("TypeError")
      },
      {
        timeout: native("AbortSignal.timeout", async ([ms], node) => this.abort.timeout(ms, node)),
        any: native("AbortSignal.any", async ([signals], node) => await this.abort.any(signals, node)),
        abort: native("AbortSignal.abort", async ([reason], node) => {
          const signal = this.abort.signal()
          await this.abort.abort(signal, reason, node)
          return signal
        }),
      }
    )
    ctor("URL", async ([input, base], site) => this.origins.url(input, base, site), {
      createObjectURL: native("URL.createObjectURL", async ([blob]) => {
        if (!(blob instanceof BlobValue)) throw runtimeThrow("TypeError")
        const href = `blob:${this.origins.document.serialized}/screenproof-${this.id()}`
        this.origins.objectURLs.set(href, this.origins.document)
        return href
      }),
      revokeObjectURL: native("URL.revokeObjectURL", async ([value], node) => {
        this.origins.objectURLs.delete(this.string(value, node))
        return undefined
      }),
    })
    ctor("TextDecoder", async ([encoding, options], site) => await this.decoders.create(encoding, options, site))
    ctor("TextEncoder", async () => new RecordValue("TextEncoder"))
    ctor("Blob", async ([parts, options], site) => await createBlob(this, parts, options, site))
    ctor("Uint8Array", async ([input, offset, size], site) => byteArray(this, input, offset, size, site), {
      of: native("Uint8Array.of", async (values, site) => byteArray(this, [...values], undefined, undefined, site)),
      from: native("Uint8Array.from", async ([values, mapper], site) => {
        if (mapper !== undefined) throw new Boundary("A Uint8Array.from mapper needs typed-array callback lowering.", site)
        return byteArray(this, values, undefined, undefined, site)
      }),
    })
    ctor("ArrayBuffer", async ([size], site) => {
      const length = size === undefined ? 0 : this.number(size, site)
      if (!Number.isSafeInteger(length) || length < 0 || length > 65536) throw new Boundary("The ArrayBuffer length exceeds the finite byte domain.", site)
      const bytes = new ByteValue(new Uint8Array(length), undefined, true)
      this.byteBuffers.set(bytes.bytes.buffer, bytes)
      return bytes
    })
    ctor("Promise", async ([executor], site) => await this.promise(executor, site), {
      resolve: native("Promise.resolve", async ([value]) => this.schedule.fulfilled(value)),
      reject: native("Promise.reject", async ([reason]) => {
        const promise = new BrowserPromise()
        this.schedule.settle(promise, reason, true)
        return promise
      }),
      all: native("Promise.all", async ([items], site) => this.join(items, false, site)),
      race: native("Promise.race", async ([items], site) => this.join(items, true, site)),
    })
    add(
      "setTimeout",
      native("setTimeout", async ([callback, delay, ...args], site) => {
        if (!isCallable(callback)) throw new Boundary("The timer handler must be a projected callable.", site)
        return this.schedule.task("timer", timerDelay(this.number(delay, site)), "setTimeout callback", async () => {
          await this.vm.invoke(callback, args, site)
        })
      })
    )
    add(
      "clearTimeout",
      native("clearTimeout", async ([timer], site) => {
        this.schedule.cancel(this.number(timer, site))
        return undefined
      })
    )
    add(
      "queueMicrotask",
      native("queueMicrotask", async ([callback], site) => {
        if (!isCallable(callback)) throw runtimeThrow("TypeError")
        this.schedule.microtask("queueMicrotask callback", async () => {
          await this.vm.invoke(callback, [], site)
        })
        return undefined
      })
    )
    add(
      "console",
      plain({ log: native("console.log", async () => undefined), warn: native("console.warn", async () => undefined), error: native("console.error", async () => undefined) })
    )
    add(
      "JSON",
      plain({
        parse: native("JSON.parse", async ([value, reviver], site) => {
          if (reviver !== undefined) throw new Boundary("A JSON reviver needs callback lowering.", site)
          try {
            return this.fromJSON(JSON.parse(this.string(value, site)), site)
          } catch (error) {
            if (error instanceof SyntaxError) throw runtimeThrow("SyntaxError")
            throw error
          }
        }),
        stringify: native("JSON.stringify", async ([value, replacer, space], site) => {
          if (replacer != null || space !== undefined) throw new Boundary("The JSON serializer options are outside this Fetch projection.", site)
          return JSON.stringify(this.toJSON(value, site))
        }),
      })
    )
    add("performance", plain({ now: native("performance.now", async () => this.schedule.now) }))
    add("Date", plain({ now: native("Date.now", async () => this.schedule.now) }))
    for (const name of ["Error", "TypeError", "RangeError", "SyntaxError", "DOMException"]) {
      add(
        name,
        native(name, async ([message, label], site) =>
          errorObject(name === "DOMException" && label !== undefined ? this.string(label, site) : name, message === undefined ? "" : this.string(message, site), name)
        )
      )
    }
  }

  private async promise(executor: Value, site: Node): Promise<BrowserPromise> {
    const pending = new BrowserPromise()
    let fired = false
    const settle = (value: Value, rejected: boolean): undefined => {
      if (!fired) {
        fired = true
        this.schedule.settle(pending, value, rejected)
      }
      return undefined
    }
    if (!isCallable(executor)) throw runtimeThrow("TypeError")
    try {
      await this.vm.invoke(executor, [new Native("resolve", async ([value]) => settle(value, false)), new Native("reject", async ([value]) => settle(value, true))], site)
    } catch (error) {
      if (!(error instanceof JavaScriptThrow)) throw error
      settle(error.value, true)
    }
    return pending
  }

  private join(items: Value, race: boolean, site: Node): BrowserPromise {
    if (!Array.isArray(items)) throw new Boundary("The Promise combinator requires a finite array.", site)
    const result = new BrowserPromise()
    const values: Value[] = []
    let pending = items.length
    if (!race && pending === 0) this.schedule.settle(result, values)
    for (const [index, value] of items.entries()) {
      const incoming = this.schedule.fulfilled(value)
      this.schedule.wait(incoming, race ? "race resolution" : "all resolution", async () => {
        if (race || incoming.state === "rejected") this.schedule.settle(result, incoming.value, incoming.state === "rejected")
        else {
          values[index] = incoming.value
          if (--pending === 0) this.schedule.settle(result, values)
        }
      })
    }
    return result
  }
}
