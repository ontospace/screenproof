import { URL, URLSearchParams } from "node:url"
import type { Identifier, Node } from "../../../lang/ts"
import type { AnalysisInput } from "../../../kernel/analysis"
import type { DataflowProgram } from "../../../verify/ts-dataflow"
import { BlobStore, BlobValue } from "./blob"
import { DOM } from "./dom"
import { ElementValue } from "./elements"
import { EventSignal, EventValue } from "./events"
import { Forms } from "./forms"
import { History, historyRate } from "./history"
import { BLOB, Boundary, FORM, HISTORY, NAVIGATION, type Decisions, type Issue, type Observation, type Rule, type Site } from "./model"
import { Navigation, type RouteOptions } from "./policy"
import { ParamsValue, SetValue, jsonValue } from "./primitives"
import { RenderModel } from "./react"
import { Scheduler } from "./schedule"
import { BrowserPromise, JavaScriptThrow, Native, ParsedURL, ProjectedInput, QueryString, RecordValue, asPrimitive, type Value } from "./values"
import { VM, isCallable, type Host } from "./vm"

const timers = new Set(["setTimeout", "clearTimeout", "requestAnimationFrame", "cancelAnimationFrame", "queueMicrotask"])
const globalEvents = new Set(["addEventListener", "removeEventListener", "dispatchEvent"])
const windowLocations = new Set(["location", "origin", "history", "document"])
const locationFields = new Set(["href", "origin", "protocol", "host", "hostname", "port", "pathname", "search", "hash"])
const globalAliases = new Set(["window", "self", "globalThis"])

const functionObject = (name: string, props: Record<string, Value>): RecordValue => {
  const object = new RecordValue(name)
  for (const [key, value] of Object.entries(props)) object.fields.set(key, value)
  return object
}

const clockDelay = (value: Value, node: Node): number => {
  const ms = Number(asPrimitive(value, node))
  if (!Number.isFinite(ms)) return 0
  if (ms > 2_147_483_647) throw new Boundary("The timer exceeds the modeled signed 32-bit delay.", node)
  return Math.max(0, Math.trunc(ms))
}

export class BrowserHost implements Host {
  readonly rows: Observation[] = []
  readonly issues: Issue[] = []
  readonly queue: Scheduler
  readonly vm: VM
  readonly dom: DOM
  readonly forms: Forms
  readonly blob: BlobStore
  readonly history: History
  readonly navigation: Navigation
  readonly render: RenderModel
  private readonly globalValues = new Map<string, Value>()
  private readonly urlMembers = new Map<string, Native>()
  private readonly promiseMembers = new Map<string, Native>()
  private readonly location = new RecordValue("Location")
  private readonly historyObject = new RecordValue("History")
  private readonly react = new RecordValue("React")
  private readonly params = new WeakMap<ParsedURL, ParamsValue>()
  private readonly queryValues = new Map<string, Value>()

  constructor(
    readonly program: DataflowProgram,
    readonly site: (node: Node) => Site,
    readonly entry: Node,
    readonly opts: AnalysisInput,
    readonly enabled: ReadonlySet<Rule>,
    readonly decisions: Decisions,
    routeOptions: RouteOptions,
    predecessor: boolean,
    readonly concreteInput: string | undefined,
    readonly inputBindings: Readonly<Record<string, string>>
  ) {
    const base = routeOptions.base ?? new URL("https://page.invalid/screenproof")
    this.queue = new Scheduler(decisions, Math.min(opts.maxStates ?? 160, 160), opts.signal)
    this.vm = new VM(program, this.queue, this, site, 6000)
    this.navigation = new Navigation(routeOptions, decisions, this.rows, this.issues, enabled.has(NAVIGATION))
    this.history = new History(this.queue, base, predecessor, historyRate(opts), site, this.rows, this.issues, enabled.has(HISTORY))
    this.forms = new Forms(this.rows, this.issues, enabled.has(FORM))
    this.blob = new BlobStore(base.origin, this.rows, this.issues, enabled.has(BLOB))
    this.dom = new DOM(
      () => this.vm,
      this.navigation,
      this.blob,
      this.forms,
      site(entry),
      site,
      () => this.history.href
    )
    this.render = new RenderModel(this.vm, this.dom, () => this.userTasks())
    this.globals()
  }

  global(name: string, node: Node): Value {
    if (this.globalValues.has(name)) return this.globalValues.get(name)
    throw new Boundary(`The external binding '${name}' is not in the modeled browser environment.`, node)
  }

  async namespace(node: Identifier): Promise<Value | undefined> {
    const { ts, checker } = this.program
    const symbol = await checker.getSymbolAtLocation(node)
    const decl = symbol?.declarations?.[0]
    if (decl === undefined) return undefined
    const imported = ts.isImportSpecifier(decl) ? decl.parent.parent.parent : ts.isNamespaceImport(decl) ? decl.parent.parent : ts.isImportClause(decl) ? decl.parent : undefined
    if (!imported || !ts.isImportDeclaration(imported) || !ts.isStringLiteralLike(imported.moduleSpecifier)) return undefined
    if (imported.moduleSpecifier.text !== "react") return undefined
    return ts.isImportSpecifier(decl) && (decl.propertyName ?? decl.name).text !== "default" ? this.render.hook((decl.propertyName ?? decl.name).text) : this.react
  }

  compare(left: Value, right: Value, node: Node): boolean | undefined {
    return this.navigation.compare(left, right, node)
  }

  instanceOf(value: Value, target: Value, node: Node): boolean {
    if (target === this.globalValues.get("HTMLElement") || target === this.globalValues.get("Element")) return value instanceof ElementValue && value.tag !== "#document"
    if (target === this.globalValues.get("HTMLFormElement")) return value instanceof ElementValue && value.tag === "form"
    if (target === this.globalValues.get("HTMLAnchorElement")) return value instanceof ElementValue && value.tag === "a"
    if (target === this.globalValues.get("HTMLImageElement") || target === this.globalValues.get("Image")) return value instanceof ElementValue && value.tag === "img"
    if (target === this.globalValues.get("URL")) return value instanceof ParsedURL
    if (target === this.globalValues.get("Blob")) return value instanceof BlobValue || (value instanceof RecordValue && value.type === "FetchedBlob")
    if (target === this.globalValues.get("Promise")) return value instanceof BrowserPromise
    if (target === this.globalValues.get("Request")) return value instanceof RecordValue && value.type === "Request"
    if (target === this.globalValues.get("Event")) return value instanceof EventValue
    if (target === this.globalValues.get("Set")) return value instanceof SetValue
    throw new Boundary("The instanceof target is outside the native prototype model.", node)
  }

  private globals(): void {
    const entries: Record<string, Value> = {
      undefined,
      NaN,
      Infinity,
      window: this.dom.window,
      self: this.dom.window,
      globalThis: this.dom.window,
      history: this.historyObject,
      location: this.location,
      document: this.dom.document,
      origin: new URL(this.history.href).origin,
      fetch: new Native("fetch", async (args, node) => this.dom.resources.fetch(args, node)),
      open: new Native("window.open", async ([url], node) => {
        if (url !== undefined && url !== "") this.route(url, "window.open", node)
        return null
      }),
      Image: new Native("Image", async (_args, node) => {
        if (!this.vm.ts.isNewExpression(node)) throw new JavaScriptThrow(undefined, "TypeError")
        return this.dom.element("img", this.site(node), node)
      }),
      Blob: new Native("Blob", async ([parts], node) => {
        if (!this.vm.ts.isNewExpression(node)) throw new JavaScriptThrow(undefined, "TypeError")
        if (parts !== undefined && (!Array.isArray(parts) || parts.some((part) => !(part instanceof BlobValue) && typeof part === "object" && part !== null)))
          throw new Boundary("Blob parts need a modeled iterable without object coercions.", node)
        return new BlobValue()
      }),
      URL: new Native("URL", async (args, node) => {
        if (!this.vm.ts.isNewExpression(node)) throw new JavaScriptThrow(undefined, "TypeError")
        const url = this.parseURL(args, node)
        if (url === undefined) throw new JavaScriptThrow(undefined, "TypeError")
        return url
      }),
      URLSearchParams: new Native("URLSearchParams", async ([input], node) => {
        if (!this.vm.ts.isNewExpression(node)) throw new JavaScriptThrow(undefined, "TypeError")
        if (input instanceof ParamsValue) return input.clone()
        if (input instanceof QueryString) return new ParamsValue(new URLSearchParams(), input.parameter)
        return new ParamsValue(new URLSearchParams(input === undefined ? "" : this.navigation.text(input, node)))
      }),
      Set: new Native("Set", async ([values], node) => {
        if (!this.vm.ts.isNewExpression(node)) throw new JavaScriptThrow(undefined, "TypeError")
        if (values !== undefined && values !== null && !Array.isArray(values) && typeof values !== "string") throw new Boundary("Set construction needs a modeled iterable.", node)
        return new SetValue(values == null ? [] : typeof values === "string" ? Array.from(values) : values)
      }),
      Promise: new Native("Promise", async ([executor], node) => await this.newPromise(executor, node)),
      BlobEvent: new Native("BlobEvent", async (_args, node) => {
        throw new Boundary("BlobEvent construction is outside this page projection.", node)
      }),
      Event: new Native("Event", async (args, node) => this.newEvent(args, node)),
      SubmitEvent: new Native("SubmitEvent", async (args, node) => this.newEvent(args, node)),
      MouseEvent: new Native("MouseEvent", async (args, node) => this.newEvent(args, node)),
      PopStateEvent: new Native("PopStateEvent", async (args, node) => this.newEvent(args, node)),
      AbortController: new Native("AbortController", async (_args, node) => {
        if (!this.vm.ts.isNewExpression(node)) throw new JavaScriptThrow(undefined, "TypeError")
        const signal = new EventSignal()
        return functionObject("AbortController", {
          signal,
          abort: new Native("AbortController.abort", async ([reason], at) => {
            if (signal.aborted) return undefined
            signal.fields.set("reason", reason)
            signal.aborted = true
            for (const subscriber of signal.subscribers) subscriber()
            signal.subscribers.clear()
            await this.dom.events.dispatch(signal, new EventValue("abort", false, false), at)
            return undefined
          }),
        })
      }),
      Request: new Native("Request", async (args, node) => {
        if (!this.vm.ts.isNewExpression(node)) throw new JavaScriptThrow(undefined, "TypeError")
        return this.dom.resources.request(args, node)
      }),
      HTMLFormElement: functionObject("HTMLFormElement constructor", {
        prototype: functionObject(
          "HTMLFormElement prototype",
          Object.fromEntries(["submit", "requestSubmit", "checkValidity", "reportValidity"].map((key) => [key, this.dom.formMethod(key)]))
        ),
      }),
      HTMLElement: functionObject("HTMLElement constructor", {}),
      Element: functionObject("Element constructor", {}),
      HTMLAnchorElement: functionObject("HTMLAnchorElement constructor", {}),
      HTMLImageElement: functionObject("HTMLImageElement constructor", {}),
      FormData: new Native("FormData", async (_args, node) => {
        if (!this.vm.ts.isNewExpression(node)) throw new JavaScriptThrow(undefined, "TypeError")
        return new RecordValue("FormData")
      }),
      String: new Native("String", async ([input], node) => (input === undefined ? "" : this.navigation.text(input, node))),
      Boolean: new Native("Boolean", async ([input]) => Boolean(input)),
      Number: new Native("Number", async ([input], node) => (input === undefined ? 0 : Number(asPrimitive(input, node)))),
      Error: new Native("Error", async ([message], node) => functionObject("Error", { message: message === undefined ? "" : this.navigation.text(message, node), name: "Error" })),
      Object: functionObject("Object", { is: new Native("Object.is", async ([a, b], node) => this.compare(a, b, node) ?? Object.is(a, b)) }),
      Array: functionObject("Array", { isArray: new Native("Array.isArray", async ([array]) => Array.isArray(array)) }),
      JSON: functionObject("JSON", {
        stringify: new Native("JSON.stringify", async ([value, replacer, space], node) => {
          if (replacer !== undefined && replacer !== null) throw new Boundary("JSON replacer behavior has no browser lowering.", node)
          try {
            return JSON.stringify(jsonValue(value, node), undefined, typeof space === "string" || typeof space === "number" ? space : undefined)
          } catch (error) {
            if (error instanceof Boundary || error instanceof JavaScriptThrow) throw error
            throw new JavaScriptThrow(undefined, "TypeError")
          }
        }),
      }),
      Date: functionObject("Date", { now: new Native("Date.now", async () => this.queue.now) }),
      performance: functionObject("Performance", { now: new Native("performance.now", async () => this.queue.now) }),
      console: functionObject("Console", Object.fromEntries(["log", "warn", "info", "error", "debug"].map((name) => [name, new Native(`console.${name}`, async () => undefined)]))),
    }
    for (const [name, value] of Object.entries(entries)) this.globalValues.set(name, value)
    for (const key of timers) this.globalValues.set(key, new Native(key, async (args, node) => this.timer(key, args, node)))
    for (const key of globalEvents) this.globalValues.set(key, new Native(key, async (args, node) => await this.dom.events.invoke(this.dom.window, key, args, node)))
    this.urlMembers.set(
      "createObjectURL",
      new Native("URL.createObjectURL", async ([value], node) => {
        if (!(value instanceof BlobValue) && !(value instanceof RecordValue && value.type === "FetchedBlob")) throw new JavaScriptThrow(undefined, "TypeError")
        return this.blob.create(this.site(node), this.queue.now)
      })
    )
    this.urlMembers.set(
      "revokeObjectURL",
      new Native("URL.revokeObjectURL", async ([value], node) => {
        this.blob.revoke(this.navigation.text(value, node), this.site(node), this.queue.now)
        return undefined
      })
    )
    this.urlMembers.set("canParse", new Native("URL.canParse", async (args, node) => this.parseURL(args, node) !== undefined))
    this.urlMembers.set("parse", new Native("URL.parse", async (args, node) => this.parseURL(args, node) ?? null))
    this.promiseMembers.set("resolve", new Native("Promise.resolve", async ([value]) => this.queue.fulfilled(value)))
    this.promiseMembers.set(
      "reject",
      new Native("Promise.reject", async ([value]) => {
        const promise = new BrowserPromise()
        this.queue.settle(promise, value, true)
        return promise
      })
    )
  }

  private parseURL(args: readonly Value[], node: Node): ParsedURL | undefined {
    const base = args[1] === undefined ? undefined : this.navigation.text(args[1], node)
    if (base !== undefined) {
      try {
        new URL(base)
      } catch {
        return undefined
      }
    }
    return this.navigation.parse(args[0], base, node)
  }

  private async newPromise(executor: Value, node: Node): Promise<BrowserPromise> {
    if (!this.vm.ts.isNewExpression(node) || !isCallable(executor)) throw new JavaScriptThrow(undefined, "TypeError")
    const result = new BrowserPromise()
    let complete = false
    const settle = (value: Value, rejected: boolean): void => {
      if (complete) return
      complete = true
      this.queue.settle(result, value, rejected)
    }
    const resolve = new Native("promise resolve", async ([value]) => {
      settle(value, false)
      return undefined
    })
    const reject = new Native("promise reject", async ([value]) => {
      settle(value, true)
      return undefined
    })
    try {
      await this.vm.invoke(executor, [resolve, reject], node)
    } catch (error) {
      if (!(error instanceof JavaScriptThrow)) throw error
      settle(error.value, true)
    }
    return result
  }

  private newEvent([type, options]: readonly Value[], node: Node): EventValue {
    if (!this.vm.ts.isNewExpression(node)) throw new JavaScriptThrow(undefined, "TypeError")
    const fields = options instanceof RecordValue ? options.fields : undefined
    const event = new EventValue(String(asPrimitive(type, node)), Boolean(fields?.get("bubbles")), Boolean(fields?.get("cancelable")))
    if (fields?.has("state")) event.fields.set("state", fields.get("state"))
    if (fields?.has("submitter")) event.fields.set("submitter", fields.get("submitter"))
    return event
  }

  private timer(key: string, args: readonly Value[], node: Node): Value {
    const [callback, delay] = args
    if (key === "clearTimeout" || key === "cancelAnimationFrame") {
      this.queue.cancel(Number(asPrimitive(callback, node)))
      return undefined
    }
    if (!isCallable(callback)) throw new Boundary("A timer or microtask needs a resolved callback.", node)
    if (key === "queueMicrotask") {
      this.queue.microtask("queueMicrotask callback", async () => await this.vm.invoke(callback, [], node))
      return undefined
    }
    if (key === "requestAnimationFrame") return this.queue.task("frame", 16, "animation frame", async () => await this.vm.invoke(callback, [this.queue.now], node, this.dom.window))
    return this.queue.task("timer", clockDelay(delay, node), "timer callback", async () => await this.vm.invoke(callback, args.slice(2), node, this.dom.window))
  }

  private route(value: Value, channel: string, node: Node): void {
    const policyBase = this.dom.policyBase
    this.navigation.observe(value, channel, this.site(node), node, policyBase)
    const base = this.dom.effectiveBase
    if (this.navigation.parse(value, base, node) === undefined) throw new JavaScriptThrow(undefined, "SyntaxError")
  }

  async read(receiver: Value, key: string, node: Node): Promise<{ value: Value } | undefined> {
    if (receiver === this.historyObject) {
      if (key === "length") return { value: this.history.length }
      if (key === "state") return { value: this.history.currentState }
      if (key === "pushState" || key === "replaceState")
        return {
          value: new Native(`history.${key}`, async (args, at, self) => {
            if (self !== receiver || args.length < 2) throw new JavaScriptThrow(undefined, "TypeError")
            const href = args[2] === undefined || args[2] === null ? undefined : this.navigation.text(args[2], at)
            this.history.write(key === "pushState" ? "Push" : "Replace", args[0], href, at)
            return undefined
          }),
        }
      if (key === "back" || key === "forward" || key === "go")
        return {
          value: new Native(`history.${key}`, async ([delta], at, self) => {
            if (self !== receiver) throw new JavaScriptThrow(undefined, "TypeError")
            const n = key === "back" ? -1 : key === "forward" ? 1 : Math.trunc(Number(asPrimitive(delta, at)) || 0)
            this.queue.task("history", 0, `programmatic history traversal ${n}`, async () => await this.history.go(n, this.dispatchPopstate(at)), {})
            return undefined
          }),
        }
      if (key === "scrollRestoration") return { value: receiver.fields.get(key) ?? "auto" }
    }
    if (receiver === this.location) {
      if (locationFields.has(key)) {
        if (this.enabled.has(NAVIGATION) && this.navigation.options.base === undefined)
          throw new Boundary("Location fields need an explicit baseUrl in the declared navigation policy.", node)
        const current = new URL(this.history.href)
        if (key === "search" && this.enabled.has(NAVIGATION) && this.history.ambientQuery && current.search === "")
          return { value: new QueryString("ambient-query", (parameter) => this.query(parameter)) }
        return { value: current[key as "href"] }
      }
      if (key === "assign" || key === "replace")
        return {
          value: new Native(`location.${key}`, async ([value], site, self) => {
            if (self !== receiver) throw new JavaScriptThrow(undefined, "TypeError")
            this.route(value, `location.${key}`, site)
            return undefined
          }),
        }
      if (key === "toString") return { value: new Native("location.toString", async () => this.history.href) }
    }
    if (receiver instanceof ParsedURL) {
      if (key === "toString" || key === "toJSON")
        return {
          value: new Native(`URL.${key}`, async (_args, at, self) => {
            if (self !== receiver) throw new JavaScriptThrow(undefined, "TypeError")
            return this.navigation.read(receiver, "href", at)
          }),
        }
      if (key === "searchParams" && receiver.url !== undefined) {
        const args = this.params.get(receiver) ?? new ParamsValue(receiver.url.searchParams)
        this.params.set(receiver, args)
        return { value: args }
      }
      return { value: this.navigation.read(receiver, key, node) }
    }
    if (receiver === this.dom.window && (this.globalValues.has(key) || globalAliases.has(key) || windowLocations.has(key))) return { value: this.global(key, node) }
    if (receiver === this.dom.document && (key === "location" || key === "URL")) return { value: key === "URL" ? this.history.href : this.location }
    if (receiver === this.dom.document && key === "defaultView") return { value: this.dom.window }
    if (receiver === this.globalValues.get("URL") && this.urlMembers.has(key)) return { value: this.urlMembers.get(key) }
    if (receiver === this.globalValues.get("Promise") && this.promiseMembers.has(key)) return { value: this.promiseMembers.get(key) }
    if (receiver === this.react) {
      const hook = this.render.hook(key)
      if (hook !== undefined) return { value: hook }
    }
    if (receiver instanceof EventValue) return this.dom.events.read(receiver, key)
    if (receiver instanceof EventSignal && key === "aborted") return { value: receiver.aborted }
    return this.dom.resources.read(receiver, key, node) ?? this.dom.get(receiver, key, node)
  }

  async write(receiver: Value, key: string, value: Value, node: Node): Promise<boolean> {
    if (receiver instanceof ParsedURL) {
      this.navigation.write(receiver, key, value, node)
      return true
    }
    if ((receiver === this.location && key === "href") || ((receiver === this.dom.window || receiver === this.dom.document) && key === "location")) {
      this.route(value, receiver === this.location ? "location.href" : `${receiver.type.toLowerCase()}.location`, node)
      return true
    }
    if (receiver === this.historyObject && key === "scrollRestoration") {
      receiver.fields.set(key, value)
      return true
    }
    if (receiver === this.dom.window && this.globalValues.has(key)) throw new Boundary(`Page code replaces the browser global '${key}'.`, node)
    return this.dom.set(receiver, key, value, node)
  }

  queryEvidence(): Readonly<Record<string, unknown>> {
    return Object.fromEntries([...this.queryValues].map(([key, value]) => [key, value instanceof ProjectedInput ? { domain: "all JavaScript strings" } : value]))
  }

  private query(name: string): Value {
    if (this.queryValues.has(name)) return this.queryValues.get(name)
    const present = this.concreteInput !== undefined || this.decisions.select(2, `document query key '${name}' is present`) === 0
    const value = present ? (this.inputBindings[`query:${name}`] ?? this.concreteInput ?? new ProjectedInput(`query:${name}`, `location.search[${name}]`)) : null
    this.queryValues.set(name, value)
    return value
  }

  private dispatchPopstate(node: Node): (state: Value) => Promise<unknown> {
    return async (state) => {
      const event = new EventValue("popstate", false, false)
      event.fields.set("state", state)
      await this.dom.events.dispatch(this.dom.window, event, node)
    }
  }

  userTasks(): void {
    this.dom.userTasks(this.entry, this.enabled.has(FORM), this.enabled.has(NAVIGATION) || this.enabled.has(BLOB))
  }

  backTasks(): void {
    if (!this.enabled.has(HISTORY)) return
    const back = async (): Promise<void> => await this.history.go(-1, this.dispatchPopstate(this.entry), true)
    const first = async (): Promise<void> => {
      if (!this.dom.window.listens("popstate")) return
      await back()
      if (this.decisions.select(2, "Back cadence relative to the handler's queued work") === 0) this.queue.task("user", 0, "second Back traversal", back, {})
      else this.queue.onIdle("second Back after pending browser jobs", back)
    }
    if (this.dom.window.listens("popstate")) this.queue.task("user", 0, "first Back traversal", first, {})
    else this.queue.onIdle("first Back after registration", first)
  }

  async cleanup(): Promise<void> {
    await this.render.cleanup()
    if (this.dom.window.listens("pagehide")) await this.dom.events.dispatch(this.dom.window, new EventValue("pagehide", false, false), this.entry)
    await this.queue.drain()
  }

  finish(): void {
    this.history.finish()
    this.blob.finish()
  }
}
