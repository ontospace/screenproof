import { URL } from "node:url"
import type { Identifier, Node } from "../../../lang/ts"
import type { CssDocument } from "../../../extract/css/document"
import type { AnalysisInput } from "../../../kernel/analysis"
import type { DataflowProgram } from "../../../verify/ts-dataflow"
import { resolveLocalTsImport } from "../../../verify/ast-utils"
import { Events, EventSignal, EventTargetValue, EventValue } from "../nav/events"
import { Boundary, type Decisions } from "../nav/model"
import { Scheduler } from "../nav/schedule"
import { BrowserPromise, Native, ParsedURL, RecordValue, asPrimitive, type Value } from "../nav/values"
import type { Host } from "../nav/vm"
import { Activation } from "./activation"
import { isolated, memoryExposed, observeCookie, observeMemory } from "./cookies"
import { PolicyDom, isElement } from "./dom"
import { type Element, type Realm, readyEvents } from "./dom-tree"
import { Lifecycle } from "./lifecycle"
import { webError, COOKIE, type Issue, type Observation, type PolicySink, type Rule, type SiteOf } from "./model"
import { Network, ResponseValue, SocketValue, resolvedUrl } from "./network"
import type { ActivationApi, PolicyOptions } from "./options"
import { record, requiresNew, Runtime } from "./runtime"
import { capabilityCheck, openerCheck, openerFeatures, permits } from "./sandbox"
import { TrustedValue } from "./trusted"
import { installGlobals, staticMember } from "./globals"
import { PolicyVM } from "./flow"

const eventMethods = new Set(["addEventListener", "removeEventListener", "dispatchEvent"])
const windowNames = new Set(["window", "self", "globalThis"])

class LocalModule extends RecordValue {
  constructor(readonly path: string) {
    super("ModuleNamespace")
  }
}

export class Payment extends RecordValue {
  shown = false
  constructor() {
    super("PaymentRequest")
  }
}

const topOf = (realm: Realm): Realm => (realm.parent === undefined ? realm : topOf(realm.parent))

export const field = (value: Value, key: string): Value => (value instanceof RecordValue ? value.fields.get(key) : undefined)

const methodTarget = (node: Node, ts: DataflowProgram["ts"]): Node => {
  let expression = node
  for (
    let parent = expression.parent;
    parent &&
    (ts.isParenthesizedExpression(parent) ||
      ts.isNonNullExpression(parent) ||
      ts.isAsExpression(parent) ||
      ts.isTypeAssertionExpression(parent) ||
      ts.isSatisfiesExpression(parent));
    parent = expression.parent
  )
    expression = parent
  return expression
}

export class PolicyHost implements Host, PolicySink {
  readonly queue: Scheduler
  readonly vm: PolicyVM
  readonly dom: PolicyDom
  readonly events: Events
  readonly runtime: Runtime
  readonly network: Network
  readonly lifecycle: Lifecycle
  readonly rows: Observation[] = []
  readonly issues: Issue[] = []
  private readonly activationByRealm = new Map<Realm, Activation>()
  readonly globals = new Map<string, Value>()
  private readonly modules = new Map<string, LocalModule>()
  private readonly nativeMembers = new WeakMap<object, Map<string, Value>>()
  readonly clipboard = new RecordValue("Clipboard")
  readonly navigator = new RecordValue("Navigator")
  readonly activationObject = new RecordValue("UserActivation")
  nextBlob = 0
  readonly blobs = new Map<string, string>()

  constructor(
    readonly program: DataflowProgram,
    readonly options: PolicyOptions,
    readonly opts: AnalysisInput,
    readonly active: ReadonlySet<Rule>,
    readonly decisions: Decisions,
    readonly site: SiteOf,
    readonly anchor: Node,
    private readonly paths: ReadonlySet<string>,
    markup?: CssDocument
  ) {
    this.queue = new Scheduler(decisions, Math.min(opts.maxStates ?? 128, 256), opts.signal)
    this.vm = new PolicyVM(program, this.queue, this, site)
    this.lifecycle = new Lifecycle(options.bfcache, this)
    this.events = new Events(
      () => this.vm,
      (target) => this.dom.parents(target)
    )
    this.dom = new PolicyDom(
      () => this.vm,
      this,
      options,
      site,
      anchor,
      (target, key, callback, node) => this.setListener(target, key, callback, node),
      async (target, event, node) => await this.events.dispatch(target, event, node),
      (target, api, node) => this.elementApi(target, api, node),
      (target, url, node) => this.navigate(target, url, node),
      markup,
      (id) => this.blobs.get(id)
    )
    this.runtime = new Runtime(this)
    this.network = new Network(this.queue, decisions, options, this.lifecycle, async (target, event, node) => {
      await this.events.dispatch(target, event, node)
    })
    installGlobals(this)
  }

  observe(rule: Rule, node: Node, obligation: string, proposition: string, property: string, violation: string, model: Readonly<Record<string, unknown>>): void {
    if (this.active.has(rule))
      this.rows.push({ rule, site: this.site(node), obligation, proposition, property, violation, model: { ...model, controlFlow: this.vm.controlPath() } })
  }

  issue(rule: Rule, node: Node, reason: string): void {
    if (this.active.has(rule)) this.issues.push({ rule, site: this.site(node), reason })
  }

  activation(realm: Realm): Activation {
    const value = this.activationByRealm.get(realm) ?? new Activation(this.queue, this.options.activation, this, this.site)
    this.activationByRealm.set(realm, value)
    return value
  }

  grant(source: string): void {
    const root = this.dom.root
    for (const realm of this.dom.realms.values()) {
      if (realm === root || (topOf(realm) === root && realm.origin !== "null" && realm.origin !== undefined && realm.origin === root.origin)) this.activation(realm).grant(source)
    }
  }

  gate(realm: Realm, api: ActivationApi, node: Node, eligible = true, reachesGate = true): boolean {
    return this.activation(realm).access(
      api,
      node,
      eligible,
      () => {
        for (const [, candidate] of this.dom.realms) {
          if (candidate !== realm && topOf(candidate) === topOf(realm)) this.activation(candidate).spend(api)
        }
      },
      reachesGate
    )
  }

  nativeMember(receiver: object, key: string, create: () => Value): Value {
    const map = this.nativeMembers.get(receiver) ?? new Map<string, Value>()
    this.nativeMembers.set(receiver, map)
    if (!map.has(key)) map.set(key, create())
    return map.get(key)
  }

  global(name: string, node: Node): Value {
    if (name === "SharedArrayBuffer") return this.shared(node, true)
    if (name === "crossOriginIsolated") {
      const context = this.options.isolation
      if (context === undefined) throw new Boundary("Declare the effective crossOriginIsolated capability for this document.", node)
      return isolated(context)
    }
    if (name === "trustedTypes") {
      if (this.options.supportsTypes === undefined) throw new Boundary("Declare whether this browser exposes Trusted Types.", node)
      return this.options.supportsTypes ? this.dom.root.trusted.factory : undefined
    }
    const override = this.dom.root.window.fields
    if (override.has(name)) return override.get(name)
    if (this.globals.has(name)) return this.globals.get(name)
    throw new Boundary(`The external binding '${name}' is outside the local Web policy projection.`, node)
  }

  async namespace(node: Identifier): Promise<Value | undefined> {
    const { ts, checker } = this.program
    const declaration = (await checker.getSymbolAtLocation(node))?.declarations?.[0]
    if (declaration === undefined || !ts.isNamespaceImport(declaration)) return undefined
    const imported = declaration.parent.parent
    if (!ts.isImportDeclaration(imported) || !ts.isStringLiteralLike(imported.moduleSpecifier)) return undefined
    const path = resolveLocalTsImport(node.getSourceFile().fileName.slice(1), imported.moduleSpecifier.text, this.paths)
    if (path === undefined) return undefined
    const existing = this.modules.get(path)
    if (existing) return existing
    const module = new LocalModule(path)
    this.modules.set(path, module)
    return module
  }

  compare(): undefined {
    return undefined
  }

  instanceOf(value: Value, target: Value, node: Node): boolean {
    if (target === this.globals.get("Element") || target === this.globals.get("HTMLElement")) return isElement(value) && value.tag !== "#document"
    if (target === this.globals.get("HTMLInputElement")) return isElement(value) && value.tag === "input"
    if (target === this.globals.get("HTMLSelectElement")) return isElement(value) && value.tag === "select"
    if (target === this.globals.get("WebSocket")) return value instanceof SocketValue
    if (target === this.globals.get("Promise")) return value instanceof BrowserPromise
    if (target === this.globals.get("Response")) return value instanceof ResponseValue
    if (target === this.globals.get("TrustedHTML")) return value instanceof TrustedValue && value.kind === "Html"
    if (target === this.globals.get("TrustedScript")) return value instanceof TrustedValue && value.kind === "Script"
    if (target === this.globals.get("TrustedScriptURL")) return value instanceof TrustedValue && value.kind === "ScriptUrl"
    throw new Boundary("The instanceof target is outside the browser prototype projection.", node)
  }

  private shared(node: Node, implicit: boolean): Value {
    const { exposure, isolation } = this.options
    const ts = this.vm.ts
    const visible = exposure === undefined ? undefined : memoryExposed(exposure, isolation)
    const reference = methodTarget(node, ts)
    const parent = reference.parent
    const presenceProbe = parent !== undefined && ts.isTypeOfExpression(parent)
    const invocation = parent !== undefined && (ts.isCallExpression(parent) || ts.isNewExpression(parent)) && parent.expression === reference
    if (visible === false && presenceProbe) return undefined
    if (visible === undefined || (visible === false && (implicit || invocation))) {
      if (!observeMemory(this, exposure, isolation, node) && implicit) throw webError("ReferenceError")
      return undefined
    }
    if (!visible) return undefined
    return this.globals.get("SharedArrayBuffer")
  }

  windowSelf(self: Value, node: Node): Realm {
    if (self === undefined || self === null) return this.dom.root
    const realm = self instanceof EventTargetValue ? this.dom.realms.get(self) : undefined
    if (!realm) throw webError("TypeError")
    this.dom.realmAccess(realm, node)
    return realm
  }

  eventValue(key: string, name: Value, init: Value, node: Node): EventValue {
    requiresNew(this, node)
    const event = new EventValue(String(asPrimitive(name, node)), Boolean(field(init, "bubbles")), Boolean(field(init, "cancelable")))
    event.fields.set("isTrusted", false)
    if (key === "PageTransitionEvent") event.fields.set("persisted", Boolean(field(init, "persisted")))
    if (key === "CustomEvent") event.fields.set("detail", field(init, "detail") ?? null)
    return event
  }

  abortController(node: Node): RecordValue {
    requiresNew(this, node)
    const value = new EventSignal()
    let controller: RecordValue
    controller = record("AbortController", {
      signal: value,
      abort: new Native("AbortController.abort", async ([reason], at, self) => {
        if (self !== controller) throw webError("TypeError")
        if (!value.aborted) {
          value.aborted = true
          value.fields.set("reason", reason)
          await this.events.dispatch(value, new EventValue("abort", false, false), at)
        }
        return undefined
      }),
    })
    return controller
  }

  async eventCall(receiver: Value, key: string, args: readonly Value[], node: Node): Promise<Value> {
    if (!(receiver instanceof EventTargetValue)) throw webError("TypeError")
    const result = await this.events.invoke(receiver, key, args, node)
    if (args[0] === "unload" && this.dom.realms.has(receiver)) this.lifecycle.syncUnload(receiver, node)
    return result
  }

  private setListener(receiver: EventTargetValue, type: string, callback: Value, node: Node): void {
    this.events.set(receiver, type, callback)
    receiver.fields.set("on" + type, callback ?? null)
    if (type === "unload" && this.dom.realms.has(receiver)) this.lifecycle.syncUnload(receiver, node)
  }

  private elementApi(target: Element, method: string, node: Node): Value {
    if (method === "requestFullscreen") {
      const permission = this.options.activation.fullscreenAllowed
      if (permission === undefined) throw new Boundary("Declare whether fullscreen is permitted in the projected document.", node)
      const eligible = permission && target.connected && target.tag !== "dialog"
      const allowed = this.gate(target.owner, "Element.requestFullscreen", node, eligible, eligible)
      return this.runtime.apiResult(allowed, "TypeError", "Element.requestFullscreen", node)
    }
    if (target.attrs.has("disabled") || target.attrs.has("readonly")) throw webError("InvalidStateError")
    if (target.tag === "select" || !["file", "color"].includes(String(target.attrs.get("type") ?? "").toLowerCase())) {
      const same = this.dom.top === target.owner.window ? true : this.options.activation.pickerSameOrigin
      if (same === undefined) throw new Boundary("Declare whether this picker belongs to a top-origin document.", node)
      if (!same) throw webError("SecurityError")
    }
    const rendered = target.tag !== "select" ? true : target.connected ? this.options.activation.pickerRendered : false
    if (rendered === undefined) throw new Boundary("Declare whether the select picker is rendered.", node)
    const allowed = this.gate(target.owner, "showPicker", node, rendered)
    if (!allowed) throw webError(rendered ? "NotAllowedError" : "NotSupportedError")
    return undefined
  }

  paymentRequest(methods: Value, details: Value, node: Node): Payment {
    requiresNew(this, node)
    if (!this.options.activation.paymentSupported) throw new Boundary("Declare a supported PaymentRequest method and synthetic payment profile.", node)
    if (!Array.isArray(methods) || methods.length === 0 || methods.some((method) => typeof field(method, "supportedMethods") !== "string")) throw webError("TypeError")
    const amount = field(field(details, "total"), "amount")
    const value = field(amount, "value")
    const currency = field(amount, "currency")
    if (typeof value !== "string" || typeof currency !== "string" || currency.length !== 3 || !Number.isFinite(Number(value)) || +value < 0) throw webError("TypeError")
    return new Payment()
  }

  open(realm: Realm, [input, name, rawFeatures]: readonly Value[], node: Node): Value {
    const target = String(asPrimitive(name ?? "_blank", node)).toLowerCase() || "_blank"
    const url = input === undefined || input === "" ? new URL("about:blank") : resolvedUrl(input, realm.baseUrl ?? this.options.base, node)
    const featureString = String(asPrimitive(rawFeatures ?? "", node))
    if (target === "_self" || target === "_parent" || target === "_top") {
      if (target !== "_self" && realm.window !== this.dom.top) this.topNavigate(realm, url.href, node)
      else if (url.href !== "about:blank") this.navigate(realm, url.href, node)
      return realm.window
    }
    if (target !== "_blank") throw new Boundary("Opening a named browsing context needs its existing target and opener state.", node)
    if (!capabilityCheck(this, realm.layers, "Popups", "window.open", node)) return null
    if (!this.gate(realm, "window.open", node)) return null
    if (url.protocol === "blob:") throw new Boundary("The opener policy for this Blob URL needs its top-level site relation.", node)
    const isolated = openerCheck(this, this.options, target, url.href, featureString, node)
    const feature = openerFeatures(featureString)
    if (feature.noopener || feature.noreferrer) return null
    if (isolated === undefined && this.options.requireNoOpener) throw new Boundary("The requested popup opener policy is incomplete.", node)
    return this.dom.popup(realm, url, isolated ?? false, node).window
  }

  private navigate(realm: Realm, href: string, node: Node): void {
    const target = resolvedUrl(href, realm.url ?? this.options.base, node)
    if (realm.url === undefined || target.href.split("#")[0] !== realm.url.href.split("#")[0])
      throw new Boundary("Navigation into a different document needs that document's local execution plan.", node)
    realm.url.hash = target.hash
  }

  private topNavigate(realm: Realm, href: string, node: Node): void {
    const layers = realm.layers
    const activationMatters = layers !== undefined && !permits(layers, { topNavigation: false }) && permits(layers, { topNavigation: true })
    const active = activationMatters && this.activation(realm).isActive(node)
    if (!capabilityCheck(this, realm.layers, { topNavigation: active }, "top-level navigation", node)) throw webError("SecurityError")
    const target = resolvedUrl(href, this.options.base, node)
    if (this.options.base === undefined || this.options.base.href.split("#")[0] !== target.href.split("#")[0])
      throw new Boundary("Successful top-level navigation needs a local destination document.", node)
  }

  private readWindow(receiver: EventTargetValue, key: string, node: Node): { value: Value } | undefined {
    const realm = this.dom.realms.get(receiver)
    if (receiver === this.dom.top && realm === undefined && key === "location") return { value: this.dom.topLocation }
    if (realm === undefined) return undefined
    if (windowNames.has(key)) return { value: receiver }
    if (key === "top") return { value: realm.parent ? this.dom.top : realm.child ? receiver : this.dom.top }
    if (key === "parent") return { value: realm.parent?.window ?? (realm === this.dom.root ? this.dom.top : receiver) }
    if (key === "location") return { value: realm.location }
    this.dom.realmAccess(realm, node)
    if (key === "document") return { value: realm.document }
    if (key === "opener") return { value: realm.opener }
    if (key === "trustedTypes" && realm !== this.dom.root) return { value: this.options.supportsTypes ? realm.trusted.factory : undefined }
    if (key === "closed") return { value: false }
    if (realm === this.dom.root && (this.globals.has(key) || ["trustedTypes", "crossOriginIsolated"].includes(key))) {
      return { value: key === "SharedArrayBuffer" ? this.shared(node, false) : this.global(key, node) }
    }
    if (key === "open" || key === "alert") return { value: this.globals.get(key) }
    return undefined
  }

  async read(receiver: Value, key: string, node: Node): Promise<{ value: Value } | undefined> {
    if (receiver instanceof EventValue) return this.events.read(receiver, key)
    if (receiver instanceof EventTargetValue) {
      if (receiver.fields.has(key)) return { value: receiver.fields.get(key) }
      const window = this.readWindow(receiver, key, node)
      if (window !== undefined) return window
      if (eventMethods.has(key)) return { value: this.nativeMember(receiver, key, () => new Native(key, async (args, at, self) => await this.eventCall(self, key, args, at))) }
      const event = key.startsWith("on") ? key.slice(2) : ""
      if (readyEvents.has(event)) return { value: this.dom.eventTarget(receiver, key).fields.get(key) ?? null }
    }
    if (receiver instanceof LocalModule) return { value: await this.moduleMember(receiver, key, node) }
    if (receiver instanceof EventSignal && key === "aborted") return { value: receiver.aborted }
    const location = receiver instanceof RecordValue ? this.dom.locations.get(receiver) : undefined
    if (location || receiver === this.dom.topLocation) {
      if (key === "href") {
        if (!location) throw webError("SecurityError")
        this.dom.realmAccess(location, node)
        return { value: location.url?.href }
      }
      if (key === "assign" || key === "replace")
        return {
          value: new Native(`Location.${key}`, async ([href], at, self) => {
            if (self !== receiver) throw webError("TypeError")
            if (location) this.navigate(location, String(asPrimitive(href, at)), at)
            else this.topNavigate(this.dom.root, String(asPrimitive(href, at)), at)
            return undefined
          }),
        }
    }
    if (receiver instanceof ParsedURL && receiver.url && ["href", "origin", "protocol", "pathname", "hostname", "hash", "search"].includes(key))
      return { value: receiver.url[key as "href"] }
    for (const realm of this.dom.realms.values()) {
      const trusted = realm.trusted.read(receiver, key)
      if (trusted !== undefined) return trusted
    }
    return this.dom.read(receiver, key, node) ?? this.network.read(receiver, key, node) ?? staticMember(this, receiver, key, node)
  }

  async write(receiver: Value, key: string, value: Value, node: Node): Promise<boolean> {
    if (key === "href" && receiver === this.dom.topLocation && this.dom.top !== this.dom.root.window) {
      this.topNavigate(this.dom.root, String(asPrimitive(value, node)), node)
      return true
    }
    const location = receiver instanceof RecordValue ? this.dom.locations.get(receiver) : undefined
    if (location && (key === "href" || key === "hash")) {
      this.navigate(location, String(asPrimitive(value, node)), node)
      return true
    }
    if (receiver instanceof EventTargetValue && (this.dom.realms.has(receiver) || receiver instanceof SocketValue)) {
      const event = key.startsWith("on") ? key.slice(2) : ""
      if (readyEvents.has(event)) this.setListener(receiver, event, value, node)
      else if (key === "location" && receiver === this.dom.top) this.topNavigate(this.dom.root, String(asPrimitive(value, node)), node)
      else if (key === "location" && this.dom.realms.has(receiver)) this.navigate(this.dom.realms.get(receiver)!, String(asPrimitive(value, node)), node)
      else if (["crossOriginIsolated", "navigator", "document", "top", "parent"].includes(key))
        throw new Boundary("Assignment to a host accessor needs its Web IDL setter semantics.", node)
      else receiver.fields.set(key, value)
      return true
    }
    return await this.dom.write(receiver, key, value, node)
  }

  private async moduleMember(module: LocalModule, key: string, node: Node): Promise<Value> {
    const file = this.program.getSourceFile(module.path)
    const symbol = file === undefined ? undefined : await this.program.checker.getSymbolAtLocation(file)
    const binding = symbol === undefined ? undefined : (await this.program.checker.getExportsOfModule(symbol)).find((entry) => entry.getName() === key)
    if (binding === undefined) return undefined
    const resolved = (binding.flags & this.vm.ts.SymbolFlags.Alias) !== 0 ? await this.program.checker.getAliasedSymbol(binding) : binding
    const declaration = resolved.valueDeclaration
    if (declaration && "name" in declaration) {
      const name = declaration.name as Node
      if (this.vm.ts.isIdentifier(name)) return await this.vm.lookup(name, this.vm.frame(declaration.getSourceFile()))
    }
    throw new Boundary("The local module export lacks a modeled runtime binding.", node)
  }

  async inputEvents(): Promise<void> {
    for (const input of this.options.activation.inputs) {
      const target = this.dom.idTarget(input.target)
      if (target === undefined) throw new Boundary(`The declared input target '${input.target}' is unavailable.`, this.anchor)
      this.queue.task("user", input.delayMs, `trusted ${input.type} at ${input.target}`, async () => {
        if (input.activation) this.grant(`trusted input preceding ${input.type} at ${input.target}`)
        const event = new EventValue(input.type, true, true)
        event.fields.set("isTrusted", true)
        await this.events.dispatch(target, event, this.anchor)
      })
      await this.queue.drain()
    }
  }

  async pageShow(persisted: boolean): Promise<void> {
    const event = new EventValue("pageshow", false, false)
    event.fields.set("persisted", persisted)
    event.fields.set("isTrusted", true)
    await this.events.dispatch(this.dom.root.window, event, this.anchor)
  }

  async finishLifecycle(): Promise<void> {
    const recover = this.lifecycle.leaving()
    if (!this.options.bfcache.restore) return
    const hide = new EventValue("pagehide", false, false)
    hide.fields.set("persisted", recover)
    hide.fields.set("isTrusted", true)
    await this.events.dispatch(this.dom.root.window, hide, this.anchor)
    await this.queue.drain()
    if (recover) {
      this.queue.task("navigation", this.options.bfcache.awayMs ?? 0, "BFCache reactivation", async () => {
        this.network.applySocketRestoration()
        this.lifecycle.restore()
        await this.pageShow(true)
      })
      await this.queue.drain()
      this.lifecycle.finish()
    }
  }

  responseCookies(value: Value, entry: string, node: Node): void {
    if (!(value instanceof ResponseValue)) return
    const cookies = value.headers.entries.get("set-cookie")
    if (!cookies?.length) return
    if (!this.options.responseEntries.has(entry)) {
      this.issue(COOKIE, node, "Declare this entry in responseEntries to check its committed Set-Cookie values.")
      return
    }
    for (const cookie of cookies) observeCookie(this, this.options.cookie, cookie, node, "Set-Cookie", this.options.base, this.options.responseTopNavigation)
  }
}
