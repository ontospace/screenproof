import { webError } from "./model"
import type { Node } from "../../../lang/ts"
import { Boundary } from "../nav/model"
import { Native, ParsedURL, RecordValue, asPrimitive, type Value } from "../nav/values"
import { observeMemory } from "./cookies"
import { Payment, field, type PolicyHost } from "./host"
import { HeadersValue, resolvedUrl } from "./network"
import { record, requiresNew } from "./runtime"
import { capabilityCheck } from "./sandbox"
import { TrustedValue } from "./trusted"

const eventMethods = new Set(["addEventListener", "removeEventListener", "dispatchEvent"])
const timers = new Set(["setTimeout", "setInterval", "clearTimeout", "clearInterval", "queueMicrotask"])
const eventClasses = new Set(["Event", "MouseEvent", "PointerEvent", "KeyboardEvent", "PageTransitionEvent", "CustomEvent"])

export const installGlobals = (host: PolicyHost): void => {
  const root = host.dom.root
  const abstract = (name: string): Native =>
    new Native(name, async () => {
      throw webError("TypeError")
    })
  const globals: Readonly<Record<string, Value>> = {
    window: root.window,
    self: root.window,
    globalThis: root.window,
    document: root.document,
    location: root.location,
    top: host.dom.top,
    parent: host.dom.top,
    navigator: host.navigator,
    Promise: host.runtime.promise,
    undefined,
    NaN,
    Infinity,
    String: new Native("String", async (args, node) => {
      if (host.vm.ts.isNewExpression(node)) throw new Boundary("String wrapper objects need their primitive conversion methods.", node)
      const part = args[0]
      return args.length === 0 ? "" : part instanceof TrustedValue ? part.text : String(asPrimitive(part, node))
    }),
    Boolean: new Native("Boolean", async ([part], node) => {
      if (host.vm.ts.isNewExpression(node)) throw new Boundary("Boolean wrapper objects need their primitive conversion methods.", node)
      return Boolean(part)
    }),
    Number: new Native("Number", async (args, node) => {
      if (host.vm.ts.isNewExpression(node)) throw new Boundary("Number wrapper objects need their primitive conversion methods.", node)
      return args.length === 0 ? 0 : Number(asPrimitive(args[0], node))
    }),
    Error: new Native("Error", async ([message], node) => record("Error", { name: "Error", message: message === undefined ? "" : String(asPrimitive(message, node)) })),
    console: record("Console", Object.fromEntries(["log", "warn", "info", "error", "debug"].map((name) => [name, new Native(`console.${name}`, async () => undefined)]))),
    performance: record("Performance", { now: new Native("performance.now", async () => host.queue.now) }),
    Date: record("Date", { now: new Native("Date.now", async () => host.queue.now) }),
    Object: record("Object", { is: new Native("Object.is", async ([a, b]) => Object.is(a, b)) }),
    Element: abstract("Element"),
    HTMLElement: abstract("HTMLElement"),
    HTMLInputElement: abstract("HTMLInputElement"),
    HTMLSelectElement: abstract("HTMLSelectElement"),
    TrustedHTML: abstract("TrustedHTML"),
    TrustedScript: abstract("TrustedScript"),
    TrustedScriptURL: abstract("TrustedScriptURL"),
    fetch: new Native("fetch", async (args, node) => host.network.fetch(args, node)),
    Headers: new Native("Headers", async ([input], node) => {
      requiresNew(host, node)
      return new HeadersValue(input, node)
    }),
    Request: new Native("Request", async (args, node) => {
      requiresNew(host, node)
      return host.network.request(args, node)
    }),
    Response: new Native("Response", async (args, node) => {
      requiresNew(host, node)
      return host.network.response(args, node)
    }),
    WebSocket: new Native("WebSocket", async (args, node) => {
      requiresNew(host, node)
      return host.network.socket(args, node)
    }),
    SharedArrayBuffer: new Native("SharedArrayBuffer", async ([size, options], node) => {
      requiresNew(host, node)
      if (!observeMemory(host, host.options.exposure, host.options.isolation, node)) throw webError("TypeError")
      if (typeof size === "bigint") throw webError("TypeError")
      const bytes = Number(asPrimitive(size, node))
      if (options !== undefined || bytes > 2_147_483_647) throw new Boundary("Growable or very large shared memory needs a bounded allocator profile.", node)
      if (bytes < 0 || (!Number.isFinite(bytes) && !Number.isNaN(bytes))) throw webError("RangeError")
      return record("SharedArrayBuffer", { byteLength: Number.isNaN(bytes) ? 0 : Math.trunc(bytes) })
    }),
    open: new Native("window.open", async (args, node, self) => host.open(host.windowSelf(self, node), args, node)),
    alert: new Native("window.alert", async (_args, node, self) => {
      const realm = host.windowSelf(self, node)
      capabilityCheck(host, realm.layers, "Modals", "window.alert", node)
      return undefined
    }),
    eval: new Native("eval", async ([input], node) => await host.runtime.eval(input, node)),
    URL: new Native("URL", async ([input, base], node) => {
      requiresNew(host, node)
      const origin = base === undefined ? undefined : resolvedUrl(base, undefined, node)
      return new ParsedURL(resolvedUrl(input, origin, node))
    }),
    Blob: new Native("Blob", async ([parts, options], node) => {
      requiresNew(host, node)
      if (parts !== undefined && !Array.isArray(parts)) throw webError("TypeError")
      if (Array.isArray(parts) && parts.some((part) => typeof part !== "string")) throw new Boundary("The local Blob projection supports string parts.", node)
      const type = String(asPrimitive(field(options, "type") ?? "", node)).toLowerCase()
      return record("Blob", { body: parts?.join("") ?? "", type })
    }),
    ClipboardItem: new Native("ClipboardItem", async ([entries], node) => {
      requiresNew(host, node)
      if (!(entries instanceof RecordValue) || entries.type !== "Object" || entries.fields.size === 0) throw webError("TypeError")
      return record("ClipboardItem", { entries })
    }),
    PaymentRequest: new Native("PaymentRequest", async ([methods, details], node) => host.paymentRequest(methods, details, node)),
    AbortController: new Native("AbortController", async (_args, node) => host.abortController(node)),
  }
  for (const [name, value] of Object.entries(globals)) host.globals.set(name, value)
  for (const key of timers) host.globals.set(key, new Native(key, async (args, node) => await host.runtime.timer(key, args, node)))
  for (const key of eventMethods)
    host.globals.set(
      key,
      new Native(key, async (args, node, self) => {
        return await host.eventCall(self === undefined || self === null ? root.window : self, key, args, node)
      })
    )
  for (const key of eventClasses) host.globals.set(key, new Native(key, async ([name, init], node) => host.eventValue(key, name, init, node)))
}

export const staticMember = (host: PolicyHost, target: Value, key: string, node: Node): { value: Value } | undefined => {
  if (target === host.runtime.promise) return { value: host.nativeMember(host.runtime.promise, key, () => host.runtime.promiseMethod(key)) }
  if (target === host.globals.get("WebSocket")) {
    const state = ["CONNECTING", "OPEN", "CLOSING", "CLOSED"].indexOf(key)
    return { value: state < 0 ? undefined : state }
  }
  if (target === host.globals.get("URL") && key === "createObjectURL")
    return {
      value: new Native("URL.createObjectURL", async ([blob], node) => {
        if (!(blob instanceof RecordValue) || blob.type !== "Blob") throw webError("TypeError")
        const origin = host.dom.root.origin
        if (origin === undefined) throw new Boundary("Creating a Blob URL needs the document origin.", node)
        const url = `blob:${origin}/screenproof-${++host.nextBlob}`
        host.blobs.set(url, String(blob.fields.get("body") ?? ""))
        return url
      }),
    }
  if (target === host.globals.get("URL") && key === "revokeObjectURL")
    return {
      value: new Native("URL.revokeObjectURL", async ([url], node) => {
        host.blobs.delete(String(asPrimitive(url, node)))
        return undefined
      }),
    }
  if (target === host.navigator) {
    if (key === "clipboard") return { value: host.clipboard }
    if (key === "userActivation") return { value: host.activationObject }
  }
  if (target === host.activationObject) {
    if (key === "isActive") return { value: host.activation(host.dom.root).isActive(node) }
    if (key === "hasBeenActive") return { value: host.activation(host.dom.root).hasBeenActive }
  }
  if (target === host.clipboard && (key === "write" || key === "writeText"))
    return {
      value: new Native(`Clipboard.${key}`, async ([value], at, self) => {
        if (self !== host.clipboard) throw webError("TypeError")
        if (key === "write" && (!Array.isArray(value) || value.some((item) => !(item instanceof RecordValue) || item.type !== "ClipboardItem")))
          return host.runtime.apiResult(false, "TypeError", "navigator.clipboard.write", at)
        if (key === "writeText") asPrimitive(value, at)
        return host.runtime.apiResult(host.gate(host.dom.root, "navigator.clipboard.write", at), "NotAllowedError", "navigator.clipboard.write", at)
      }),
    }
  if (target instanceof Payment && key === "show")
    return {
      value: new Native("PaymentRequest.show", async ([details], at, self) => {
        if (!(self instanceof Payment)) throw webError("TypeError")
        if (details !== undefined) throw new Boundary("Payment details updates need their own completion profile.", at)
        if (!host.gate(host.dom.root, "PaymentRequest.show", at)) return host.runtime.apiResult(false, "SecurityError", "PaymentRequest.show", at)
        if (self.shown) return host.runtime.apiResult(false, "InvalidStateError", "PaymentRequest.show", at)
        self.shown = true
        return host.runtime.apiResult(false, "AbortError", "PaymentRequest.show", at)
      }),
    }
  return undefined
}
