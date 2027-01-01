import type { Node, ParameterDeclaration } from "../../../lang/ts"
import { ModelLimit } from "./model-check"
import { ApiValue, JsThrow, ObjectValue, PromiseValue, objectProperty, UNMODELED, UnknownValue, type RuntimeContext, type RuntimeHooks, type Value } from "./runtime-values"

export const NETWORK_METHODS = new Set(["POST", "PUT", "PATCH", "DELETE"])
export const isTransport = (api: string): boolean => api === "fetch" || api.startsWith("axios.") || api === "axios" || api.startsWith("transport.")

export class Signal extends ObjectValue {
  constructor(readonly externallyControlled = false) {
    super("AbortSignal", { aborted: false })
  }
  get aborted(): boolean {
    return this.properties.get("aborted") === true
  }
  abort(reason: Value = abortError()): void {
    if (this.aborted) return
    this.properties.set("aborted", true)
    this.properties.set("reason", reason)
  }
}
export class Controller extends ObjectValue {
  readonly signal = new Signal()

  constructor() {
    super("AbortController")
    this.properties.set("signal", this.signal)
  }
}
export class ResponseValue extends ObjectValue {
  constructor(
    readonly origin: number,
    readonly payload: ObjectValue
  ) {
    super("Response", { ok: true, status: 200, ...Object.fromEntries(payload.properties) })
  }
}

export const abortError = (): ObjectValue => new ObjectValue("DOMException", { name: "AbortError", message: "The operation was aborted" })
export const networkError = (): ObjectValue => new ObjectValue("TypeError", { name: "TypeError", message: "Network failure" })

export interface NetworkRequest {
  readonly api: string
  readonly node: Node
  readonly method: string | undefined
  readonly signal: Signal | undefined
  readonly options: Value
}

interface NetworkHooks {
  readonly onController?: (controller: Controller, ctx: RuntimeContext) => void
  readonly onRequest?: (request: NetworkRequest, ctx: RuntimeContext) => void
  readonly onAbort?: (signal: Signal, ctx: RuntimeContext) => void
  readonly onFailure?: (reason: Value, ctx: RuntimeContext) => void
  readonly allowRejection?: boolean
}

const optionsOf = (api: string, args: readonly Value[]): Value => {
  if (api === "axios") return args[0]
  if (api.startsWith("axios.") && ["post", "put", "patch"].includes(api.split(".")[1]!)) return args[2]
  return args[1]
}

export const network = function (
  options: NetworkHooks = {}
): Omit<RuntimeHooks, "call"> & { readonly call: (api: ApiValue, args: readonly Value[], node: Node, ctx: RuntimeContext) => Value | typeof UNMODELED } {
  return {
    construct(api, _args, _node, ctx) {
      if (api.name === "AbortController") {
        const controller = new Controller()
        options.onController?.(controller, ctx)
        return controller
      }
      if (api.name === "Error" || api.name === "DOMException") return new ObjectValue(api.name, { name: api.name })
      return UNMODELED
    },
    read(recv, key) {
      if (recv instanceof Controller && key === "abort") return new ApiValue("AbortController.abort", recv)
      if (recv instanceof Signal && key === "throwIfAborted") return new ApiValue("AbortSignal.throwIfAborted", recv)
      if (recv instanceof ResponseValue && (key === "json" || key === "text")) return new ApiValue(`Response.${key}`, recv)
      return UNMODELED
    },
    call(api, args, node, ctx) {
      if (api.name === "AbortController.abort" && api.receiver instanceof Controller) {
        api.receiver.signal.abort(args[0])
        options.onAbort?.(api.receiver.signal, ctx)
        return undefined
      }
      if (api.name === "AbortSignal.throwIfAborted" && api.receiver instanceof Signal) {
        if (api.receiver.aborted) throw new JsThrow(api.receiver.properties.get("reason"))
        return undefined
      }
      if (api.receiver instanceof ResponseValue && (api.name === "Response.json" || api.name === "Response.text")) {
        const value = api.name === "Response.json" ? api.receiver.payload : String(api.receiver.origin)
        return new PromiseValue({ label: "consume response", kind: "task", resume: () => [{ label: "consumes response body", value }] }, value)
      }
      if (!isTransport(api.name)) return UNMODELED
      const config = optionsOf(api.name, args)
      const sigValue = objectProperty(config, "signal")
      if (sigValue !== undefined && !(sigValue instanceof Signal)) throw new ModelLimit(`Cannot resolve AbortSignal identity at line ${ctx.model.line(node)}.`)
      if (config instanceof UnknownValue) throw new ModelLimit(config.reason)
      const configuredMethod = objectProperty(config, "method")
      const method =
        typeof configuredMethod === "string"
          ? configuredMethod.toUpperCase()
          : configuredMethod !== undefined
            ? undefined
            : api.name.startsWith("axios.") || api.name.startsWith("transport.")
              ? api.name.split(".")[1]?.toUpperCase()
              : "GET"
      const signal = sigValue instanceof Signal ? sigValue : undefined
      options.onRequest?.({ api: api.name, node, method, signal, options: config }, ctx)
      const payload = new ObjectValue("Response payload", { token: `session-${ctx.actor}`, id: ctx.actor, value: `response-${ctx.actor}`, actor: ctx.actor })
      const response = new ResponseValue(ctx.actor, payload)
      const makeFailure = (reason: Value, label: string) => ({
        label,
        throws: true,
        get value() {
          options.onFailure?.(reason, ctx)
          return reason
        },
      })
      return new PromiseValue(
        {
          label: `${api.name} request`,
          kind: "task",
          resume: () => {
            if (signal?.aborted) return [makeFailure(signal.properties.get("reason"), "rejects with AbortError")]
            const success = { label: `${api.name} resolves`, value: response }
            return options.allowRejection === true ? [success, makeFailure(networkError(), `${api.name} rejects`)] : [success]
          },
        },
        response
      )
    },
  }
}

export const parameter = function (parameter: ParameterDeclaration, index: number, actor: number): Value {
  const type = parameter.type
  if (type?.getText() === "AbortSignal") return new Signal(true)
  if (type?.getText() === "number") return actor
  if (type?.getText() === "boolean") return new UnknownValue(`Boolean input ${parameter.name.getText()} requires additional input values.`)
  if (type?.getText() === "string") return `request-${actor}-${index}`
  return new UnknownValue(`Cannot determine input ${parameter.name.getText()} at its use.`)
}
