import type { Expression, FunctionLikeDeclaration, Node } from "../../../lang/ts"
import { ModelLimit, type Actor, type Observation } from "./model-check"
import { network, parameter } from "./network"
import { runtime } from "./runtime"
import { ApiValue, FunctionValue, JsThrow, ObjectValue, PromiseValue, runtimeHeap, UNMODELED, type Value } from "./runtime-values"
import type { SourceModel } from "./source"

export const SW_CODE = "sw-split-brain-chunk-skew"
export const AUTH_CODE = "cross-tab-auth-resurrection"
const MICROTASK = "microtask" as const
const done = (label: string, value: Value = undefined) => new PromiseValue({ label, kind: MICROTASK, resume: () => [{ label, value }] })

export const serviceWorkerScenario = function (model: SourceModel, install: Expression, activate: Expression, previous: string) {
  const observations: Observation[] = []
  let skipped = false
  let installed = false
  let claimed = false
  let activationStarted = false
  let previousAlive = true
  const ctx = runtime(
    model,
    runtimeHeap(),
    {
      read(receiver, key) {
        if (receiver instanceof ObjectValue && receiver.type === "ExtendableEvent" && key === "waitUntil") return new ApiValue("sw.waitUntil", receiver)
        return UNMODELED
      },
      async *call(api, args, node, context) {
        switch (api.name) {
          case "skipWaiting":
            skipped = true
            return done("waiting worker can activate")
          case "clients.claim":
            claimed = true
            return done("claims old page")
          case "caches.keys":
            return done("reads cache keys", [previous, "screenproof-older-cache", "screenproof-new-cache"])
          case "caches.open":
            if (args[0] === previous) previousAlive = true
            return done("opens cache", new ObjectValue("Cache"))
          case "caches.delete":
            if (typeof args[0] !== "string") throw new ModelLimit("Cannot resolve which Service Worker cache is deleted.")
            if (args[0] === previous) previousAlive = false
            return done("deletes cache", true)
          case "sw.waitUntil":
            return yield* context.wait(args[0], node)
          case "Promise.all": {
            if (!Array.isArray(args[0])) throw new ModelLimit("Cannot lower Promise.all with a dynamic iterable.")
            const result: Value[] = []
            for (const member of args[0]) result.push(yield* context.wait(member, node))
            return done("worker operations complete", result)
          }
          case "clients.matchAll":
            return done("enumerates open clients", [new ObjectValue("SWClient")])
          default:
            return UNMODELED
        }
      },
    },
    0
  )
  const actors: Actor[] = [
    {
      name: "New worker runs install",
      channel: "tab",
      async *run() {
        yield* ctx.invoke(yield* ctx.evaluate(install, ctx.ambientScope(install)), [new ObjectValue("ExtendableEvent")], install)
        installed = true
      },
    },
    {
      name: "New worker runs activate while old page remains open",
      channel: "tab",
      initiallyEnabled: () => installed && skipped,
      async *run() {
        activationStarted = true
        yield* ctx.invoke(yield* ctx.evaluate(activate, ctx.ambientScope(activate)), [new ObjectValue("ExtendableEvent")], activate)
      },
    },
    {
      name: "Old page requests a lazy chunk",
      channel: "http",
      initiallyEnabled: () => installed,
      run() {
        const missing = activationStarted && claimed && !previousAlive
        observations.push({
          code: SW_CODE,
          line: model.line(activate),
          actual: Number(missing),
          limit: 0,
          message: "A newly activated Service Worker claims a page and deletes its previous-version cache.",
          detail: missing
            ? `The old page relies on deleted cache ${JSON.stringify(previous)} and can receive a chunk 404.`
            : `The old page has not lost access to ${JSON.stringify(previous)}.`,
        })
      },
    },
  ]
  return { actors, observations }
}

export interface LogoutSite {
  readonly node: Node
  readonly callback: Expression | FunctionLikeDeclaration
  readonly delivered: boolean
}

export const authKey = (key: Value): key is string =>
  typeof key === "string" && ["token", "auth", "access_token", "refresh_token", "session", "jwt", "authtoken", "sessiontoken"].includes(key.toLowerCase())

export const authScenario = function (model: SourceModel, refresh: FunctionLikeDeclaration, logout: LogoutSite) {
  const observations: Observation[] = []
  const storage = new Map<string, Value>()
  const cleared = new Set<string>()
  const heap = runtimeHeap()
  let refreshWaiting = false
  let refreshEnded = false
  const create = (index: number) => {
    const net = network({
      onRequest: () => {
        if (index === 0) refreshWaiting = true
      },
    })
    return runtime(
      model,
      logout.delivered || index === 0 ? heap : runtimeHeap(),
      {
        ...net,
        call(api, args, node, context) {
          if (!api.name.startsWith("localStorage.")) return net.call(api, args, node, context)
          const key = args[0]
          if (typeof key !== "string") throw new ModelLimit("Cannot resolve the localStorage key.")
          switch (api.name) {
            case "localStorage.getItem":
              return storage.get(key) ?? null
            case "localStorage.removeItem":
              storage.delete(key)
              if (index === 1 && authKey(key)) cleared.add(key)
              return undefined
            case "localStorage.setItem":
              if (index === 0 && authKey(key) && refreshWaiting) {
                const resurrected = cleared.has(key)
                observations.push({
                  code: AUTH_CODE,
                  line: model.line(node),
                  actual: Number(resurrected),
                  limit: 0,
                  message: "A pending refresh writes the shared authentication key after another tab logs out.",
                  detail: resurrected ? `The stale refresh recreates cleared key ${JSON.stringify(key)}.` : `The refresh writes ${JSON.stringify(key)} before it is cleared.`,
                })
              }
              storage.set(key, args[1])
              return undefined
            default:
              throw new ModelLimit(`Cannot lower ${api.name}().`)
          }
        },
      },
      index
    )
  }
  const refreshCtx = create(0)
  const logoutCtx = create(1)
  const actors: Actor[] = [
    {
      name: "Tab 1 starts the refresh",
      channel: "tab",
      async *run() {
        const args = refresh.parameters.map((param, i) => parameter(param, i, 0))
        try {
          yield* refreshCtx.invoke(new FunctionValue(refresh, refreshCtx.ambientScope(refresh)), args, refresh)
        } catch (error) {
          if (!(error instanceof JsThrow)) throw error
        } finally {
          refreshEnded = true
        }
      },
    },
    {
      name: logout.delivered ? "Tab 1 receives Tab 2's logout message" : "Tab 2 clears shared session state",
      channel: "tab",
      initiallyEnabled: () => refreshWaiting && !refreshEnded,
      async *run() {
        const callback = await model.fn(logout.callback)
        if (!callback) throw new ModelLimit("Cannot resolve the logout callback.")
        const event = new ObjectValue("LogoutEvent", { key: "token", newValue: null, data: new ObjectValue("object", { type: "logout", action: "logout" }) })
        const args = logout.delivered ? [event] : []
        yield* logoutCtx.invoke(new FunctionValue(callback, logoutCtx.ambientScope(callback)), args, logout.node)
      },
    },
  ]
  return { actors, observations }
}
