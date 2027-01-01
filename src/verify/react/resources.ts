import type { TsNode } from "../ast-utils"
import { readMember, writeMember } from "./bindings"
import { invoke } from "./calls"
import { api, atom, chain, done, fresh, gap, literal, UNDEFINED, type Frame, type Outcome, type Resource, type RunState, type Runtime, type Value } from "./model"
import { calc, choose, concrete, knownSame, truth, valueKey } from "./values"
import { addThen, promiseReady } from "./promises"

const timers: Readonly<Record<string, string>> = { setTimeout: "clearTimeout", setInterval: "clearInterval", requestAnimationFrame: "cancelAnimationFrame" }
const timerReleases = new Set(Object.values(timers))
const eventAcquire = new Set(["addEventListener", "addListener", "on", "once", "subscribe", "listen"])
const instanceRelease = new Set(["remove", "unsubscribe", "close", "disconnect", "dispose", "destroy"])
const namedRelease = new Map([
  ["removeEventListener", "addEventListener"],
  ["removeListener", "addListener"],
  ["off", "on"],
])

const release = (s: RunState, resource: Resource): void => {
  s.resources.set(resource.id, { ...resource, active: false })
}
const getController = (signal: Value | undefined): string | undefined =>
  signal?.kind === "api" && signal.name === "AbortSignal" && signal.receiver?.kind === "heap" ? signal.receiver.id : undefined
const apiPhase = (s: RunState): boolean => s.phase === "setup" || s.phase === "callback" || s.phase === "after-unmount" || s.phase === "cleanup"

const signalOf = async (rt: Runtime, s: RunState, args: readonly Value[], optIndex: number, n: TsNode): Promise<string | undefined> => {
  const options = args[optIndex]
  return options === undefined ? undefined : getController(await readMember(rt, s, options, "signal", n))
}

const capture = async (rt: Runtime, s: RunState, args: readonly Value[], n: TsNode): Promise<Value> => {
  const opts = concrete(args[2] ?? UNDEFINED)
  if (opts.kind === "literal" || opts.kind === "calc" || (opts.kind === "atom" && opts.type === "boolean")) return truth(opts)
  return truth(await readMember(rt, s, opts, "capture", n))
}

const acquire = (
  s: RunState,
  n: TsNode,
  name: string,
  family: Resource["family"],
  recv: Value,
  args: readonly Value[],
  controller?: string,
  registeredCapture?: Value
): Resource => {
  const resource = {
    id: fresh(s, family),
    node: n,
    api: name,
    receiver: recv,
    args,
    family,
    active: true,
    ...(registeredCapture !== undefined ? { capture: registeredCapture } : {}),
    ...(s.effectOwner !== undefined ? { owner: s.effectOwner } : {}),
    ...(controller !== undefined ? { controller } : {}),
  }
  s.resources.set(resource.id, resource)
  s.effectsUsed.add(family === "timer" ? "timers" : family === "fetch" ? "inFlightFetches" : "subscriptions")
  return resource
}

const schedule = (rt: Runtime, s: RunState, f: Frame, n: TsNode, name: string, callback: Value, args: readonly Value[], causal: boolean, resource?: string): void => {
  s.deferred.push({
    node: n,
    description: name,
    causal,
    ...(s.effectOwner !== undefined ? { owner: s.effectOwner } : {}),
    ...(resource !== undefined ? { resource } : {}),
    ...(s.transitionOrigin === undefined ? {} : { transitionOrigin: s.transitionOrigin }),
    run: async (after) => await invoke(rt, after, f, n, callback, args, true),
  })
}

/** Apply the closed resource protocol to a resolved receiver/handle and exact ordered arguments. */
export const executeResourceCall = async (
  rt: Runtime,
  s: RunState,
  f: Frame,
  n: TsNode,
  fn: Extract<Value, { kind: "api" }>,
  args: readonly Value[]
): Promise<readonly Outcome<Value>[] | undefined> => {
  const name = fn.name.startsWith("global:") ? fn.name.slice("global:".length) : fn.name.startsWith("member:") ? fn.name.slice("member:".length) : undefined
  if (name === undefined) return undefined
  const recv = fn.receiver ?? UNDEFINED
  if (recv.kind === "heap" && recv.type === "controller" && name === "abort") {
    writeMember(s, recv, "aborted", literal(true), n)
    for (const resource of s.resources.values()) if (resource.controller === recv.id) release(s, resource)
    return done(s, UNDEFINED)
  }
  if (recv.kind === "api" && recv.name === "AbortSignal" && name === "throwIfAborted" && recv.receiver !== undefined) {
    const aborted = concrete(await readMember(rt, s, recv, "aborted", n))
    if (aborted.kind === "literal" && aborted.value === true) return [{ kind: "throw", state: s, value: literal("AbortError") }]
    return done(s, UNDEFINED)
  }
  if (fn.name === "global:fetch") {
    const result = atom(fresh(s, "fetch result"), "fetch response", "input")
    const resource = apiPhase(s) ? acquire(s, n, name, "fetch", recv, args, await signalOf(rt, s, args, 1, n)) : undefined
    return done(s, { kind: "promise", id: fresh(s, "promise"), result, ...(resource !== undefined ? { resource: resource.id } : {}) })
  }
  if (fn.name.startsWith("global:") && name in timers) {
    const resource = acquire(s, n, name, "timer", recv, args)
    const cb = args[0]
    if (cb === undefined || cb.kind === "literal") gap(s, n, "timer callback is not a local callable", "react/async-unmount-race")
    else schedule(rt, s, f, n, name, cb, args.slice(2), true, resource.id)
    return done(s, { kind: "resource", id: resource.id })
  }
  if (fn.name.startsWith("global:") && timerReleases.has(name)) {
    const value = concrete(args[0] ?? UNDEFINED)
    const found = value.kind === "resource" ? s.resources.get(value.id) : undefined
    if (
      found !== undefined &&
      (timers[found.api] === name || ((name === "clearInterval" || name === "clearTimeout") && (found.api === "setTimeout" || found.api === "setInterval")))
    )
      release(s, found)
    return done(s, UNDEFINED)
  }
  if (fn.name === "global:queueMicrotask") {
    const cb = args[0]
    if (cb !== undefined) schedule(rt, s, f, n, name, cb, [], true)
    return done(s, UNDEFINED)
  }
  if (name === "then" || name === "catch" || name === "finally") {
    if (recv.kind === "heap" || recv.kind === "literal") return undefined
    return addThen(rt, s, f, n, name, recv, args)
  }

  if (eventAcquire.has(name) && apiPhase(s)) {
    const native =
      recv.kind === "atom" &&
      (recv.id === "import:react-native:BackHandler" ||
        recv.id === "import:react-native:*.BackHandler" ||
        recv.id === "import:react-native:AppState" ||
        recv.id === "import:react-native:*.AppState")
    const dom = name === "addEventListener" && !native
    const handler = concrete(args[1] ?? UNDEFINED)
    if (dom && handler.kind === "literal" && handler.value == null) return done(s, UNDEFINED)
    const controller = dom ? await signalOf(rt, s, args, 2, n) : undefined
    const resource = acquire(s, n, name, dom ? "listener" : "subscription", recv, args, controller, dom ? await capture(rt, s, args, n) : undefined)
    if (controller !== undefined && rt.program.ts !== undefined) {
      const aborted = concrete(await readMember(rt, s, api("AbortSignal", { kind: "heap", id: controller, type: "controller" }), "aborted", n))
      if (aborted.kind === "literal" && aborted.value === true) release(s, resource)
    }
    const cb = name === "subscribe" || name === "listen" ? args[0] : args[1]
    if (cb !== undefined && cb.kind !== "literal") schedule(rt, s, f, n, name, cb, [atom(fresh(s, "event"), "external event", "input")], false, resource.id)
    return done(s, dom && (recv.kind === "api" || recv.kind === "heap") ? UNDEFINED : { kind: "resource", id: resource.id })
  }
  if (recv.kind === "resource" && instanceRelease.has(name)) {
    const resource = s.resources.get(recv.id)
    if (resource !== undefined && (resource.family === "subscription" || (resource.family === "listener" && name === "remove"))) release(s, resource)
    return done(s, UNDEFINED)
  }
  const paired = namedRelease.get(name)
  if (paired !== undefined || name === "unsubscribe" || name === "removeAllListeners" || instanceRelease.has(name)) {
    let paths = done<Value>(s, UNDEFINED)
    for (const record of s.resources.values()) {
      if (!record.active) continue
      paths = await chain(paths, async (state) => {
        const resource = state.resources.get(record.id)!
        const pass = () => done(state, UNDEFINED)
        if (knownSame(resource.receiver, recv) !== true) return pass()
        const sameEvent = knownSame(resource.args[0] ?? UNDEFINED, args[0] ?? UNDEFINED) === true
        const sameHandler = knownSame(resource.args[1] ?? UNDEFINED, args[1] ?? UNDEFINED) === true
        if (resource.api === paired && sameEvent && sameHandler && resource.capture !== undefined) {
          const removed = await capture(rt, state, args, n)
          return await chain(choose(state, calc("same", resource.capture, removed)), async (branch, match) => {
            if (match) release(branch, resource)
            return done(branch, UNDEFINED)
          })
        }
        if (
          (resource.api === paired && sameEvent && sameHandler) ||
          (name === "removeAllListeners" && resource.family === "subscription" && (!args.length || sameEvent)) ||
          (instanceRelease.has(name) && name !== "unsubscribe" && resource.family === "subscription")
        )
          release(state, resource)
        return pass()
      })
    }
    if (recv.kind === "atom" && recv.origin === "opaque" && (name === "close" || name === "abort"))
      for (const path of paths) gap(path.state, n, "external cleanup implementation is unavailable", "react/async-unmount-race")
    return paths
  }
  return undefined
}

export const executeResourceCleanup = (s: RunState, handle: Extract<Value, { kind: "resource" }>): readonly Outcome<Value>[] => {
  const resource = s.resources.get(handle.id)
  if (resource !== undefined && resource.family === "subscription") release(s, resource)
  return done(s, UNDEFINED)
}

export const activeDeferred = (s: RunState, task: RunState["deferred"][number]): boolean => {
  if (task.waitsFor !== undefined && !promiseReady(s, task.waitsFor)) return false
  if (task.resource === undefined) return true
  const resource = s.resources.get(task.resource)
  // Rejecting/aborting a fetch does not retract an already queued fulfillment continuation.
  if (resource === undefined || resource.family === "fetch") return true
  return resource.active
}

export const finishOneShot = (s: RunState, task: RunState["deferred"][number]): void => {
  const resource = task.resource === undefined ? undefined : s.resources.get(task.resource)
  if (resource !== undefined && (resource.api === "setTimeout" || resource.api === "requestAnimationFrame" || resource.api === "once")) release(s, resource)
}

export const resourceDescription = (r: Resource): string => `${r.api}(${valueKey(r.receiver)}, ${r.args.map(valueKey).join(", ")})`
