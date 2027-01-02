import { copyPath, symbol, unresolved, type Flow, type PathModel, type PathState } from "./symbolic-reactive-path-state"
import { initializePath, invokePath } from "./symbolic-reactive-paths"
import { pathValue, unknown, type PathValue } from "./symbolic-reactive-path-values"
import type { ReactiveFunction, ReactiveProgram } from "./symbolic-reactive-program"

const completedAwait = (v: PathValue, s: PathState, overlapped: boolean, allowOpaque = false): readonly Flow[] => {
  if (v.kind === "unknown") {
    if (!allowOpaque) return [unresolved(s, "Awaited promise may run outside the model")]
    s.unknown.push("Awaited promise resolves outside the model")
    return [{ state: s, value: v }]
  }
  const value = v.kind === "promise" ? v.value : v
  const resolved: Flow = { state: s, value }
  if (v.kind !== "promise" || (v.controller === undefined && value.kind !== "response")) return [resolved]
  const rejected: Flow = { state: copyPath(s), value: unknown("Fetch rejected"), completion: "throw" }
  if (v.controller !== undefined && s.aborted.has(v.controller) && !overlapped) return [rejected]
  // A promise can have settled before its await continuation runs. Aborting
  // during this interval cannot change the already fulfilled result.
  return [resolved, rejected]
}

const resumeAfterReplacement = (m: PathModel, fn: ReactiveFunction, args: readonly PathValue[], old: PathState, awaited: PathValue): readonly Flow[] => {
  let cleaned: readonly Flow[] = [{ state: copyPath(old), value: pathValue(undefined) }]
  for (const hook of old.cleanups) cleaned = cleaned.flatMap((r) => (r.completion === undefined ? invokePath(m, r.state, hook.fn, [], hook.frame) : [r]))
  const earlierAwait = m.onAwait
  m.onAwait = (value, state) => [{ state, value, completion: "stop" }]
  try {
    return cleaned.flatMap((r) => {
      if (r.completion !== undefined) return [unresolved(r.state, "A cleanup exits before the replacement watcher can start")]
      const s = r.state
      s.cleanups.length = 0
      s.suspended = false
      const later = invokePath(m, s, fn, args)
      return later.flatMap((entry) => {
        if (entry.completion === "stop" && !entry.state.suspended) return [entry]
        entry.state.stale = true
        entry.state.suspended = true
        return completedAwait(awaited, entry.state, true, m.allowOpaqueAwait === true)
      })
    })
  } finally {
    if (earlierAwait !== undefined) m.onAwait = earlierAwait
    else delete m.onAwait
  }
}

const argumentsFor = (m: PathModel, fn: ReactiveFunction, effect: boolean, label: "earlier" | "newer"): readonly PathValue[] => {
  const cleanup = effect ? 0 : 2
  return fn.params.map((p, i) => {
    if (i === cleanup) return { kind: "cleanup-argument" }
    const type = fn.paramTypes?.[i]
    return type === "number" || type === "boolean"
      ? symbol(m, `${label}:${p}`, type === "number" ? "Float64" : "Bool", `${label} ${p.split(":").at(-1) ?? p}`)
      : { kind: "unknown" as const, valueId: `${label}:${p}`, reason: `Opaque ${label} watcher input` }
  })
}

/** Explore the two-request overlap at every real suspension of the original callback. */
export const vueWatchRacePaths = (program: ReactiveProgram, fn: ReactiveFunction, effect: boolean): readonly Flow[] => {
  const model: PathModel = { program, nextId: 1, operations: 0, symbols: new Map(), arbitrarySignals: true, allowOpaqueAwait: true }
  const earlier = argumentsFor(model, fn, effect, "earlier")
  const later = argumentsFor(model, fn, effect, "newer")
  const entry = initializePath(model)
  const source = program.callbacks.find((site) => site.fn === fn)?.source?.body[0]
  if (source?.kind === "return" && source.value.kind === "signal") {
    const id = source.value.id
    const input = entry.signals.get(id)
    // Registration may start with no selection. A later invocation must not
    // inherit a permanent null, undefined, or empty collection from setup.
    if (input?.kind === "literal" || input?.kind === "record") {
      entry.signals.set(id, { kind: "unknown", valueId: id, reason: "Watcher source can change after registration" })
    }
  }
  model.onAwait = (value, state) => {
    const serial = completedAwait(value, state, false, model.allowOpaqueAwait === true)
    if (state.stale) return serial
    return [...serial, ...resumeAfterReplacement(model, fn, later, state, value)]
  }
  return invokePath(model, entry, fn, earlier)
}
