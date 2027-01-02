import { isKind, type Engine, type Env, type Frame, type State, type Value } from "./model"

// The signature retains every value reachable from a persistent closure,
// including RegExp identity and cursor state. Ephemeral function cells, trace
// counters and allocation numbering cannot affect the next entry.
export const persistentSignature = (engine: Engine, state: State, frames: readonly Env[], withPath = true): string => {
  const envs = new Map<number, number>()
  const heap = new Map<number, number>()
  const terms = new Map<string, string>()
  const alpha = (raw: string): string =>
    raw.replace(/\b(?:f|b|i|c)\d+\b/g, (key) => {
      const prior = terms.get(key)
      if (prior !== undefined) return prior
      const next = `v${terms.size + 1}`
      terms.set(key, next)
      return next
    })
  const reference = (id: number): unknown => {
    const old = heap.get(id)
    if (old !== undefined) return ["ref", old]
    const index = heap.size
    heap.set(id, index)
    const o = state.heap.get(id)
    return o === undefined
      ? ["absent", index]
      : [
          o.kind,
          index,
          [...o.properties].map(([k, v]) => [String(k), encode(v)]),
          o.elements?.map(encode),
          o.regex === undefined ? null : [o.regex.source, o.regex.flags, encode(o.regex.lastIndex)],
          o.target === undefined ? null : reference(o.target),
          o.pending,
          encode(o.promise),
          o.resource === undefined ? null : o.resource.disposed,
          state.collected.has(id),
          state.pins.get(id) === state.turn,
        ]
  }
  const lexical = (env: Env): unknown => {
    const prior = envs.get(env.id)
    if (prior !== undefined) return ["environment", prior]
    const index = envs.size
    envs.set(env.id, index)
    const prefix = `${env.id}:`
    return [
      "frame",
      index,
      env.owner.getSourceFile().fileName,
      env.owner.pos,
      [...state.cells].filter(([key]) => key.startsWith(prefix)).map(([key, v]) => [key.slice(prefix.length), encode(v)]),
      encode(env.thisValue),
      env.parent === undefined ? null : lexical(env.parent),
    ]
  }
  const encode = (value: Value): unknown => {
    if (value === undefined) return ["undefined"]
    if (typeof value === "symbol" || typeof value === "bigint") return [typeof value, String(value)]
    if (typeof value !== "object" || value === null) return value
    if (isKind(value, "number") || isKind(value, "bool") || isKind(value, "integer")) return [value.kind, alpha(value.term.smt)]
    if (isKind(value, "ref")) return reference(value.id)
    if (isKind(value, "function")) return ["function", value.node.getSourceFile().fileName, value.node.pos, lexical(value.env)]
    if (isKind(value, "intrinsic")) return [value.kind, value.name, encode(value.receiver)]
    if (isKind(value, "text")) {
      const sample = state.samples.get(value.id)
      return sample === undefined ? ["text input", value.id, value.name] : sample
    }
    if (isKind(value, "weak-missing")) return ["weak-missing", reference(value.target)]
    if (isKind(value, "exception")) return ["exception", encode(value.value)]
    if (isKind(value, "unknown")) return [value.kind, value.reason]
    return [value.kind, value.name]
  }
  const live = [...engine.model.modules.values(), ...frames].map(lexical)
  return JSON.stringify([
    live,
    withPath ? alpha(state.path.smt) : undefined,
    state.overapproximation === true,
    state.jobs.map((job) => [job.microtask, job.due - state.clock, encode(job.callback), job.args.map(encode)]),
  ])
}

export interface ReentryProgram {
  readonly environments: readonly Env[]
  readonly call: (state: State) => Promise<readonly State[]>
  readonly incomplete: (reason: string) => void
}
export const exploreReentry = async (engine: Engine, program: ReentryProgram, caller: Frame, inputs: readonly State[]): Promise<void> => {
  const seen = new Set<string>()
  const unconditional = new Set<string>()
  const pending: State[] = []
  const limit = Math.min(48, Math.max(2, engine.model.ctx.opts.maxStates ?? 48))
  const enqueue = (state: State): void => {
    if (state.opaque !== undefined) {
      program.incomplete(state.opaque)
      return
    }
    if (state.jobs.length > 0) {
      program.incomplete("Pending host jobs can change a retained RegExp between independent entries.")
      return
    }
    // An unconditional representative with identical persistent state
    // subsumes a narrower history, even if old entry inputs still occur in
    // the path condition. Other branch histories retain their constraints.
    const live = persistentSignature(engine, state, program.environments, false)
    if (unconditional.has(live)) return
    if (state.path.literal === true) unconditional.add(live)
    const key = persistentSignature(engine, state, program.environments)
    if (!seen.has(key)) {
      seen.add(key)
      pending.push(state)
    }
  }
  for (const state of inputs) enqueue(state)
  for (let i = 0; i < pending.length; i++) {
    if (i >= limit) {
      program.incomplete(`Retained RegExp entry-state exploration reached the ${limit}-state limit without a fixed point.`)
      return
    }
    engine.model.resetSteps()
    for (const next of await program.call(engine.turn(pending[i]!, caller))) enqueue(next)
  }
}
