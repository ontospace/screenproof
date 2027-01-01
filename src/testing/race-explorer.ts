// Bounded DPOR async race interleaving explorer over HTTP x WS x Timers x MultiTab.
import { decodeReplayToken, encodeReplayToken } from "./replay-token"
import { nextPrngState, normalizeSeed, prngIndex } from "./prng"

/** Async event channels modeled by the bounded DPOR race explorer. */
export type RaceChannel = "http" | "ws" | "timer" | "tab"

/** Cap kind that stopped exhaustive race exploration. */
export type RaceCapKind = "maxDepth" | "maxInterleavings" | "maxConcurrency"

/** One atomic step in a race interleaving trace. */
export interface RaceTraceStep {
  readonly id: string
  readonly channel: RaceChannel
  readonly label: string
}

/** One schedulable operation across HTTP, WebSocket, Timer, or MultiTab channels. */
export interface RaceOperation<S> {
  readonly id: string
  readonly channel: RaceChannel
  readonly label?: string
  /** Shared keys read by this operation (used for DPOR independence checks). */
  readonly reads?: readonly string[]
  /** Shared keys written by this operation (used for DPOR independence checks). */
  readonly writes?: readonly string[]
  /** Operation IDs that must finish before this operation becomes enabled. */
  readonly dependsOn?: readonly string[]
  /** Optional concurrency lane identifier (for example tab id or request slot). */
  readonly lane?: string
  /** Optional state guard enabling or disabling the operation. */
  readonly enabled?: (state: S) => boolean
  /** Optional custom conflict relation extending read/write overlap checks. */
  readonly conflictsWith?: (other: RaceOperation<S>) => boolean
  /** Pure state transition executed when this operation runs. */
  readonly apply: (state: S) => S
}

/** Configuration for `exploreRaces`. */
export interface RaceExplorerOptions<S> {
  readonly init: () => S
  readonly operations: readonly RaceOperation<S>[]
  readonly invariant: (state: S) => boolean
  /** Maximum execution depth per interleaving (default `12`). */
  readonly maxDepth?: number
  /** Maximum completed interleavings to explore (default `500`). */
  readonly maxInterleavings?: number
  /** Maximum simultaneously schedulable operations per step (default `4`). */
  readonly maxConcurrency?: number
  /** Deterministic seed ordering initial operation selection (default `1337`). */
  readonly seed?: number
  /** Optional `sp1_...` race token to replay an exact counterexample trace. */
  readonly replayToken?: string
}

/** Outcome returned by the bounded DPOR race explorer. */
export interface RaceReport<S> {
  readonly status: "ok" | "violated" | "inconclusive"
  readonly explored: number
  readonly pruned: number
  readonly capHit?: RaceCapKind
  readonly trace?: readonly RaceTraceStep[]
  readonly finalState?: S
  readonly reason?: string
  readonly replayToken?: string
}

interface Frame<S> {
  readonly state: S
  readonly executedIds: readonly string[]
  readonly executedSet: ReadonlySet<string>
  readonly trace: readonly RaceTraceStep[]
  readonly readyIds: readonly string[]
  readonly sleep: Set<string>
  readonly backtrack: Set<string>
  readonly done: Set<string>
}

const DEFAULT_MAX_DEPTH = 12
const DEFAULT_MAX_INTERLEAVINGS = 500
const DEFAULT_MAX_CONCURRENCY = 4
const DEFAULT_RACE_SEED = 1337

const hasOverlap = (a: readonly string[], b: readonly string[]): boolean => {
  for (const item of a) {
    if (b.includes(item)) return true
  }
  return false
}

const opsDependent = <S>(a: RaceOperation<S>, b: RaceOperation<S>): boolean => {
  if (a.id === b.id) return false
  if (a.conflictsWith?.(b) === true || b.conflictsWith?.(a) === true) return true
  if ((a.dependsOn ?? []).includes(b.id) || (b.dependsOn ?? []).includes(a.id)) return true
  const aHas = a.reads !== undefined || a.writes !== undefined
  const bHas = b.reads !== undefined || b.writes !== undefined
  if (!aHas || !bHas) return true
  const aw = a.writes ?? []
  const bw = b.writes ?? []
  const ar = a.reads ?? []
  const br = b.reads ?? []
  return hasOverlap(aw, bw) || hasOverlap(aw, br) || hasOverlap(ar, bw)
}

const buildConflictMatrix = <S>(ops: readonly RaceOperation<S>[]): Uint8Array => {
  const n = ops.length
  const matrix = new Uint8Array(n * n)
  for (let i = 0; i < n; i += 1) {
    const opI = ops[i]
    if (opI === undefined) continue
    for (let j = i + 1; j < n; j += 1) {
      const opJ = ops[j]
      if (opJ === undefined) continue
      if (opsDependent(opI, opJ)) {
        matrix[i * n + j] = 1
        matrix[j * n + i] = 1
      }
    }
  }
  return matrix
}

const buildCausalAfterMatrix = <S>(ops: readonly RaceOperation<S>[], idToIdx: ReadonlyMap<string, number>): Uint8Array => {
  const n = ops.length
  const matrix = new Uint8Array(n * n)
  for (let laterIdx = 0; laterIdx < n; laterIdx += 1) {
    const laterOp = ops[laterIdx]
    if (laterOp === undefined) continue
    const stack = [...(laterOp.dependsOn ?? [])]
    const seen = new Set<string>()
    while (stack.length > 0) {
      const cur = stack.pop()
      if (cur === undefined || seen.has(cur)) continue
      seen.add(cur)
      const earlierIdx = idToIdx.get(cur)
      if (earlierIdx === undefined) continue
      matrix[laterIdx * n + earlierIdx] = 1
      const deps = ops[earlierIdx]?.dependsOn ?? []
      for (const dep of deps) stack.push(dep)
    }
  }
  return matrix
}

const seededOrder = <S>(ops: readonly RaceOperation<S>[], seed: number): RaceOperation<S>[] => {
  const pool = [...ops]
  const ordered: RaceOperation<S>[] = []
  let rng = normalizeSeed(Math.trunc(seed))
  while (pool.length > 0) {
    rng = nextPrngState(rng)
    const idx = prngIndex(rng, pool.length)
    const picked = pool.splice(idx, 1)[0]
    if (picked !== undefined) ordered.push(picked)
  }
  return ordered
}

const toStep = <S>(op: RaceOperation<S>): RaceTraceStep => ({
  id: op.id,
  channel: op.channel,
  label: op.label ?? `${op.channel}:${op.id}`,
})

const replayTrace = <S>(opMap: ReadonlyMap<string, RaceOperation<S>>, options: RaceExplorerOptions<S>, token: string): RaceReport<S> => {
  const decoded = decodeReplayToken(token)
  if (decoded.kind !== "race") {
    throw new Error(`Expected "race" replay token, received "${decoded.kind}".`)
  }
  const traceIds = (decoded.trace ?? []).filter((entry: unknown): entry is string => typeof entry === "string")
  let state = options.init()
  const steps: RaceTraceStep[] = []
  if (!options.invariant(state)) {
    return {
      status: "violated",
      explored: 1,
      pruned: 0,
      trace: steps,
      finalState: state,
      reason: "Invariant violated on initial state.",
      replayToken: token,
    }
  }
  for (const id of traceIds) {
    const op = opMap.get(id)
    if (op === undefined) {
      return {
        status: "inconclusive",
        explored: 1,
        pruned: 0,
        trace: steps,
        finalState: state,
        reason: `Replay token references unknown operation "${id}".`,
        replayToken: token,
      }
    }
    state = op.apply(state)
    steps.push(toStep(op))
    if (!options.invariant(state)) {
      return {
        status: "violated",
        explored: 1,
        pruned: 0,
        trace: steps,
        finalState: state,
        reason: `Invariant violated after ${op.label ?? op.id.replaceAll("_", " ")}.`,
        replayToken: token,
      }
    }
  }
  return { status: "ok", explored: 1, pruned: 0, trace: steps, finalState: state, replayToken: token }
}

/**
 * Explore async interleavings across `HTTP x WS x Timers x MultiTab` operations
 * using bounded Dynamic Partial-Order Reduction (DPOR) with sleep sets.
 */
export const exploreRaces = <S>(options: RaceExplorerOptions<S>): RaceReport<S> => {
  const maxDepth = Math.max(0, Math.trunc(options.maxDepth ?? DEFAULT_MAX_DEPTH))
  const maxInterleavings = Math.max(1, Math.trunc(options.maxInterleavings ?? DEFAULT_MAX_INTERLEAVINGS))
  const maxConcurrency = Math.max(1, Math.trunc(options.maxConcurrency ?? DEFAULT_MAX_CONCURRENCY))
  const seed = normalizeSeed(Math.trunc(options.seed ?? DEFAULT_RACE_SEED))

  const orderedOps = seededOrder(options.operations, seed)
  const opMap = new Map<string, RaceOperation<S>>()
  const idToIdx = new Map<string, number>()
  for (let i = 0; i < orderedOps.length; i += 1) {
    const op = orderedOps[i]
    if (op === undefined) continue
    if (opMap.has(op.id)) throw new Error(`Duplicate race operation id "${op.id}".`)
    opMap.set(op.id, op)
    idToIdx.set(op.id, i)
  }

  if (options.replayToken !== undefined) {
    return replayTrace(opMap, options, options.replayToken)
  }

  const opCount = orderedOps.length
  const conflictMatrix = buildConflictMatrix(orderedOps)
  const causalAfterMatrix = buildCausalAfterMatrix(orderedOps, idToIdx)
  const areDependent = (aId: string, bId: string): boolean => {
    const aIdx = idToIdx.get(aId)
    const bIdx = idToIdx.get(bId)
    if (aIdx === undefined || bIdx === undefined) return false
    return conflictMatrix[aIdx * opCount + bIdx] === 1
  }
  const isAfter = (laterId: string, earlierId: string): boolean => {
    const laterIdx = idToIdx.get(laterId)
    const earlierIdx = idToIdx.get(earlierId)
    if (laterIdx === undefined || earlierIdx === undefined) return false
    return causalAfterMatrix[laterIdx * opCount + earlierIdx] === 1
  }

  let explored = 0
  let pruned = 0
  let capHit: RaceCapKind | undefined
  let violation: RaceReport<S> | undefined

  const recordCap = (kind: RaceCapKind): void => {
    if (capHit === undefined) capHit = kind
  }

  const computeReady = (state: S, executedSet: ReadonlySet<string>): string[] => {
    const enabled: string[] = []
    for (const op of orderedOps) {
      if (executedSet.has(op.id)) continue
      const deps = op.dependsOn ?? []
      let depsReady = true
      for (const dep of deps) {
        if (!executedSet.has(dep)) {
          depsReady = false
          break
        }
      }
      if (!depsReady) continue
      if (op.enabled !== undefined && !op.enabled(state)) continue
      enabled.push(op.id)
    }
    if (enabled.length > maxConcurrency) {
      recordCap("maxConcurrency")
      return enabled.slice(0, maxConcurrency)
    }
    return enabled
  }

  const stack: Frame<S>[] = []

  const updateBacktrackSets = (pickedOp: RaceOperation<S>): void => {
    for (let i = stack.length - 2; i >= 0; i--) {
      const frame = stack[i]
      const nextFrame = i + 1 < stack.length ? stack[i + 1] : undefined
      if (frame === undefined || nextFrame === undefined) continue
      const earlierId = nextFrame.executedIds[nextFrame.executedIds.length - 1]
      if (earlierId === undefined) continue
      const earlierOp = opMap.get(earlierId)
      if (earlierOp === undefined) continue
      if (!areDependent(earlierOp.id, pickedOp.id)) continue
      if (isAfter(pickedOp.id, earlierOp.id)) continue
      // Classic DPOR: enqueue `pickedOp` at the ancestor frame if enabled there,
      // otherwise enqueue all currently enabled non-done ops at that frame.
      if (frame.readyIds.includes(pickedOp.id)) {
        if (!frame.done.has(pickedOp.id) && !frame.sleep.has(pickedOp.id)) {
          frame.backtrack.add(pickedOp.id)
        }
      } else {
        for (const candId of frame.readyIds) {
          if (!frame.done.has(candId) && !frame.sleep.has(candId)) {
            frame.backtrack.add(candId)
          }
        }
      }
      break
    }
  }

  const dfs = (state: S, executedIds: readonly string[], trace: readonly RaceTraceStep[], sleepIn: Set<string>): void => {
    if (violation !== undefined) return
    if (!options.invariant(state)) {
      explored += 1
      const token = encodeReplayToken({ v: 1, kind: "race", seed, trace: executedIds })
      const last = trace[trace.length - 1]
      violation = {
        status: "violated",
        explored,
        pruned,
        trace,
        finalState: state,
        reason: last !== undefined ? `Invariant violated after ${last.label.replace(/^[a-z]+:/, "").replaceAll("_", " ")}.` : "Invariant violated on initial state.",
        replayToken: token,
      }
      return
    }

    const executedSet = new Set<string>(executedIds)
    const readyIds = computeReady(state, executedSet)
    if (readyIds.length === 0) {
      explored += 1
      return
    }

    if (executedIds.length >= maxDepth) {
      recordCap("maxDepth")
      explored += 1
      return
    }

    const firstCandidate = readyIds.find((id) => !sleepIn.has(id))
    if (firstCandidate === undefined) {
      pruned += readyIds.length
      return
    }

    const frame: Frame<S> = {
      state,
      executedIds,
      executedSet,
      trace,
      readyIds,
      sleep: new Set(sleepIn),
      backtrack: new Set([firstCandidate]),
      done: new Set(),
    }
    stack.push(frame)

    while (violation === undefined) {
      const nextId = [...frame.backtrack].find((id) => !frame.done.has(id) && !frame.sleep.has(id))
      if (nextId === undefined) break
      if (explored >= maxInterleavings) {
        recordCap("maxInterleavings")
        break
      }
      frame.backtrack.delete(nextId)
      frame.done.add(nextId)
      const op = opMap.get(nextId)
      if (op === undefined) continue

      updateBacktrackSets(op)

      const nextSleep = new Set<string>()
      for (const sId of frame.sleep) {
        if (opMap.has(sId) && !areDependent(sId, op.id)) {
          nextSleep.add(sId)
        }
      }

      const nextState = op.apply(state)
      const nextExecuted = [...executedIds, op.id]
      const nextTrace = [...trace, toStep(op)]
      dfs(nextState, nextExecuted, nextTrace, nextSleep)

      frame.sleep.add(nextId)
    }

    const unvisited = readyIds.length - frame.done.size
    if (unvisited > 0 && violation === undefined && capHit === undefined) {
      pruned += unvisited
    }
    stack.pop()
  }

  dfs(options.init(), [], [], new Set())

  if (violation !== undefined) return violation
  if (capHit !== undefined) {
    return {
      status: "inconclusive",
      explored,
      pruned,
      capHit,
      reason: `Exploration stopped at ${capHit} cap after ${explored} interleaving(s).`,
    }
  }
  return { status: "ok", explored, pruned }
}
