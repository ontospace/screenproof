// lemmascript-exempt(test-harness): Deterministic seeded fuzzer and delta-shrinker with sp1 replay tokens.
import type { UiMachineModule } from "../machine"
import { nextPrngState, normalizeSeed, prngIndex } from "./prng"
import { decodeReplayToken, encodeReplayToken, type ReplayPayload } from "./replay-token"

export { decodeReplayToken, encodeReplayToken }
export type { ReplayPayload }

/** Generator producing one message from a deterministic integer index source. */
export type MessageGenerator<M> = (nextInt: (bound: number) => number) => M

/** Options for `fuzzUiMachine`. */
export interface FuzzOptions<M = unknown> {
  /** Number of independent message sequences to execute (default `1000`). */
  readonly runs?: number
  /** Maximum number of messages per sequence (default `40`). */
  readonly maxSteps?: number
  /** Deterministic starting seed (default `1337`). */
  readonly seed?: number
  /** Optional `sp1_...` token to replay a previous run or shrunk counterexample. */
  readonly replayToken?: string
  /** Run twice with identical inputs and verify deterministic reproducibility. */
  readonly twice?: boolean
  /** Optional serializer for embedding messages in replay tokens. */
  readonly encodeMessage?: (message: M) => unknown
  /** Optional deserializer for replaying embedded messages from replay tokens. */
  readonly decodeMessage?: (raw: unknown) => M
  /** Maximum delta-shrinking iterations (default `256`). */
  readonly maxShrinkSteps?: number
}

/** Shrunk counterexample produced when `fuzzUiMachine` finds an invariant violation. */
export interface FuzzFailure<S, M> {
  readonly runIndex: number
  readonly originalLength: number
  readonly shrunkMessages: readonly M[]
  readonly state: S
  readonly message?: M
  readonly reason: string
  readonly replayToken?: string
  readonly seed?: number
  readonly reproducible?: boolean
}

/** Result of running seeded property fuzzing on a UI machine module. */
export interface FuzzReport<S, M> {
  readonly ok: boolean
  readonly seed: number
  readonly runs: number
  readonly steps: number
  readonly failure?: FuzzFailure<S, M>
  readonly replayToken?: string
  readonly reproducible?: boolean
}

const checkSequence = <S, M, E>(
  mod: UiMachineModule<S, M, E>,
  messages: readonly M[]
): { ok: true } | { ok: false; state: S; message?: M; reason: string } => {
  const invariant = mod.invariant
  let state = mod.init()
  if (invariant !== undefined && !invariant(state)) {
    return { ok: false, state, reason: "Invariant violated on initial state." }
  }
  for (const msg of messages) {
    state = mod.update(state, msg).state
    if (invariant !== undefined && !invariant(state)) {
      return { ok: false, state, message: msg, reason: "Invariant violated after applying message." }
    }
  }
  return { ok: true }
}

const shrinkSequence = <S, M, E>(
  mod: UiMachineModule<S, M, E>,
  initial: readonly M[],
  maxShrinkSteps: number
): readonly M[] => {
  let best = [...initial]
  let shrinkSteps = 0

  const fails = (candidate: readonly M[]): boolean => {
    shrinkSteps += 1
    return !checkSequence(mod, candidate).ok
  }

  // Delta-debugging chunk removal (ddmin) before fine-grained prefix/single elimination.
  let chunkSize = Math.floor(best.length / 2)
  while (chunkSize >= 1 && shrinkSteps < maxShrinkSteps && best.length > 0) {
    let reduced = false
    for (let start = 0; start < best.length && shrinkSteps < maxShrinkSteps; start += chunkSize) {
      const candidate = [...best.slice(0, start), ...best.slice(start + chunkSize)]
      if (candidate.length < best.length && fails(candidate)) {
        best = candidate
        reduced = true
        break
      }
    }
    if (!reduced) chunkSize = Math.floor(chunkSize / 2)
  }

  let improved = true
  while (improved && best.length > 0 && shrinkSteps < maxShrinkSteps) {
    improved = false
    for (let len = 0; len < best.length && shrinkSteps < maxShrinkSteps; len++) {
      const prefix = best.slice(0, len)
      if (fails(prefix)) {
        best = prefix
        improved = true
        break
      }
    }
    if (improved) continue
    for (let i = 0; i < best.length && shrinkSteps < maxShrinkSteps; i++) {
      const candidate = [...best.slice(0, i), ...best.slice(i + 1)]
      if (fails(candidate)) {
        best = candidate
        improved = true
        break
      }
    }
  }
  return best
}

const buildFailureReport = <S, M, E>(
  mod: UiMachineModule<S, M, E>,
  seed: number,
  runs: number,
  maxSteps: number,
  runIndex: number,
  steps: number,
  seq: readonly M[],
  fallbackState: S,
  fallbackMsg: M | undefined,
  maxShrinkSteps: number,
  encodeMessage: ((msg: M) => unknown) | undefined
): FuzzReport<S, M> => {
  const shrunk = shrinkSequence(mod, seq, maxShrinkSteps)
  const shrunkCheck = checkSequence(mod, shrunk)
  const failureState = shrunkCheck.ok ? fallbackState : shrunkCheck.state
  const failureMsg = !shrunkCheck.ok && shrunkCheck.message !== undefined ? shrunkCheck.message : fallbackMsg
  const encodedMessages = encodeMessage !== undefined ? shrunk.map(encodeMessage) : shrunk
  const replayToken = encodeReplayToken({
    v: 1,
    kind: "fuzz",
    seed,
    runs,
    maxSteps,
    runIndex,
    messages: encodedMessages,
  })
  return {
    ok: false,
    seed,
    runs: runIndex + 1,
    steps,
    replayToken,
    failure: {
      runIndex,
      originalLength: seq.length,
      shrunkMessages: shrunk,
      state: failureState,
      ...(failureMsg !== undefined ? { message: failureMsg } : {}),
      reason: shrunkCheck.ok ? "Invariant violated." : shrunkCheck.reason,
      replayToken,
      seed,
    },
  }
}

const runSingleFuzzPass = <S, M, E>(
  mod: UiMachineModule<S, M, E>,
  generators: readonly MessageGenerator<M>[],
  options: FuzzOptions<M>
): FuzzReport<S, M> => {
  const decoded = options.replayToken !== undefined ? decodeReplayToken(options.replayToken) : undefined
  if (decoded !== undefined && decoded.kind !== "fuzz") {
    throw new Error(`Expected "fuzz" replay token, received "${decoded.kind}".`)
  }
  const runs = options.runs ?? decoded?.runs ?? 1000
  const maxSteps = options.maxSteps ?? decoded?.maxSteps ?? 40
  const seed = normalizeSeed(Math.trunc(decoded?.seed ?? options.seed ?? 1337))
  const maxShrinkSteps = options.maxShrinkSteps ?? 256

  const initCheck = checkSequence(mod, [])
  if (!initCheck.ok) {
    const replayToken = encodeReplayToken({ v: 1, kind: "fuzz", seed, runs, maxSteps, runIndex: 0, messages: [] })
    return {
      ok: false,
      seed,
      runs: 0,
      steps: 0,
      replayToken,
      failure: {
        runIndex: 0,
        originalLength: 0,
        shrunkMessages: [],
        state: initCheck.state,
        reason: initCheck.reason,
        replayToken,
        seed,
      },
    }
  }

  if (decoded?.messages !== undefined && decoded.messages.length > 0) {
    const replayed: M[] = decoded.messages.map((raw) =>
      options.decodeMessage !== undefined ? options.decodeMessage(raw) : (raw as M)
    )
    const check = checkSequence(mod, replayed)
    if (!check.ok) {
      return buildFailureReport(
        mod,
        seed,
        1,
        replayed.length,
        decoded.runIndex ?? 0,
        replayed.length,
        replayed,
        check.state,
        check.message,
        maxShrinkSteps,
        options.encodeMessage
      )
    }
    return { ok: true, seed, runs: 1, steps: replayed.length, replayToken: options.replayToken }
  }

  if (generators.length === 0) {
    return { ok: true, seed, runs, steps: 0 }
  }

  let rng = seed
  let steps = 0
  const nextInt = (bound: number): number => {
    const safeBound = bound > 0 ? Math.trunc(bound) : 1
    rng = nextPrngState(rng)
    return prngIndex(rng, safeBound)
  }

  for (let runIndex = 0; runIndex < runs; runIndex++) {
    const length = nextInt(maxSteps) + 1
    const seq: M[] = []
    let state = mod.init()
    for (let step = 0; step < length; step++) {
      const gen = generators[nextInt(generators.length)]
      if (gen === undefined) break
      const msg = gen(nextInt)
      seq.push(msg)
      steps += 1
      state = mod.update(state, msg).state
      if (mod.invariant !== undefined && !mod.invariant(state)) {
        return buildFailureReport(
          mod,
          seed,
          runs,
          maxSteps,
          runIndex,
          steps,
          seq,
          state,
          msg,
          maxShrinkSteps,
          options.encodeMessage
        )
      }
    }
  }

  return { ok: true, seed, runs, steps }
}

const sameReportOutcome = <S, M>(a: FuzzReport<S, M>, b: FuzzReport<S, M>): boolean => {
  if (a.ok !== b.ok || a.runs !== b.runs || a.steps !== b.steps) return false
  if (!a.ok && !b.ok) {
    return a.replayToken === b.replayToken && a.failure?.runIndex === b.failure?.runIndex
  }
  return true
}

/**
 * Run seeded generative message sequences against a pure `UiMachineModule`,
 * delta-shrink any invariant violation, emit a compact `sp1_...` replay token,
 * and optionally run twice to assert deterministic reproducibility.
 */
export const fuzzUiMachine = <S, M, E = never>(
  mod: UiMachineModule<S, M, E>,
  generators: readonly MessageGenerator<M>[],
  options: FuzzOptions<M> = {}
): FuzzReport<S, M> => {
  const first = runSingleFuzzPass(mod, generators, options)
  if (options.twice !== true) return first
  const second = runSingleFuzzPass(mod, generators, options)
  const reproducible = sameReportOutcome(first, second)
  if (!reproducible) {
    const state = first.failure?.state ?? second.failure?.state ?? mod.init()
    return {
      ok: false,
      seed: first.seed,
      runs: first.runs,
      steps: first.steps,
      reproducible: false,
      ...(first.replayToken !== undefined ? { replayToken: first.replayToken } : {}),
      failure: {
        runIndex: first.failure?.runIndex ?? second.failure?.runIndex ?? 0,
        originalLength: first.failure?.originalLength ?? 0,
        shrunkMessages: first.failure?.shrunkMessages ?? [],
        state,
        reason: "Non-deterministic fuzz outcome detected during --twice reproducibility check.",
        reproducible: false,
        seed: first.seed,
        ...(first.replayToken !== undefined ? { replayToken: first.replayToken } : {}),
      },
    }
  }
  return {
    ...first,
    reproducible: true,
    ...(first.failure !== undefined ? { failure: { ...first.failure, reproducible: true } } : {}),
  }
}
