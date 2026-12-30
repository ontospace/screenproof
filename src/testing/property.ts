// lemmascript-exempt(test-harness): Prototype module kept or replaced in Waves 2-5.
import type { UiMachineModule } from "../machine"
import { nextPrngState, normalizeSeed, prngIndex } from "./prng"

/** Generator producing one message from a deterministic integer index source. */
export type MessageGenerator<M> = (nextInt: (bound: number) => number) => M

/** Options for `fuzzUiMachine`. */
export interface FuzzOptions {
  /** Number of independent message sequences to execute (default `1000`). */
  readonly runs?: number
  /** Maximum number of messages per sequence (default `40`). */
  readonly maxSteps?: number
  /** Deterministic starting seed (default `1337`). */
  readonly seed?: number
}

/** Shrunk counterexample produced when `fuzzUiMachine` finds an invariant violation. */
export interface FuzzFailure<S, M> {
  readonly runIndex: number
  readonly originalLength: number
  readonly shrunkMessages: readonly M[]
  readonly state: S
  readonly message?: M
  readonly reason: string
}

/** Result of running seeded property fuzzing on a UI machine module. */
export interface FuzzReport<S, M> {
  readonly ok: boolean
  readonly seed: number
  readonly runs: number
  readonly steps: number
  readonly failure?: FuzzFailure<S, M>
}

/** One concrete input/output witness for human review of spec intent. */
export interface BoundaryWitness<S, M, E = never> {
  readonly label: string
  readonly before: S
  readonly message: M
  readonly after: S
  readonly effects: readonly E[]
  readonly invariantOk: boolean
}

const checkSequence = <S, M, E>(
  mod: UiMachineModule<S, M, E>,
  messages: readonly M[]
): { ok: true } | { ok: false; state: S; message?: M; reason: string } => {
  const invariant = mod.invariant
  let state = mod.init()
  if (invariant && !invariant(state)) {
    return { ok: false, state, reason: "Invariant violated on initial state." }
  }
  for (const msg of messages) {
    state = mod.update(state, msg).state
    if (invariant && !invariant(state)) {
      return { ok: false, state, message: msg, reason: "Invariant violated after applying message." }
    }
  }
  return { ok: true }
}

const shrinkSequence = <S, M, E>(mod: UiMachineModule<S, M, E>, initial: readonly M[]): readonly M[] => {
  let best = [...initial]
  let improved = true
  while (improved && best.length > 0) {
    improved = false
    for (let len = 0; len < best.length; len++) {
      const prefix = best.slice(0, len)
      if (!checkSequence(mod, prefix).ok) {
        best = prefix
        improved = true
        break
      }
    }
    if (improved) continue
    for (let i = 0; i < best.length; i++) {
      const candidate = [...best.slice(0, i), ...best.slice(i + 1)]
      if (!checkSequence(mod, candidate).ok) {
        best = candidate
        improved = true
        break
      }
    }
  }
  return best
}

/**
 * Run seeded generative message sequences against a pure `UiMachineModule`
 * and delta-shrink any invariant violation to a minimal replay trace.
 */
export const fuzzUiMachine = <S, M, E = never>(
  mod: UiMachineModule<S, M, E>,
  generators: readonly MessageGenerator<M>[],
  options: FuzzOptions = {}
): FuzzReport<S, M> => {
  const runs = options.runs ?? 1000
  const maxSteps = options.maxSteps ?? 40
  const seed = normalizeSeed(Math.trunc(options.seed ?? 1337))
  let rng = seed
  let steps = 0

  const nextInt = (bound: number): number => {
    const safeBound = bound > 0 ? Math.trunc(bound) : 1
    rng = nextPrngState(rng)
    return prngIndex(rng, safeBound)
  }

  const initCheck = checkSequence(mod, [])
  if (!initCheck.ok) {
    return {
      ok: false,
      seed,
      runs: 0,
      steps: 0,
      failure: {
        runIndex: 0,
        originalLength: 0,
        shrunkMessages: [],
        state: initCheck.state,
        reason: initCheck.reason,
      },
    }
  }

  if (generators.length === 0) {
    return { ok: true, seed, runs, steps: 0 }
  }

  for (let runIndex = 0; runIndex < runs; runIndex++) {
    const length = nextInt(maxSteps) + 1
    const seq: M[] = []
    let state = mod.init()
    for (let step = 0; step < length; step++) {
      const gen = generators[nextInt(generators.length)]!
      const msg = gen(nextInt)
      seq.push(msg)
      steps += 1
      state = mod.update(state, msg).state
      if (mod.invariant && !mod.invariant(state)) {
        const shrunk = shrinkSequence(mod, seq)
        const shrunkCheck = checkSequence(mod, shrunk)
        const failureState = shrunkCheck.ok ? state : shrunkCheck.state
        const failureMsg = !shrunkCheck.ok && shrunkCheck.message !== undefined ? shrunkCheck.message : msg
        return {
          ok: false,
          seed,
          runs: runIndex + 1,
          steps,
          failure: {
            runIndex,
            originalLength: seq.length,
            shrunkMessages: shrunk,
            state: failureState,
            ...(failureMsg !== undefined ? { message: failureMsg } : {}),
            reason: shrunkCheck.ok ? "Invariant violated." : shrunkCheck.reason,
          },
        }
      }
    }
  }

  return { ok: true, seed, runs, steps }
}

/** Generate concrete `(before, message, after)` boundary witnesses for human review. */
export const generateBoundaryWitnesses = <S, M, E = never>(
  mod: UiMachineModule<S, M, E>,
  samples: readonly { readonly label: string; readonly message: M }[]
): readonly BoundaryWitness<S, M, E>[] => {
  const out: BoundaryWitness<S, M, E>[] = []
  let state = mod.init()
  for (const sample of samples) {
    const before = state
    const result = mod.update(before, sample.message)
    const after = result.state
    const invariantOk = mod.invariant ? mod.invariant(after) : true
    out.push({
      label: sample.label,
      before,
      message: sample.message,
      after,
      effects: result.effects ?? [],
      invariantOk,
    })
    state = after
  }
  return out
}
