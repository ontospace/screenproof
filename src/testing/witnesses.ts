// Boundary witness generation and invariant strength mutation testing.
import type { UiMachineModule } from "../machine"
import { fuzzUiMachine, type MessageGenerator } from "./fuzzer"

/** One concrete input/output witness for human review of spec intent. */
export interface BoundaryWitness<S, M, E = never> {
  readonly label: string
  readonly before: S
  readonly message: M
  readonly after: S
  readonly effects: readonly E[]
  readonly invariantOk: boolean
}

/** Category of generated portable boundary input witness. */
export type BoundaryCategory = "empty" | "singleton" | "max-length" | "unicode-rtl" | "safe-integer" | "whitespace"

/** One canonical boundary input value generated for edge-case testing. */
export interface BoundaryValueWitness {
  readonly category: BoundaryCategory
  readonly label: string
  readonly value: string | number | readonly unknown[]
}

/** Options configuring `generateBoundaryValues` / `generateBoundaryWitnesses(options)`. */
export interface BoundaryInputOptions {
  /** Length for generated `max-length` string/array witnesses (default `256`). */
  readonly maxLength?: number
  /** Categories to include (defaults to all categories). */
  readonly categories?: readonly BoundaryCategory[]
}

/** Options for `checkInvariantStrength`. */
export interface InvariantStrengthOptions<S, M = never, E = never> {
  readonly seed?: number
  /** Explicit perturbed states to test against the invariant. */
  readonly perturbations?: readonly S[]
  /** Optional mutated machine modules run with `generators`. */
  readonly mutants?: readonly UiMachineModule<S, M, E>[]
  /** Message generators used when `mutants` are supplied. */
  readonly generators?: readonly MessageGenerator<M>[]
  readonly runs?: number
  readonly maxSteps?: number
  /** Optional invariant source string checked for trivial `return true` tautologies. */
  readonly source?: string
}

/** Outcome of mutation-testing an invariant for vacuity. */
export interface InvariantStrengthReport<S = unknown> {
  readonly strong: boolean
  readonly vacuous: boolean
  readonly isTautology: boolean
  readonly mutantsKilled: number
  readonly mutantsTotal: number
  readonly perturbationsTested: number
  readonly perturbationsRejected: number
  readonly survivingSample?: S
  readonly reason: string
}

const DEFAULT_CATEGORIES: readonly BoundaryCategory[] = ["empty", "singleton", "max-length", "unicode-rtl", "safe-integer", "whitespace"]
const DEFAULT_MAX_LENGTH = 256
const DEFAULT_MAX_PERTURBATIONS = 64
const DEFAULT_MUTANT_RUNS = 100
const DEFAULT_MUTANT_MAX_STEPS = 20
const DEFAULT_MUTANT_SEED = 42

/** Generate canonical boundary input witnesses (empty, singleton, max-length, Unicode/RTL, safe integers). */
export const generateBoundaryValues = (options: BoundaryInputOptions = {}): readonly BoundaryValueWitness[] => {
  const maxLength = Math.max(1, Math.trunc(options.maxLength ?? DEFAULT_MAX_LENGTH))
  const categories = new Set<BoundaryCategory>(options.categories ?? DEFAULT_CATEGORIES)
  const out: BoundaryValueWitness[] = []

  if (categories.has("empty")) {
    out.push({ category: "empty", label: "empty-string", value: "" })
    out.push({ category: "empty", label: "empty-array", value: [] })
  }
  if (categories.has("singleton")) {
    out.push({ category: "singleton", label: "singleton-string", value: "a" })
    out.push({ category: "singleton", label: "singleton-array", value: ["item"] })
  }
  if (categories.has("max-length")) {
    out.push({ category: "max-length", label: `max-length-string-${maxLength}`, value: "a".repeat(maxLength) })
    out.push({ category: "max-length", label: `max-length-array-${maxLength}`, value: Array.from({ length: maxLength }, (_, i) => i) })
  }
  if (categories.has("unicode-rtl")) {
    out.push({ category: "unicode-rtl", label: "rtl-arabic-override", value: "\u202Eمرحبا بالعالم\u202C" })
    out.push({ category: "unicode-rtl", label: "combining-mark", value: "cafe\u0301" })
    out.push({ category: "unicode-rtl", label: "cjk-and-emoji", value: "日本語テスト 🚀👩🏽‍💻" })
  }
  if (categories.has("safe-integer")) {
    out.push({ category: "safe-integer", label: "zero", value: 0 })
    out.push({ category: "safe-integer", label: "minus-one", value: -1 })
    out.push({ category: "safe-integer", label: "one", value: 1 })
    out.push({ category: "safe-integer", label: "max-safe-integer", value: Number.MAX_SAFE_INTEGER })
    out.push({ category: "safe-integer", label: "min-safe-integer", value: Number.MIN_SAFE_INTEGER })
  }
  if (categories.has("whitespace")) {
    out.push({ category: "whitespace", label: "spaces", value: "   " })
    out.push({ category: "whitespace", label: "tabs-and-newlines", value: "\t\n\r" })
  }

  return out
}

const generateMachineWitnesses = <S, M, E = never>(
  mod: UiMachineModule<S, M, E>,
  samples: readonly { readonly label: string; readonly message: M }[]
): readonly BoundaryWitness<S, M, E>[] => {
  const out: BoundaryWitness<S, M, E>[] = []
  let state = mod.init()
  for (const sample of samples) {
    const before = state
    const result = mod.update(before, sample.message)
    const after = result.state
    const invariantOk = mod.invariant !== undefined ? mod.invariant(after) : true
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

/** Callable overload type supporting both machine witnesses and canonical boundary input witnesses. */
export interface GenerateBoundaryWitnessesFn {
  <S, M, E = never>(mod: UiMachineModule<S, M, E>, samples: readonly { readonly label: string; readonly message: M }[]): readonly BoundaryWitness<S, M, E>[]
  (options?: BoundaryInputOptions): readonly BoundaryValueWitness[]
}

const isUiMachineModule = (val: unknown): val is UiMachineModule<unknown, unknown, unknown> =>
  typeof val === "object" && val !== null && typeof (val as Record<string, unknown>)["init"] === "function" && typeof (val as Record<string, unknown>)["update"] === "function"

/**
 * Generate concrete `(before, message, after)` machine witnesses when called with
 * `(mod, samples)`, or canonical boundary input witnesses when called with `(options?)`.
 */
export const generateBoundaryWitnesses: GenerateBoundaryWitnessesFn = ((
  modOrOptions?: UiMachineModule<unknown, unknown, unknown> | BoundaryInputOptions,
  samples?: readonly { readonly label: string; readonly message: unknown }[]
) => {
  if (isUiMachineModule(modOrOptions) && Array.isArray(samples)) {
    return generateMachineWitnesses(modOrOptions, samples)
  }
  return generateBoundaryValues(modOrOptions as BoundaryInputOptions | undefined)
}) as GenerateBoundaryWitnessesFn

const isTautologySource = (source: string): boolean => {
  const compact = source.replaceAll(/\s+/g, " ")
  return /invariant\s*=\s*\([^)]*\)\s*(?::\s*boolean\s*)?=>\s*(?:\{\s*return\s+true\s*;?\s*\}|true\b)/.test(compact)
}

const mutatePrimitive = (value: unknown): unknown[] => {
  if (typeof value === "number") {
    return [-1, 0, value + 1, value - 1, Number.MAX_SAFE_INTEGER, Number.MIN_SAFE_INTEGER, Number.NaN]
  }
  if (typeof value === "string") {
    return ["", " ", "\u202Ertl\u202C", "a".repeat(257)]
  }
  if (typeof value === "boolean") {
    return [!value]
  }
  if (Array.isArray(value)) {
    return [[], [...value, ...value, "boundary"]]
  }
  return []
}

const synthesizePerturbations = <S>(base: S, maxCount = DEFAULT_MAX_PERTURBATIONS): S[] => {
  const results: S[] = []
  const seen = new Set<string>()
  const push = (candidate: unknown): void => {
    if (results.length >= maxCount) return
    let key: string
    try {
      key = JSON.stringify(candidate) ?? String(candidate)
    } catch {
      key = String(candidate)
    }
    if (seen.has(key)) return
    seen.add(key)
    results.push(candidate as S)
  }

  for (const prim of mutatePrimitive(base)) push(prim)
  if (typeof base === "object" && base !== null && !Array.isArray(base)) {
    const rec = base as Record<string, unknown>
    const keys = Object.keys(rec).sort()
    for (const key of keys) {
      const val = rec[key]
      for (const mutated of mutatePrimitive(val)) {
        push({ ...rec, [key]: mutated })
      }
      if (typeof val === "object" && val !== null && !Array.isArray(val)) {
        const innerRec = val as Record<string, unknown>
        for (const innerKey of Object.keys(innerRec).sort()) {
          for (const innerMut of mutatePrimitive(innerRec[innerKey])) {
            push({ ...rec, [key]: { ...innerRec, [innerKey]: innerMut } })
          }
        }
      }
    }
  }
  return results
}

const safeCallInvariant = <S>(invariant: (state: S) => boolean, state: S): boolean => {
  try {
    return invariant(state)
  } catch {
    return false
  }
}

/**
 * Mutation-test an invariant against perturbed states (and optional mutated machines)
 * to flag vacuous invariants that never reject invalid states.
 */
export const checkInvariantStrength = <S, M = never, E = never>(mod: UiMachineModule<S, M, E>, options: InvariantStrengthOptions<S, M, E> = {}): InvariantStrengthReport<S> => {
  const mutants = options.mutants ?? []
  const generators = options.generators ?? []

  if (options.source !== undefined && isTautologySource(options.source)) {
    return {
      strong: false,
      vacuous: true,
      isTautology: true,
      mutantsKilled: 0,
      mutantsTotal: mutants.length,
      perturbationsTested: 0,
      perturbationsRejected: 0,
      reason: "Invariant source trivially returns true.",
    }
  }

  const invariant = mod.invariant
  if (invariant === undefined) {
    return {
      strong: false,
      vacuous: true,
      isTautology: false,
      mutantsKilled: 0,
      mutantsTotal: mutants.length,
      perturbationsTested: 0,
      perturbationsRejected: 0,
      reason: "Module does not define an invariant.",
    }
  }

  const perturbations = options.perturbations ?? synthesizePerturbations(mod.init())
  let rejected = 0
  let survivingSample: S | undefined
  for (const perturbed of perturbations) {
    if (!safeCallInvariant(invariant, perturbed)) {
      rejected += 1
    } else if (survivingSample === undefined) {
      survivingSample = perturbed
    }
  }

  let mutantsKilled = 0
  if (mutants.length > 0 && generators.length > 0) {
    for (const mutant of mutants) {
      const report = fuzzUiMachine({ ...mutant, invariant }, generators, {
        runs: options.runs ?? DEFAULT_MUTANT_RUNS,
        maxSteps: options.maxSteps ?? DEFAULT_MUTANT_MAX_STEPS,
        seed: options.seed ?? DEFAULT_MUTANT_SEED,
      })
      if (!report.ok) mutantsKilled += 1
    }
  }

  const totalKills = rejected + mutantsKilled
  const vacuous = totalKills === 0
  const reason = vacuous
    ? `Vacuous invariant: accepted all ${perturbations.length} perturbation(s) and killed 0/${mutants.length} mutant(s).`
    : `Invariant rejected ${rejected}/${perturbations.length} perturbation(s) and killed ${mutantsKilled}/${mutants.length} mutant(s).`

  return {
    strong: !vacuous,
    vacuous,
    isTautology: false,
    mutantsKilled,
    mutantsTotal: mutants.length,
    perturbationsTested: perturbations.length,
    perturbationsRejected: rejected,
    ...(survivingSample !== undefined ? { survivingSample } : {}),
    reason,
  }
}
