// lemmascript-exempt(io-adapter): Type contracts for P10 weak (observational) bisimulation plasticity equivalence.

/** One labeled transition in a plasticity LTS (`label: "tau"` marks a silent internal step). */
export interface PlasticityTransition {
  readonly from: string
  readonly to: string
  readonly label: string
  readonly isRecovery?: boolean
}

/** Labeled transition system representing one platform surface (web / mobile / narrow). */
export interface PlasticityLts {
  readonly id: string
  readonly initial: string
  readonly states: readonly string[]
  readonly recoveryTargets?: readonly string[]
  readonly transitions: readonly PlasticityTransition[]
}

/** Options controlling weak bisimulation refinement. */
export interface PlasticityOptions {
  readonly preserveRecoveryTargets?: boolean
  readonly maxWitnessDepth?: number
}

/** Result of weak (observational) bisimulation between two platform surfaces. */
export interface PlasticityReport {
  readonly ok: boolean
  readonly equivalent: boolean
  readonly surfaceA: string
  readonly surfaceB: string
  readonly partitionCount: number
  readonly missingInB: readonly string[]
  readonly missingInA: readonly string[]
  readonly recoveryMismatch: readonly string[]
  readonly distinguishingTrace?: readonly string[]
  readonly reason?: string
}

/** Multi-surface plasticity report comparing multiple variants against a reference model. */
export interface MultiSurfacePlasticityReport {
  readonly ok: boolean
  readonly referenceSurface: string
  readonly pairs: readonly PlasticityReport[]
}
