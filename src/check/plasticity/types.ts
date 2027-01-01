// Type contracts for P10 weak (observational) bisimulation plasticity equivalence.

/** One labeled transition in a plasticity LTS (`label: "tau"` marks a silent internal step). */
export interface PlasticityTransition {
  readonly from: string
  readonly to: string
  readonly label: string
  readonly isRecovery?: boolean
  /** The guard may disable this step. It is absent from the guaranteed relation. */
  readonly optional?: boolean
}

/** Labeled transition system representing one platform surface (web / mobile / narrow). */
export interface PlasticityLts {
  readonly id: string
  readonly initial: string
  readonly states: readonly string[]
  readonly recoveryTargets?: readonly string[]
  readonly transitions: readonly PlasticityTransition[]
  /** An invalid or truncated source model cannot witness equivalence. */
  readonly incompleteReason?: string
}

/** Options controlling weak bisimulation refinement. */
export interface PlasticityOptions {
  readonly preserveRecoveryTargets?: boolean
  readonly maxWitnessDepth?: number
  /** Maximum configurations per surface. */
  readonly maxConfigurations?: number
  /** Diagnostic subset search only. The bisimulation decision is independent of this bound. */
  readonly maxWitnessPairs?: number
}

/** Result of weak (observational) bisimulation between two platform surfaces. */
export interface PlasticityReport {
  readonly ok: boolean
  readonly equivalent: boolean
  readonly inconclusive?: boolean
  readonly exploredStates?: number
  readonly surfaceA: string
  readonly surfaceB: string
  readonly partitionCount: number
  readonly missingInB: readonly string[]
  readonly missingInA: readonly string[]
  readonly recoveryMismatch: readonly string[]
  readonly distinguishingTrace?: readonly string[]
  /** Distinguishes ordinary and recovery steps with the same visible name. */
  readonly witness?: { readonly surface: string; readonly steps: readonly { readonly label: string; readonly isRecovery: boolean }[] }
  readonly reason?: string
}

/** Multi-surface plasticity report comparing multiple variants against a reference model. */
export interface MultiSurfacePlasticityReport {
  readonly ok: boolean
  readonly referenceSurface: string
  readonly pairs: readonly PlasticityReport[]
}
