// lemmascript-exempt(test-harness): Prototype module kept or replaced in Waves 2-5.
/** Minimal rendered projection produced for one discriminated UI state. */
export interface ProjectedView {
  readonly text: string
  readonly controls: readonly string[]
  readonly roles: readonly string[]
}

/** Finding emitted by the differential state-projection oracle. */
export interface ProjectionIssue {
  readonly code: "empty-output" | "indistinguishable-states" | "missing-recovery-affordance"
  readonly state: string
  readonly message: string
}

/** Options controlling `checkStateProjections`. */
export interface ProjectionOracleOptions {
  /** Pairs of state names whose visible rendered text must differ. */
  readonly distinctPairs?: readonly (readonly [string, string])[]
  /** States that must render an actionable control or alert/status role. */
  readonly recoveryStates?: readonly string[]
}

/** Result of running the differential state-projection oracle. */
export interface ProjectionReport {
  readonly ok: boolean
  readonly checkedStates: readonly string[]
  readonly issues: readonly ProjectionIssue[]
}

const DEFAULT_DISTINCT_PAIRS: readonly (readonly [string, string])[] = [
  ["refused", "empty"],
  ["error", "empty"],
  ["loading", "empty"],
  ["uncertain", "ready"],
  ["stale", "ready"],
]

const DEFAULT_RECOVERY_STATES: readonly string[] = ["uncertain", "refused", "stale", "error"]

const normalize = (text: string): string => text.trim().replaceAll(/\s+/g, " ").toLowerCase()

const hasRecoveryAffordance = (view: ProjectedView): boolean =>
  view.controls.length > 0 || view.roles.some((r) => r === "alert" || r === "status")

/**
 * Verify that discriminated UI states (loading, empty, refused, error, stale, uncertain)
 * project to non-empty, distinguishable, accessible outputs.
 */
export const checkStateProjections = <S>(
  render: (state: S) => ProjectedView,
  states: Readonly<Record<string, S>>,
  options: ProjectionOracleOptions = {}
): ProjectionReport => {
  const names = Object.keys(states).sort()
  const rendered = new Map<string, ProjectedView>()
  const issues: ProjectionIssue[] = []

  for (const name of names) {
    const view = render(states[name]!)
    rendered.set(name, view)
    if (normalize(view.text) === "" && view.controls.length === 0) {
      issues.push({
        code: "empty-output",
        state: name,
        message: `State "${name}" rendered blank text and no controls.`,
      })
    }
  }

  for (const [a, b] of options.distinctPairs ?? DEFAULT_DISTINCT_PAIRS) {
    const viewA = rendered.get(a)
    const viewB = rendered.get(b)
    if (!viewA || !viewB) continue
    const sameText = normalize(viewA.text) === normalize(viewB.text)
    const sameControls = viewA.controls.join("\n") === viewB.controls.join("\n")
    if (sameText && sameControls) {
      issues.push({
        code: "indistinguishable-states",
        state: `${a}/${b}`,
        message: `States "${a}" and "${b}" rendered identical text and controls.`,
      })
    }
  }

  for (const name of options.recoveryStates ?? DEFAULT_RECOVERY_STATES) {
    const view = rendered.get(name)
    if (!view) continue
    if (!hasRecoveryAffordance(view)) {
      issues.push({
        code: "missing-recovery-affordance",
        state: name,
        message: `State "${name}" has no recovery control and no alert/status role.`,
      })
    }
  }

  return { ok: issues.length === 0, checkedStates: names, issues }
}
