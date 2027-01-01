import {
  lAdd,
  lConst,
  linearConstraint,
  lScale,
  lSub,
  lVar,
  normalizeExactExpr,
  type LinearConstraint,
  type LinearExpr,
  type LinearSpec,
  type LinearVar,
} from "../../../check/layout/constraints"
import { checkLinearAssumptions } from "../../../check/layout/linear-proof"
import type { CssSite } from "../syntax"
import { viewportConstraints } from "../focus"
import type { CssLength } from "../lengths"
import type { MediaEnvironment } from "../media"

export type Dimension = LinearExpr
export const zero = lConst(0)
export const plus = (a: Dimension, b: Dimension): Dimension => (a.kind === "const" && a.value === 0 ? b : b.kind === "const" && b.value === 0 ? a : lAdd(a, b))
export const minus = (a: Dimension, b: Dimension): Dimension => (a === b ? zero : b.kind === "const" && b.value === 0 ? a : lSub(a, b))
export const scale = (factor: number, value: Dimension): Dimension => (factor === 0 ? zero : factor === 1 ? value : lScale(factor, value))
export const sum = (terms: readonly Dimension[]): Dimension => {
  if (terms.length < 2) return terms[0] ?? zero
  const mid = Math.floor(terms.length / 2)
  return plus(sum(terms.slice(0, mid)), sum(terms.slice(mid)))
}

export class LayoutUnsupported extends Error {
  constructor(
    readonly site: CssSite,
    message: string
  ) {
    super(message)
  }
}

class LayoutBranch extends Error {
  constructor(readonly alternatives: readonly (readonly LinearConstraint[])[]) {
    super("The geometry has more than one affine piece.")
  }
}

export interface Budget {
  remaining: number
  readonly signal?: AbortSignal
  readonly deadline?: number
}

export const budgetIssue = (budget: Budget): string | undefined => {
  if (budget.signal?.aborted) return "CSS layout evaluation was cancelled."
  if (budget.deadline !== undefined && globalThis.performance.now() >= budget.deadline) return "CSS layout evaluation reached its time limit."
  return budget.remaining <= 0 ? "CSS layout exceeded the configured state budget." : undefined
}

/** Replays layout on each feasible affine branch. The same conditions select
 * actual CSS min/max pieces, flex lines and text lines, and constrain their VCs. */
export class Geometry {
  readonly vw: Dimension
  readonly vh: Dimension
  readonly #viewport: readonly LinearConstraint[]
  readonly #variables = new Map<string, LinearVar>([
    ["vw", { name: "vw" }],
    ["vh", { name: "vh" }],
  ])
  readonly expansions: { readonly id: string; readonly base: Dimension; readonly expanded: Dimension }[] = []
  readonly #base: LinearConstraint[] = []
  readonly #path: LinearConstraint[] = []
  #cursor = 0
  #work = 0
  #derived = 0

  constructor(
    readonly site: CssSite,
    env: MediaEnvironment,
    readonly decisions: readonly (readonly LinearConstraint[])[],
    readonly budget: Budget,
    width?: number
  ) {
    this.vw = width !== undefined ? lConst(width) : env.width.lo === env.width.hi ? lConst(env.width.lo) : lVar("vw")
    this.vh = env.height.lo === env.height.hi ? lConst(env.height.lo) : lVar("vh")
    this.#viewport =
      width === undefined
        ? [
            ...viewportConstraints(env),
            linearConstraint("supported_viewport_min", lVar("vw"), ">=", lConst(320)),
            linearConstraint("supported_viewport_max", lVar("vw"), "<=", lConst(2560)),
          ]
        : [...viewportConstraints(env), linearConstraint("reflow_viewport", lVar("vw"), "=", lConst(width))]
  }

  spend(): void {
    this.#work += 1
    if (this.#work > 20_000) throw new LayoutUnsupported(this.site, "One affine layout trace exceeded 20,000 geometry operations.")
    const issue = budgetIssue({ ...this.budget, remaining: 1 })
    if (issue !== undefined) throw new LayoutUnsupported(this.site, issue)
  }

  variable(name: string, metric?: "positive" | "nonnegative" | "unbounded"): Dimension {
    const term = lVar(name)
    if (!this.#variables.has(name)) {
      this.#variables.set(name, { name })
      if (metric !== undefined) {
        if (metric !== "unbounded") this.#base.push(linearConstraint("metric_" + name, term, metric === "positive" ? ">" : ">=", zero))
      }
    }
    return term
  }

  constrain(id: string, left: Dimension, op: LinearConstraint["op"], right: Dimension): void {
    this.#base.push(linearConstraint(id, left, op, right))
  }

  expand(base: Dimension, factor: number): Dimension {
    const id = `expanded_advance_${this.expansions.length}`
    const expanded = this.variable(id)
    this.constrain(`${id}_min`, expanded, ">=", base)
    this.constrain(`${id}_max`, expanded, "<=", scale(factor, base))
    this.expansions.push({ base, expanded, id })
    return expanded
  }

  fraction(value: Dimension, numerator: number, denominator: number, prefix: string): Dimension {
    if (numerator === denominator) return value
    if (numerator === 0 || (value.kind === "const" && value.value === 0)) return zero
    if (!Number.isFinite(numerator) || !Number.isFinite(denominator) || denominator <= 0)
      throw new LayoutUnsupported(this.site, "The layout allocation does not have a finite positive divisor.")
    const name = `derived_${prefix}_${this.#derived++}`
    const result = this.variable(name)
    this.constrain(`equation_${name}`, scale(denominator, result), "=", scale(numerator, value))
    return result
  }

  get branchConstraints(): readonly LinearConstraint[] {
    return this.#path
  }

  get ambientSpec(): LinearSpec {
    return {
      name: "css_document_layout",
      logic: "QF_LRA",
      variables: [...this.#variables.values()],
      constraints: [...this.#viewport, ...this.#base],
    }
  }

  get spec(): LinearSpec {
    const prior = this.ambientSpec
    return { ...prior, constraints: [...prior.constraints, ...this.#path] }
  }

  private choose(choices: readonly (readonly LinearConstraint[])[]): number {
    this.spend()
    const next = this.#cursor++
    const decision = this.decisions[next]
    const alternatives = choices.map((part, candidate) => part.map((row, index) => ({ ...row, id: `branch_${next}_${candidate}_${index}_${row.id}` })))
    if (decision === undefined) throw new LayoutBranch(alternatives)
    const first = decision[0]?.id
    const selected = alternatives.findIndex((part) => part[0]?.id === first)
    if (selected < 0) throw new LayoutUnsupported(this.site, "The geometry branch could not be replayed.")
    this.#path.push(...decision)
    return selected
  }

  resolve(pieces: CssLength): Dimension {
    if (pieces.length === 1 && pieces[0]!.constraints.length === 0) return pieces[0]!.expression
    const selected = this.choose(pieces.map((piece) => piece.constraints))
    return pieces[selected]!.expression
  }

  atMost(a: Dimension, b: Dimension): boolean {
    const difference = normalizeExactExpr(minus(a, b))
    if (difference.coeffs.size === 0) return difference.constant[0] <= 0n
    return this.choose([[linearConstraint("at_most", a, "<=", b)], [linearConstraint("greater_than", a, ">", b)]]) === 0
  }

  /** Strict inequality is needed for greedy line breaks and zero-sized boxes. */
  lessThan(a: Dimension, b: Dimension): boolean {
    return !this.atMost(b, a)
  }

  min(a: Dimension, b: Dimension): Dimension {
    return this.atMost(a, b) ? a : b
  }

  max(a: Dimension, b: Dimension): Dimension {
    return this.atMost(a, b) ? b : a
  }
}

export const exploreGeometry = <T>(
  site: CssSite,
  env: MediaEnvironment,
  budget: Budget,
  width: number | undefined,
  layout: (geometry: Geometry) => T,
  accept: (model: T, geometry: Geometry) => void,
  incomplete: (site: CssSite, reason: string) => void
): void => {
  const pending: (readonly (readonly LinearConstraint[])[])[] = [[]]
  while (pending.length > 0) {
    const issue = budgetIssue(budget)
    if (issue !== undefined) {
      incomplete(site, issue)
      return
    }
    budget.remaining -= 1
    const geometry = new Geometry(site, env, pending.pop()!, budget, width)
    if (geometry.decisions.length === 0 && checkLinearAssumptions(geometry.spec).status === "infeasible") continue
    try {
      accept(layout(geometry), geometry)
    } catch (error: unknown) {
      if (error instanceof LayoutUnsupported) {
        incomplete(error.site, error.message)
        continue
      }
      if (!(error instanceof LayoutBranch)) throw error
      for (const alternative of error.alternatives) {
        const result = checkLinearAssumptions({ ...geometry.spec, constraints: [...geometry.spec.constraints, ...alternative] })
        if (result.status === "inconclusive") incomplete(site, result.reason)
        if (result.status === "feasible") pending.push([...geometry.decisions, alternative])
      }
    }
  }
}
