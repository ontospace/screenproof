// P20 anti-dark-pattern consent/cancel FSM symmetry, prominence parity, pre-consent silence, and drip-pricing checks.
import type { RuleDiagnostic } from "../../kernel/types"
import type { TrustBoundaryItem } from "../../receipt"
import { checkProminence, checkPricing } from "./geometry"
import type { LinearSpec } from "../layout/constraints"
import { modelIssue } from "../layout/proof-result"

/** Explicit trust-boundary disclosure required for every P20 compliance report. */
export const P20_COPYWRITING_TRUST_BOUNDARY: TrustBoundaryItem = {
  surface: "Natural-language copywriting (confirmshaming, deceptive wording, ambiguity)",
  reason: "Formal FSM, geometry, and arithmetic checks verify structural symmetry and pricing equality, not natural-language persuasion.",
  mitigation: "Pair P20 checks with human legal/UX copy review.",
}

/** One transition in a consent or subscription-cancellation FSM. */
export interface ComplianceTransition {
  readonly from: string
  readonly to: string
  readonly action: string
}

/** FSM specification for consent (`d(Reject) <= d(Accept)`) or cancellation (`d(Cancel) <= d(Subscribe)`). */
export interface SymmetryFsmSpec {
  readonly name: string
  readonly initial: string
  readonly positiveGoal: string
  readonly negativeGoal: string
  readonly positiveLabel: string
  readonly negativeLabel: string
  readonly transitions: readonly ComplianceTransition[]
}

/** Visual prominence metrics for one CTA button pair. */
export interface ProminenceMetrics {
  readonly width: number
  readonly height: number
  readonly fontSizePx: number
  readonly contrastRatio: number
}

/** Non-essential consent toggle initial state. */
export interface ConsentToggle {
  readonly id: string
  readonly category: "essential" | "analytics" | "marketing" | "personalization"
  readonly initialChecked: boolean
}

/** Checkout pricing summary in exact integer minor units (e.g. cents). */
export interface DripPricingSpec {
  readonly name: string
  readonly displayedTotalCents: number
  readonly chargeTotalCents: number
  readonly lineItems?: readonly { readonly label: string; readonly amountCents: number; readonly disclosedUpfront: boolean }[]
}

/** Full P20 anti-dark-pattern compliance input specification. */
export interface DarkPatternSpec {
  readonly consentFsm?: SymmetryFsmSpec
  readonly cancelFsm?: SymmetryFsmSpec
  readonly prominencePair?: {
    readonly name: string
    readonly positive: ProminenceMetrics
    readonly negative: ProminenceMetrics
    /** Allowed relative disparity (default `0.15` = 15%). */
    readonly maxRelativeDelta?: number
  }
  readonly preConsentRequests?: readonly string[]
  readonly preConsentCookies?: readonly string[]
  readonly toggles?: readonly ConsentToggle[]
  readonly pricing?: DripPricingSpec
}

const bfsShortestPath = (initial: string, goal: string, transitions: readonly ComplianceTransition[]): readonly string[] | undefined => {
  if (initial === goal) return [initial]
  const adj = new Map<string, ComplianceTransition[]>()
  for (const t of transitions) {
    const list = adj.get(t.from) ?? []
    list.push(t)
    adj.set(t.from, list)
  }
  const visited = new Set<string>([initial])
  const queue: { state: string; path: string[] }[] = [{ state: initial, path: [initial] }]
  let head = 0
  while (head < queue.length) {
    const cur = queue[head]
    head += 1
    if (cur === undefined) break
    for (const edge of adj.get(cur.state) ?? []) {
      if (visited.has(edge.to)) continue
      const nextPath = [...cur.path, `${edge.action}->${edge.to}`]
      if (edge.to === goal) return nextPath
      visited.add(edge.to)
      queue.push({ state: edge.to, path: nextPath })
    }
  }
  return undefined
}

const checkSymmetryFsm = (fsm: SymmetryFsmSpec): readonly RuleDiagnostic[] => {
  const diagnostics: RuleDiagnostic[] = []
  const posPath = bfsShortestPath(fsm.initial, fsm.positiveGoal, fsm.transitions)
  const negPath = bfsShortestPath(fsm.initial, fsm.negativeGoal, fsm.transitions)
  const posDist = posPath !== undefined ? posPath.length - 1 : Number.POSITIVE_INFINITY
  const negDist = negPath !== undefined ? negPath.length - 1 : Number.POSITIVE_INFINITY

  if (!posPath || fsm.positiveGoal === fsm.negativeGoal) {
    return [modelIssue("screenproof/compliance-fsm-asymmetry", fsm.name, "Symmetry requires distinct choices and a reachable positive goal.")]
  }
  if (negDist > posDist) {
    diagnostics.push({
      ruleId: "screenproof/compliance-fsm-asymmetry",
      severity: "error",
      location: fsm.name,
      message: `Asymmetric flow in '${fsm.name}': d(${fsm.negativeLabel})=${String(negDist)} > d(${fsm.positiveLabel})=${String(posDist)}.`,
      proofLevel: "model-checked",
      counterexample: `${fsm.negativeLabel}=[${(negPath ?? ["unreachable"]).join(" ")}] vs ${fsm.positiveLabel}=[${(posPath ?? ["unreachable"]).join(" ")}]`,
    })
  }
  return diagnostics
}

/**
 * P20: Anti-dark-pattern verifier covering FSM shortest-path symmetry, visual prominence parity
 * (`LinearConstraint` `QF_LRA`), pre-consent silence / `false` initial non-essential toggles, and zero drip-pricing arithmetic.
 * Explicitly discloses that natural-language copywriting is out of scope.
 */
export const checkDarkPatterns = (
  spec: DarkPatternSpec
): {
  readonly ok: boolean
  readonly checkedCount: number
  readonly inconclusive: boolean
  readonly pricingSpec?: LinearSpec
  readonly prominenceSpec?: LinearSpec
  readonly prominenceSmt2?: string
  readonly prominenceDafny?: string
  readonly trustBoundary: readonly TrustBoundaryItem[]
  readonly diagnostics: readonly RuleDiagnostic[]
} => {
  const diagnostics: RuleDiagnostic[] = []

  if (spec.consentFsm !== undefined) diagnostics.push(...checkSymmetryFsm(spec.consentFsm))
  if (spec.cancelFsm !== undefined) diagnostics.push(...checkSymmetryFsm(spec.cancelFsm))

  const prominence = spec.prominencePair ? checkProminence(spec.prominencePair) : undefined
  const pricing = spec.pricing ? checkPricing(spec.pricing) : undefined
  diagnostics.push(...(prominence?.diagnostics ?? []), ...(pricing?.diagnostics ?? []))
  const checkedCount =
    (prominence?.checkedCount ?? 0) +
    (pricing?.checkedCount ?? 0) +
    Number(spec.consentFsm !== undefined) +
    Number(spec.cancelFsm !== undefined) +
    Number(spec.preConsentRequests !== undefined) +
    Number(spec.preConsentCookies !== undefined) +
    (spec.toggles?.length ?? 0)

  for (const req of spec.preConsentRequests ?? []) {
    diagnostics.push({
      ruleId: "screenproof/compliance-pre-consent-request",
      severity: "error",
      location: `pre-consent:${req}`,
      message: `Non-essential network request '${req}' fired before explicit consent.`,
      proofLevel: "static-ir-proved",
    })
  }
  for (const cookie of spec.preConsentCookies ?? []) {
    diagnostics.push({
      ruleId: "screenproof/compliance-pre-consent-cookie",
      severity: "error",
      location: `pre-consent:${cookie}`,
      message: `Non-essential cookie '${cookie}' was written before explicit consent.`,
      proofLevel: "static-ir-proved",
    })
  }
  for (const toggle of spec.toggles ?? []) {
    if (toggle.category !== "essential" && toggle.initialChecked) {
      diagnostics.push({
        ruleId: "screenproof/compliance-prechecked-toggle",
        severity: "error",
        location: `toggle:${toggle.id}`,
        message: `Non-essential consent toggle '${toggle.id}' (${toggle.category}) defaults to checked/true.`,
        proofLevel: "static-ir-proved",
      })
    }
  }

  return {
    ok: diagnostics.length === 0,
    checkedCount,
    inconclusive: diagnostics.some((d) => d.severity === "inconclusive"),
    ...(prominence ? { prominenceSpec: prominence.spec, prominenceSmt2: prominence.smt2, prominenceDafny: prominence.dafny } : {}),
    ...(pricing ? { pricingSpec: pricing.spec } : {}),
    trustBoundary: [P20_COPYWRITING_TRUST_BOUNDARY],
    diagnostics,
  }
}
