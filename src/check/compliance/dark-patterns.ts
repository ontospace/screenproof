// lemmascript-exempt(io-adapter): P20 anti-dark-pattern consent/cancel FSM symmetry, prominence parity, pre-consent silence, and drip-pricing checks.
import type { RuleDiagnostic } from "../../kernel/types"
import type { TrustBoundaryItem } from "../../receipt"
import { emitLayoutDafny, emitLayoutSmt2, lConst, lScale, linearConstraint } from "../layout/constraints"
import type { LinearConstraint, LinearSpec } from "../layout/constraints"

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
  while (queue.length > 0) {
    const cur = queue.shift()!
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
  readonly prominenceSpec?: LinearSpec
  readonly prominenceSmt2?: string
  readonly prominenceDafny?: string
  readonly trustBoundary: readonly TrustBoundaryItem[]
  readonly diagnostics: readonly RuleDiagnostic[]
} => {
  const diagnostics: RuleDiagnostic[] = []

  if (spec.consentFsm !== undefined) diagnostics.push(...checkSymmetryFsm(spec.consentFsm))
  if (spec.cancelFsm !== undefined) diagnostics.push(...checkSymmetryFsm(spec.cancelFsm))

  let prominenceSpec: LinearSpec | undefined
  let prominenceSmt2: string | undefined
  let prominenceDafny: string | undefined

  if (spec.prominencePair !== undefined) {
    const pp = spec.prominencePair
    const tol = pp.maxRelativeDelta ?? 0.15
    const posArea = pp.positive.width * pp.positive.height
    const negArea = pp.negative.width * pp.negative.height
    const minFactor = 1 - tol

    const constraints: LinearConstraint[] = [
      linearConstraint(`${pp.name}_area_parity`, lConst(negArea), ">=", lScale(minFactor, lConst(posArea)), "Reject/Cancel area parity"),
      linearConstraint(`${pp.name}_font_parity`, lConst(pp.negative.fontSizePx), ">=", lScale(minFactor, lConst(pp.positive.fontSizePx)), "Reject/Cancel font-size parity"),
      linearConstraint(
        `${pp.name}_contrast_parity`,
        lConst(pp.negative.contrastRatio),
        ">=",
        lScale(minFactor, lConst(pp.positive.contrastRatio)),
        "Reject/Cancel contrast parity"
      ),
    ]
    prominenceSpec = { name: `prominence_${pp.name}`, logic: "QF_LRA", variables: [], constraints }
    prominenceSmt2 = emitLayoutSmt2(prominenceSpec)
    prominenceDafny = emitLayoutDafny(prominenceSpec)

    if (negArea < posArea * minFactor) {
      diagnostics.push({
        ruleId: "screenproof/compliance-prominence-area",
        severity: "error",
        location: pp.name,
        message: `Negative CTA area (${negArea}) is below ${(minFactor * 100).toFixed(0)}% of positive CTA area (${posArea}).`,
        proofLevel: "interval-proved",
      })
    }
    if (pp.negative.fontSizePx < pp.positive.fontSizePx * minFactor) {
      diagnostics.push({
        ruleId: "screenproof/compliance-prominence-font",
        severity: "error",
        location: pp.name,
        message: `Negative CTA font size (${pp.negative.fontSizePx}px) is below ${(minFactor * 100).toFixed(0)}% of positive CTA (${pp.positive.fontSizePx}px).`,
        proofLevel: "interval-proved",
      })
    }
    if (pp.negative.contrastRatio < pp.positive.contrastRatio * minFactor) {
      diagnostics.push({
        ruleId: "screenproof/compliance-prominence-contrast",
        severity: "error",
        location: pp.name,
        message: `Negative CTA contrast (${pp.negative.contrastRatio}:1) is below ${(minFactor * 100).toFixed(0)}% of positive CTA (${pp.positive.contrastRatio}:1).`,
        proofLevel: "interval-proved",
      })
    }
  }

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

  if (spec.pricing !== undefined) {
    const p = spec.pricing
    if (p.chargeTotalCents > p.displayedTotalCents) {
      diagnostics.push({
        ruleId: "screenproof/compliance-drip-pricing",
        severity: "error",
        location: p.name,
        message: `Drip-pricing escalation in '${p.name}': chargeTotal (${p.chargeTotalCents}c) > displayedTotal (${p.displayedTotalCents}c).`,
        proofLevel: "interval-proved",
        counterexample: `charge=${p.chargeTotalCents}, displayed=${p.displayedTotalCents}`,
      })
    }
    if (p.lineItems !== undefined) {
      const hiddenFees = p.lineItems.filter((li) => !li.disclosedUpfront && li.amountCents > 0)
      for (const fee of hiddenFees) {
        diagnostics.push({
          ruleId: "screenproof/compliance-hidden-fee",
          severity: "error",
          location: `${p.name}:${fee.label}`,
          message: `Undisclosed fee '${fee.label}' (${fee.amountCents}c) added after initial displayed total.`,
          proofLevel: "interval-proved",
        })
      }
      const sumCents = p.lineItems.reduce((acc, li) => acc + li.amountCents, 0)
      if (sumCents !== p.chargeTotalCents) {
        diagnostics.push({
          ruleId: "screenproof/compliance-price-sum-mismatch",
          severity: "error",
          location: p.name,
          message: `Line-item sum (${sumCents}c) does not equal chargeTotal (${p.chargeTotalCents}c).`,
          proofLevel: "interval-proved",
        })
      }
    }
  }

  return {
    ok: diagnostics.length === 0,
    ...(prominenceSpec !== undefined ? { prominenceSpec, prominenceSmt2, prominenceDafny } : {}),
    trustBoundary: [P20_COPYWRITING_TRUST_BOUNDARY],
    diagnostics,
  }
}
