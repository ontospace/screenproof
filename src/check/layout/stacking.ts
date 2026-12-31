// lemmascript-exempt(io-adapter): 2.5D stacking-context P13a Focus-Not-Obscured, P13b InContext anti-clickjacking, and P15 Visual/Focus-Order checks.
import type { RuleDiagnostic } from "../../kernel/types"
import type { EngineReceipt } from "../../receipt"
import { emitLayoutDafny, emitLayoutSmt2, lConst, lSub, linearConstraint, mintLayoutIntervalReceipt } from "./constraints"
import type { LinearConstraint, LinearSpec } from "./constraints"
import { interval, intervalProduct, pointInterval } from "./interval"
import type { Interval } from "./interval"

/** Floating overlay participating in 2.5D stacking checks. */
export interface StackingOverlay {
  readonly id: string
  readonly x: number
  readonly y: number
  readonly width: number
  readonly height: number
  readonly zIndex: number
  readonly stackingContextId?: string
  readonly pointerEvents?: "auto" | "none"
  readonly ariaHidden?: boolean
  readonly opacity?: number | Interval
  readonly isIntentionalDialog?: boolean
}

/** Focusable target rectangle for P13a Focus-Not-Obscured. */
export interface FocusTarget {
  readonly id: string
  readonly x: number
  readonly y: number
  readonly width: number
  readonly height: number
  readonly zIndex?: number
  readonly stackingContextId?: string
}

/** Input specification for P13a Focus-Not-Obscured check. */
export interface FocusNotObscuredSpec {
  readonly viewportHeight: number
  readonly scrollPaddingTop: number
  readonly scrollPaddingBottom: number
  readonly fixedTopHeight: number
  readonly fixedBottomHeight: number
  readonly targets: readonly FocusTarget[]
  readonly floatingOverlays?: readonly StackingOverlay[]
}

const boxesOverlap = (a: { x: number; y: number; width: number; height: number }, b: { x: number; y: number; width: number; height: number }, eps = 1e-6): boolean =>
  a.x < b.x + b.width - eps && a.x + a.width > b.x + eps && a.y < b.y + b.height - eps && a.y + a.height > b.y + eps

/**
 * P13a: 2.5D stacking-context Focus-Not-Obscured check (WCAG 2.4.11 / 2.4.12).
 * Verifies scroll padding covers sticky headers/footers, unobstructed scrollport fits targets, and floating overlays do not cover focused targets.
 */
export const checkFocusNotObscured = (
  spec: FocusNotObscuredSpec
): {
  readonly ok: boolean
  readonly linearSpec: LinearSpec
  readonly smt2: string
  readonly dafny: string
  readonly diagnostics: readonly RuleDiagnostic[]
  readonly receipt?: EngineReceipt
} => {
  const diagnostics: RuleDiagnostic[] = []
  const properties: LinearConstraint[] = [
    linearConstraint("scroll_pad_top", lConst(spec.scrollPaddingTop), ">=", lConst(spec.fixedTopHeight), "scroll-padding-top covers fixed top header"),
    linearConstraint("scroll_pad_bottom", lConst(spec.scrollPaddingBottom), ">=", lConst(spec.fixedBottomHeight), "scroll-padding-bottom covers fixed bottom footer"),
  ]
  const unobstructedHeight = spec.viewportHeight - spec.fixedTopHeight - spec.fixedBottomHeight
  let assertions = 2

  if (spec.scrollPaddingTop < spec.fixedTopHeight) {
    diagnostics.push({
      ruleId: "screenproof/focus-obscured-top",
      severity: "error",
      location: "scroll-padding-top",
      message: `Sticky/fixed top chrome (${spec.fixedTopHeight}px) exceeds scroll-padding-top (${spec.scrollPaddingTop}px), obscuring focused targets.`,
      proofLevel: "interval-proved",
    })
  }
  if (spec.scrollPaddingBottom < spec.fixedBottomHeight) {
    diagnostics.push({
      ruleId: "screenproof/focus-obscured-bottom",
      severity: "error",
      location: "scroll-padding-bottom",
      message: `Sticky/fixed bottom chrome (${spec.fixedBottomHeight}px) exceeds scroll-padding-bottom (${spec.scrollPaddingBottom}px), obscuring focused targets.`,
      proofLevel: "interval-proved",
    })
  }

  for (const t of spec.targets) {
    assertions += 1
    properties.push(linearConstraint(`${t.id}_fits_scrollport`, lSub(lConst(spec.viewportHeight), lConst(spec.fixedTopHeight + spec.fixedBottomHeight)), ">=", lConst(t.height)))
    if (unobstructedHeight < t.height) {
      diagnostics.push({
        ruleId: "screenproof/focus-scrollport-too-small",
        severity: "error",
        location: t.id,
        message: `Unobstructed scrollport height (${unobstructedHeight}px) is smaller than focus target '${t.id}' (${t.height}px).`,
        proofLevel: "interval-proved",
      })
    }
    const targetZ = t.zIndex ?? 0
    for (const ov of spec.floatingOverlays ?? []) {
      if (ov.pointerEvents === "none" || ov.ariaHidden === true || ov.isIntentionalDialog === true) continue
      if (ov.zIndex <= targetZ && (ov.stackingContextId ?? "root") === (t.stackingContextId ?? "root")) continue
      assertions += 1
      if (boxesOverlap(t, ov)) {
        diagnostics.push({
          ruleId: "screenproof/focus-obscured-overlay",
          severity: "error",
          location: `${t.id}<-${ov.id}`,
          message: `Floating overlay '${ov.id}' (z=${ov.zIndex}) obscures focused target '${t.id}' (z=${targetZ}).`,
          proofLevel: "interval-proved",
        })
      }
    }
  }

  const linearSpec: LinearSpec = { name: "focus_not_obscured", logic: "QF_LRA", variables: [], constraints: [], properties }
  const ok = diagnostics.length === 0
  return {
    ok,
    linearSpec,
    smt2: emitLayoutSmt2(linearSpec),
    dafny: emitLayoutDafny(linearSpec),
    diagnostics,
    receipt: ok ? mintLayoutIntervalReceipt("screenproof/focus-not-obscured", "p13a", true, assertions) : undefined,
  }
}

/** Sensitive action element protected by P13b InContext anti-clickjacking. */
export interface SensitiveActionNode {
  readonly id: string
  readonly x: number
  readonly y: number
  readonly width: number
  readonly height: number
  readonly zIndex: number
  readonly stackingContextId?: string
  /** Ancestor opacity chain: static numbers or outward-rounded animated intervals. */
  readonly ancestorOpacities?: readonly (number | Interval)[]
  readonly minVisibleOpacity?: number
}

/** Input specification for P13b InContext anti-clickjacking. */
export interface ClickjackingSpec {
  readonly actions: readonly SensitiveActionNode[]
  readonly overlays: readonly StackingOverlay[]
  readonly frameAncestorsCsp?: string
}

const isValidFrameAncestors = (policy: string | undefined): { readonly ok: boolean; readonly reason?: string } => {
  if (policy === undefined || policy.trim().length === 0) return { ok: false, reason: "missing CSP frame-ancestors directive" }
  const tokens = policy.trim().split(/\s+/)
  if (tokens.includes("*")) return { ok: false, reason: "CSP frame-ancestors allows wildcard '*'" }
  if (tokens.includes("'none'") || tokens.includes("'self'")) return { ok: true }
  const hasExplicitOrigin = tokens.some((t) => t.startsWith("https://"))
  return hasExplicitOrigin ? { ok: true } : { ok: false, reason: `CSP frame-ancestors '${policy}' lacks 'none', 'self', or https:// allowlist` }
}

/**
 * P13b: 2.5D InContext anti-clickjacking verifier.
 * Checks overlays over sensitive actions, computes static opacity product in `QF_LRA` or outward-rounded `interval-proved` animated opacity bounds, and validates `frame-ancestors`.
 */
export const checkInContextClickjacking = (
  spec: ClickjackingSpec
): {
  readonly ok: boolean
  readonly linearSpec: LinearSpec
  readonly smt2: string
  readonly dafny: string
  readonly effectiveOpacities: Readonly<Record<string, Interval>>
  readonly diagnostics: readonly RuleDiagnostic[]
  readonly receipt?: EngineReceipt
} => {
  const diagnostics: RuleDiagnostic[] = []
  const properties: LinearConstraint[] = []
  const effectiveOpacities: Record<string, Interval> = {}
  let assertions = 0

  const csp = isValidFrameAncestors(spec.frameAncestorsCsp)
  assertions += 1
  if (!csp.ok) {
    diagnostics.push({
      ruleId: "screenproof/clickjacking-frame-ancestors",
      severity: "error",
      location: "csp:frame-ancestors",
      message: `Unsafe clickjacking framing policy: ${csp.reason}.`,
      proofLevel: "static-ir-proved",
    })
  }

  for (const act of spec.actions) {
    const chain = act.ancestorOpacities ?? [1]
    const hasAnimated = chain.some((c) => typeof c !== "number")
    const minReq = act.minVisibleOpacity ?? 0.9
    const opInterval: Interval = hasAnimated
      ? intervalProduct(chain.map((c) => (typeof c === "number" ? pointInterval(c) : interval(c.lo, c.hi))))
      : pointInterval(chain.reduce<number>((acc, c) => acc * (typeof c === "number" ? c : 1), 1))
    effectiveOpacities[act.id] = opInterval

    properties.push(
      linearConstraint(
        `${act.id}_opacity_min`,
        lConst(opInterval.lo),
        ">=",
        lConst(minReq),
        hasAnimated ? "interval-proved animated opacity lower bound" : "static opacity product"
      )
    )
    assertions += 1
    if (opInterval.lo < minReq) {
      diagnostics.push({
        ruleId: "screenproof/clickjacking-opacity",
        severity: "error",
        location: act.id,
        message: `Sensitive action '${act.id}' effective opacity [${opInterval.lo.toFixed(3)}, ${opInterval.hi.toFixed(3)}] can drop below ${minReq}.`,
        proofLevel: hasAnimated ? "interval-proved" : "smt-proved",
      })
    }

    for (const ov of spec.overlays) {
      if (ov.pointerEvents === "none") continue
      if (ov.zIndex < act.zIndex && (ov.stackingContextId ?? "root") === (act.stackingContextId ?? "root")) continue
      assertions += 1
      if (boxesOverlap(act, ov)) {
        const ovOp = ov.opacity === undefined ? 1 : typeof ov.opacity === "number" ? ov.opacity : ov.opacity.hi
        const kind = ovOp <= 0.1 ? "transparent" : "opaque"
        diagnostics.push({
          ruleId: "screenproof/clickjacking-overlay",
          severity: "error",
          location: `${act.id}<-${ov.id}`,
          message: `Overlay '${ov.id}' (${kind}, z=${ov.zIndex}) overlaps sensitive action '${act.id}' (z=${act.zIndex}).`,
          proofLevel: "interval-proved",
        })
      }
    }
  }

  const linearSpec: LinearSpec = { name: "incontext_clickjacking", logic: "QF_LRA", variables: [], constraints: [], properties }
  const ok = diagnostics.length === 0
  return {
    ok,
    linearSpec,
    smt2: emitLayoutSmt2(linearSpec),
    dafny: emitLayoutDafny(linearSpec),
    effectiveOpacities,
    diagnostics,
    receipt: ok ? mintLayoutIntervalReceipt("screenproof/clickjacking", "p13b", true, assertions) : undefined,
  }
}

/** One focusable item for P15 visual-order vs DOM/focus-order congruence. */
export interface VisualOrderItem {
  readonly id: string
  readonly domIndex: number
  readonly tabIndex?: number
  readonly visualRow: number
  readonly visualCol: number
  readonly cssOrder?: number
  readonly flexDirection?: "row" | "row-reverse" | "column" | "column-reverse"
  readonly gridPlacementExplicit?: boolean
}

/** P15: Visual-Order vs DOM/Focus-Order congruence check supporting CSS `order`, `*-reverse`, Grid placement, and `reading-flow`. */
export const checkVisualFocusOrder = (
  items: readonly VisualOrderItem[],
  options?: {
    readonly readingFlow?: "normal" | "flex-visual" | "grid-rows" | "grid-columns" | "grid-order"
    readonly dir?: "ltr" | "rtl"
    readonly containerFlexDirection?: "row" | "row-reverse" | "column" | "column-reverse"
  }
): { readonly ok: boolean; readonly focusOrder: readonly string[]; readonly visualOrder: readonly string[]; readonly diagnostics: readonly RuleDiagnostic[] } => {
  const diagnostics: RuleDiagnostic[] = []
  const readingFlow = options?.readingFlow ?? "normal"
  const dir = options?.dir ?? "ltr"
  const flexDir = options?.containerFlexDirection

  const focusSorted = [...items].sort((a, b) => {
    const ta = a.tabIndex !== undefined && a.tabIndex > 0 ? a.tabIndex : Number.MAX_SAFE_INTEGER
    const tb = b.tabIndex !== undefined && b.tabIndex > 0 ? b.tabIndex : Number.MAX_SAFE_INTEGER
    if (ta !== tb) return ta - tb
    return a.domIndex - b.domIndex
  })

  const visualSorted = [...items].sort((a, b) => {
    if (a.visualRow !== b.visualRow) return a.visualRow - b.visualRow
    return dir === "rtl" ? b.visualCol - a.visualCol : a.visualCol - b.visualCol
  })

  const focusOrder = focusSorted.map((i) => i.id)
  const visualOrder = visualSorted.map((i) => i.id)

  if (readingFlow === "normal") {
    if (flexDir === "row-reverse" || flexDir === "column-reverse") {
      diagnostics.push({
        ruleId: "screenproof/visual-order-reverse",
        severity: "error",
        location: "container",
        message: `Container uses flex-direction: ${flexDir} without reading-flow opt-in, inverting visual vs focus order.`,
        proofLevel: "static-ir-proved",
      })
    }
    for (const item of items) {
      if (item.cssOrder !== undefined && item.cssOrder !== 0) {
        diagnostics.push({
          ruleId: "screenproof/visual-order-css-order",
          severity: "error",
          location: item.id,
          message: `Element '${item.id}' sets CSS order=${item.cssOrder} without reading-flow, risking focus/visual mismatch.`,
          proofLevel: "static-ir-proved",
        })
      }
      if (item.flexDirection === "row-reverse" || item.flexDirection === "column-reverse") {
        diagnostics.push({
          ruleId: "screenproof/visual-order-reverse",
          severity: "error",
          location: item.id,
          message: `Element '${item.id}' sets flex-direction: ${item.flexDirection} without reading-flow.`,
          proofLevel: "static-ir-proved",
        })
      }
    }
    for (let i = 0; i < focusOrder.length; i += 1) {
      if (focusOrder[i] !== visualOrder[i]) {
        diagnostics.push({
          ruleId: "screenproof/visual-focus-mismatch",
          severity: "error",
          location: `${focusOrder[i] ?? "?"}`,
          message: `Visual order [${visualOrder.join(", ")}] diverges from DOM/focus order [${focusOrder.join(", ")}].`,
          proofLevel: "static-ir-proved",
        })
        break
      }
    }
  }

  return { ok: diagnostics.length === 0, focusOrder, visualOrder, diagnostics }
}
