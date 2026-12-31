// lemmascript-exempt(io-adapter): Continuous-viewport P2 layout geometry and Troika P12 rely/guarantee reflow checks.
import type { RuleDiagnostic } from "../../kernel/types"
import type { EngineReceipt } from "../../receipt"
import { emitLayoutDafny, emitLayoutSmt2, lAdd, lConst, lVar, linearConstraint, mintLayoutIntervalReceipt, validateLinearSpec } from "./constraints"
import type { LinearConstraint, LinearExpr, LinearObligation, LinearSpec, LinearVar } from "./constraints"

/** Intentional overlay roles excluded from P2 non-overlap failures. */
export const INTENTIONAL_OVERLAY_ROLES = new Set(["dialog", "tooltip", "popover", "menu", "alertdialog", "listbox"])

/** Box geometry with optional affine viewport-parameterized bounds. */
export interface LayoutBox {
  readonly id: string
  readonly role?: string
  readonly isPopover?: boolean
  readonly pointerEvents?: "auto" | "none"
  readonly ariaHidden?: boolean
  readonly overflow?: "visible" | "hidden" | "clip" | "auto" | "scroll"
  readonly containerId?: string
  readonly x: LinearExpr
  readonly y: LinearExpr
  readonly width: LinearExpr
  readonly height: LinearExpr
}

/** Viewport range in CSS pixels (default `[320, 2560]` per WCAG 1.4.10 reflow). */
export interface ViewportRange {
  readonly minWidth: number
  readonly maxWidth: number
  readonly minHeight?: number
  readonly maxHeight?: number
  readonly zoomFactor?: number
}

/** Result returned by pure layout geometry checks with ready-to-run SMT2 and Dafny scripts. */
export interface LayoutCheckResult {
  readonly ok: boolean
  readonly spec: LinearSpec
  readonly smt2: string
  readonly dafny: string
  readonly diagnostics: readonly RuleDiagnostic[]
  readonly receipt?: EngineReceipt
}

/** Return true when a layout box is an intentional overlay or inert element excluded from P2 overlap errors. */
export const isIntentionalOverlay = (box: LayoutBox): boolean => {
  if (box.isPopover === true) return true
  if (box.pointerEvents === "none") return true
  if (box.ariaHidden === true) return true
  if (box.role !== undefined && INTENTIONAL_OVERLAY_ROLES.has(box.role)) return true
  return false
}

const hasIntentionalScroll = (box: LayoutBox): boolean => box.overflow === "auto" || box.overflow === "scroll"

export const resolveNumAt = (expr: LinearExpr, W: number): number | undefined => {
  switch (expr.kind) {
    case "const":
      return expr.value
    case "var":
      return expr.name === "W" ? W : undefined
    case "add": {
      const l = resolveNumAt(expr.left, W)
      const r = resolveNumAt(expr.right, W)
      return l !== undefined && r !== undefined ? l + r : undefined
    }
    case "sub": {
      const l = resolveNumAt(expr.left, W)
      const r = resolveNumAt(expr.right, W)
      return l !== undefined && r !== undefined ? l - r : undefined
    }
    case "scale": {
      const i = resolveNumAt(expr.expr, W)
      return i !== undefined ? expr.factor * i : undefined
    }
    case "mul": {
      const l = resolveNumAt(expr.left, W)
      const r = resolveNumAt(expr.right, W)
      return l !== undefined && r !== undefined ? l * r : undefined
    }
  }
}

export const sampleWidths = (range: ViewportRange): readonly number[] => {
  const pts = [range.minWidth, range.maxWidth]
  const mid = (range.minWidth + range.maxWidth) / 2
  if (mid > range.minWidth && mid < range.maxWidth) pts.push(mid)
  for (const w of [320, 375, 768, 1024, 1280, 1440, 1920]) {
    if (w > range.minWidth && w < range.maxWidth) pts.push(w)
  }
  return Array.from(new Set(pts)).sort((a, b) => a - b)
}

interface AffineForm {
  readonly a: number
  readonly b: number
}

const toAffine = (expr: LinearExpr): AffineForm | undefined => {
  switch (expr.kind) {
    case "const":
      return { a: 0, b: expr.value }
    case "var":
      return expr.name === "W" ? { a: 1, b: 0 } : undefined
    case "add": {
      const l = toAffine(expr.left)
      const r = toAffine(expr.right)
      return l && r ? { a: l.a + r.a, b: l.b + r.b } : undefined
    }
    case "sub": {
      const l = toAffine(expr.left)
      const r = toAffine(expr.right)
      return l && r ? { a: l.a - r.a, b: l.b - r.b } : undefined
    }
    case "scale": {
      const i = toAffine(expr.expr)
      return i ? { a: expr.factor * i.a, b: expr.factor * i.b } : undefined
    }
    case "mul": {
      const l = toAffine(expr.left)
      const r = toAffine(expr.right)
      if (!l || !r) return undefined
      if (l.a === 0) return { a: l.b * r.a, b: l.b * r.b }
      if (r.a === 0) return { a: r.b * l.a, b: r.b * l.b }
      return undefined
    }
  }
}

const findAffineOverlapWidth = (
  a: { x: AffineForm; y: AffineForm; w: AffineForm; h: AffineForm },
  b: { x: AffineForm; y: AffineForm; w: AffineForm; h: AffineForm },
  minW: number,
  maxW: number,
  eps: number
): number | undefined => {
  const ineqs: AffineForm[] = [
    { a: b.x.a + b.w.a - a.x.a, b: b.x.b + b.w.b - a.x.b - eps },
    { a: a.x.a + a.w.a - b.x.a, b: a.x.b + a.w.b - b.x.b - eps },
    { a: b.y.a + b.h.a - a.y.a, b: b.y.b + b.h.b - a.y.b - eps },
    { a: a.y.a + a.h.a - b.y.a, b: a.y.b + a.h.b - b.y.b - eps },
  ]
  let lo = minW
  let hi = maxW
  let loOpen = false
  let hiOpen = false
  for (const q of ineqs) {
    if (q.a === 0) {
      if (q.b <= 0) return undefined
      continue
    }
    const bound = -q.b / q.a
    if (q.a > 0) {
      if (bound > lo || (bound === lo && !loOpen)) {
        lo = bound
        loOpen = true
      }
    } else if (bound < hi || (bound === hi && !hiOpen)) {
      hi = bound
      hiOpen = true
    }
  }
  if (lo > hi || (lo === hi && (loOpen || hiOpen))) return undefined
  return (lo + hi) / 2
}

const rectOverlaps = (a: { x: number; y: number; w: number; h: number }, b: { x: number; y: number; w: number; h: number }, eps = 1e-6): boolean =>
  a.x < b.x + b.w - eps && a.x + a.w > b.x + eps && a.y < b.y + b.h - eps && a.y + a.h > b.y + eps

/**
 * P2: Continuous-viewport layout non-overlap and non-overflow check.
 * Excludes intentional overlays (`dialog`/`tooltip`/`popover`/`menu`), `pointer-events: none`, `aria-hidden="true"`,
 * and children inside intentional `overflow: auto|scroll` containers.
 */
export const checkLayoutGeometry = (input: {
  readonly name: string
  readonly boxes: readonly LayoutBox[]
  readonly viewport?: ViewportRange
  readonly extraConstraints?: readonly LinearConstraint[]
}): LayoutCheckResult => {
  const vp = input.viewport ?? { minWidth: 320, maxWidth: 2560 }
  const variables: LinearVar[] = [{ name: "W", min: vp.minWidth, max: vp.maxWidth, description: "Viewport width in CSS px" }]
  const constraints: LinearConstraint[] = [...(input.extraConstraints ?? [])]
  const properties: LinearConstraint[] = []
  const obligations: LinearObligation[] = []
  const diagnostics: RuleDiagnostic[] = []
  const byId = new Map<string, LayoutBox>()
  for (const b of input.boxes) byId.set(b.id, b)

  const overlayFlags = input.boxes.map((b) => isIntentionalOverlay(b))
  const skipOverflowFlags = input.boxes.map((b, i) => {
    const parent = b.containerId !== undefined ? byId.get(b.containerId) : undefined
    return (parent !== undefined && hasIntentionalScroll(parent)) || overlayFlags[i]!
  })

  for (let i = 0; i < input.boxes.length; i += 1) {
    const b = input.boxes[i]!
    constraints.push(linearConstraint(`${b.id}_nonneg_w`, b.width, ">=", lConst(0)))
    constraints.push(linearConstraint(`${b.id}_nonneg_h`, b.height, ">=", lConst(0)))
    if (!skipOverflowFlags[i]!) {
      properties.push(linearConstraint(`${b.id}_no_overflow_r`, lAdd(b.x, b.width), "<=", lVar("W"), "Right edge inside viewport"))
      properties.push(linearConstraint(`${b.id}_no_overflow_l`, b.x, ">=", lConst(0), "Left edge non-negative"))
    }
  }

  for (let i = 0; i < input.boxes.length; i += 1) {
    if (overlayFlags[i]!) continue
    const a = input.boxes[i]!
    for (let j = i + 1; j < input.boxes.length; j += 1) {
      if (overlayFlags[j]!) continue
      const b = input.boxes[j]!
      if (a.containerId === b.id || b.containerId === a.id) continue
      if (a.containerId !== b.containerId) continue
      obligations.push({
        kind: "or",
        id: `${a.id}_disjoint_${b.id}`,
        description: `Sibling boxes '${a.id}' and '${b.id}' do not overlap`,
        clauses: [
          linearConstraint(`${a.id}_left_of_${b.id}`, lAdd(a.x, a.width), "<=", b.x),
          linearConstraint(`${b.id}_left_of_${a.id}`, lAdd(b.x, b.width), "<=", a.x),
          linearConstraint(`${a.id}_above_${b.id}`, lAdd(a.y, a.height), "<=", b.y),
          linearConstraint(`${b.id}_above_${a.id}`, lAdd(b.y, b.height), "<=", a.y),
        ],
      })
    }
  }

  const spec: LinearSpec = { name: input.name, logic: "QF_LRA", variables, constraints, properties, obligations }
  const nonlinear = validateLinearSpec(spec)
  if (nonlinear.length > 0) {
    return { ok: false, spec, smt2: "", dafny: "", diagnostics: nonlinear }
  }

  const eps = 1e-6
  let assertions = 0
  let allAnalytic = true
  const affineBoxes = new Map<string, { x: AffineForm; y: AffineForm; w: AffineForm; h: AffineForm }>()
  for (let i = 0; i < input.boxes.length; i += 1) {
    const b = input.boxes[i]!
    const ax = toAffine(b.x)
    const ay = toAffine(b.y)
    const aw = toAffine(b.width)
    const ah = toAffine(b.height)
    if (ax && ay && aw && ah) {
      affineBoxes.set(b.id, { x: ax, y: ay, w: aw, h: ah })
      if (!skipOverflowFlags[i]!) {
        assertions += 2
        for (const W of [vp.minWidth, vp.maxWidth]) {
          const x = ax.a * W + ax.b
          const w = aw.a * W + aw.b
          if (x < -eps || x + w > W + eps) {
            diagnostics.push({
              ruleId: "screenproof/layout-overflow",
              severity: "error",
              location: `${input.name}:${b.id}@W=${W}`,
              message: `Box '${b.id}' overflows viewport [0, ${W}] (x=${x}, right=${x + w}).`,
              proofLevel: "interval-proved",
              counterexample: `W=${W}`,
            })
          }
        }
      }
    } else {
      allAnalytic = false
    }
  }

  for (let i = 0; i < input.boxes.length; i += 1) {
    if (overlayFlags[i]!) continue
    const a = input.boxes[i]!
    const aa = affineBoxes.get(a.id)
    for (let j = i + 1; j < input.boxes.length; j += 1) {
      if (overlayFlags[j]!) continue
      const b = input.boxes[j]!
      if (a.containerId === b.id || b.containerId === a.id) continue
      if (a.containerId !== b.containerId) continue
      const ab = affineBoxes.get(b.id)
      if (aa && ab) {
        assertions += 1
        const hitW = findAffineOverlapWidth(aa, ab, vp.minWidth, vp.maxWidth, eps)
        if (hitW !== undefined) {
          const roundedW = Math.round(hitW * 100) / 100
          diagnostics.push({
            ruleId: "screenproof/layout-overlap",
            severity: "error",
            location: `${input.name}:${a.id}<>${b.id}@W=${roundedW}`,
            message: `Sibling boxes '${a.id}' and '${b.id}' overlap at viewport width ${roundedW}px.`,
            proofLevel: "interval-proved",
            counterexample: `W=${roundedW}`,
          })
        }
      } else {
        allAnalytic = false
        for (const W of sampleWidths(vp)) {
          const [ax, ay, aw, ah] = [resolveNumAt(a.x, W), resolveNumAt(a.y, W), resolveNumAt(a.width, W), resolveNumAt(a.height, W)]
          const [bx, by, bw, bh] = [resolveNumAt(b.x, W), resolveNumAt(b.y, W), resolveNumAt(b.width, W), resolveNumAt(b.height, W)]
          if (ax !== undefined && ay !== undefined && aw !== undefined && ah !== undefined && bx !== undefined && by !== undefined && bw !== undefined && bh !== undefined) {
            assertions += 1
            if (rectOverlaps({ x: ax, y: ay, w: aw, h: ah }, { x: bx, y: by, w: bw, h: bh }, eps)) {
              diagnostics.push({
                ruleId: "screenproof/layout-overlap",
                severity: "error",
                location: `${input.name}:${a.id}<>${b.id}@W=${W}`,
                message: `Sibling boxes '${a.id}' and '${b.id}' overlap at viewport width ${W}px.`,
                proofLevel: "interval-proved",
                counterexample: `W=${W}`,
              })
            }
          }
        }
      }
    }
  }

  const ok = diagnostics.length === 0
  return {
    ok,
    spec,
    smt2: emitLayoutSmt2(spec),
    dafny: emitLayoutDafny(spec),
    diagnostics,
    receipt: ok && allAnalytic && assertions > 0 ? mintLayoutIntervalReceipt("screenproof/layout-geometry", input.name, true, assertions) : undefined,
  }
}

/** Troika rely/guarantee contract for one composable UI component. */
export interface TroikaComponentContract {
  readonly id: string
  readonly parentId?: string
  readonly relyMinWidth: number
  readonly relyMaxWidth?: number
  readonly guaranteeMaxWidth: number
  readonly supportsReflow320?: boolean
  readonly minHeight?: number
}

/**
 * P12: Troika rely/guarantee compositional component contracts + WCAG 1.4.10 reflow (`[320, 2560]`px and 400% zoom).
 */
export const checkTroikaContracts = (contracts: readonly TroikaComponentContract[], viewport: ViewportRange = { minWidth: 320, maxWidth: 2560 }): LayoutCheckResult => {
  const diagnostics: RuleDiagnostic[] = []
  const byId = new Map<string, TroikaComponentContract>()
  for (const c of contracts) byId.set(c.id, c)
  const effectiveMinWidth = viewport.zoomFactor !== undefined && viewport.zoomFactor > 1 ? Math.min(viewport.minWidth, 1280 / viewport.zoomFactor) : viewport.minWidth
  const properties: LinearConstraint[] = []
  let assertions = 0

  for (const c of contracts) {
    assertions += 1
    if (c.supportsReflow320 === false) {
      properties.push(linearConstraint(`${c.id}_wcag_reflow`, lConst(c.guaranteeMaxWidth), "<=", lConst(effectiveMinWidth)))
    }
    if (c.guaranteeMaxWidth > effectiveMinWidth && c.supportsReflow320 === false) {
      diagnostics.push({
        ruleId: "screenproof/wcag-reflow",
        severity: "error",
        location: c.id,
        message: `Component '${c.id}' requires width ${c.guaranteeMaxWidth}px > reflow width ${effectiveMinWidth}px (WCAG 1.4.10).`,
        proofLevel: "interval-proved",
        counterexample: `W=${effectiveMinWidth}`,
      })
    }
    if (c.relyMinWidth > effectiveMinWidth) {
      diagnostics.push({
        ruleId: "screenproof/troika-rely-reflow",
        severity: "error",
        location: c.id,
        message: `Component '${c.id}' relies on minWidth ${c.relyMinWidth}px > reflow minimum ${effectiveMinWidth}px.`,
        proofLevel: "interval-proved",
        counterexample: `W=${effectiveMinWidth}`,
      })
    }
    properties.push(linearConstraint(`${c.id}_reflow`, lConst(c.relyMinWidth), "<=", lVar("W")))
    if (c.parentId !== undefined) {
      const parent = byId.get(c.parentId)
      if (parent !== undefined) {
        assertions += 1
        properties.push(linearConstraint(`${c.id}_guarantee_in_parent`, lConst(c.guaranteeMaxWidth), "<=", lConst(parent.guaranteeMaxWidth)))
        if (parent.relyMaxWidth !== undefined) {
          properties.push(linearConstraint(`${c.id}_rely_in_parent`, lConst(c.relyMinWidth), "<=", lConst(parent.relyMaxWidth)))
        }
        if (c.guaranteeMaxWidth > parent.guaranteeMaxWidth) {
          diagnostics.push({
            ruleId: "screenproof/troika-guarantee-violation",
            severity: "error",
            location: `${parent.id}->${c.id}`,
            message: `Child '${c.id}' guarantees maxWidth ${c.guaranteeMaxWidth}px exceeding parent '${parent.id}' (${parent.guaranteeMaxWidth}px).`,
            proofLevel: "interval-proved",
          })
        }
        if (parent.relyMaxWidth !== undefined && c.relyMinWidth > parent.relyMaxWidth) {
          diagnostics.push({
            ruleId: "screenproof/troika-rely-mismatch",
            severity: "error",
            location: `${parent.id}->${c.id}`,
            message: `Parent '${parent.id}' maxWidth ${parent.relyMaxWidth}px violates child '${c.id}' relyMinWidth ${c.relyMinWidth}px.`,
            proofLevel: "interval-proved",
          })
        }
      }
    }
  }

  const spec: LinearSpec = {
    name: "troika_reflow",
    logic: "QF_LRA",
    variables: [{ name: "W", min: effectiveMinWidth, max: viewport.maxWidth }],
    constraints: [],
    properties,
  }
  const ok = diagnostics.length === 0
  return {
    ok,
    spec,
    smt2: emitLayoutSmt2(spec),
    dafny: emitLayoutDafny(spec),
    diagnostics,
    receipt: ok && assertions > 0 ? mintLayoutIntervalReceipt("screenproof/troika-reflow", "troika", true, assertions) : undefined,
  }
}
