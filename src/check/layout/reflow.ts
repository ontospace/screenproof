// lemmascript-exempt(io-adapter): P17 CLS=0 paired-state, P18b critical-field non-clipping with P8b text expansion, and P18c RTL mirror checks.
import type { RuleDiagnostic } from "../../kernel/types"
import type { EngineReceipt } from "../../receipt"
import { emitLayoutDafny, emitLayoutSmt2, lConst, lScale, lSub, linearConstraint, mintLayoutIntervalReceipt, validateLinearSpec } from "./constraints"
import type { LinearConstraint, LinearExpr, LinearSpec } from "./constraints"
import { resolveNumAt, sampleWidths } from "./geometry"
import type { LayoutCheckResult, ViewportRange } from "./geometry"

/** Critical domain field (`Money`/`ID`/`Date`) checked for zero clipping across viewport range. */
export interface CriticalFieldSpec {
  readonly id: string
  readonly kind: "money" | "id" | "date"
  readonly minContentWidth: number
  readonly containerWidth: LinearExpr
  readonly clipsOverflow?: boolean
}

/**
 * P18b + P8b: `QF_LRA` critical-field non-clipping check with configurable text-expansion factor (default `0`, `0.4` opt-in).
 */
export const checkCriticalFieldNonClipping = (
  fields: readonly CriticalFieldSpec[],
  viewport: ViewportRange = { minWidth: 320, maxWidth: 2560 },
  options?: { readonly textExpansionFactor?: number }
): LayoutCheckResult => {
  const expansion = options?.textExpansionFactor ?? 0
  const properties: LinearConstraint[] = []
  const diagnostics: RuleDiagnostic[] = []
  let assertions = 0

  for (const f of fields) {
    const requiredWidth = f.minContentWidth * (1 + expansion)
    properties.push(linearConstraint(`${f.id}_no_clip`, f.containerWidth, ">=", lScale(1 + expansion, lConst(f.minContentWidth))))
    for (const W of sampleWidths(viewport)) {
      const cw = resolveNumAt(f.containerWidth, W)
      if (cw === undefined) continue
      assertions += 1
      if (cw + 1e-6 < requiredWidth) {
        diagnostics.push({
          ruleId: "screenproof/critical-field-clipped",
          severity: "error",
          location: `${f.id}@W=${W}`,
          message: `Critical ${f.kind} field '${f.id}' needs ${requiredWidth.toFixed(1)}px (expansion=${expansion}) but container is ${cw.toFixed(1)}px at W=${W}.`,
          proofLevel: "interval-proved",
          counterexample: `W=${W}`,
        })
      }
    }
  }

  const spec: LinearSpec = {
    name: "critical_field_non_clipping",
    logic: "QF_LRA",
    variables: [{ name: "W", min: viewport.minWidth, max: viewport.maxWidth }],
    constraints: [],
    properties,
  }
  const nonlinear = validateLinearSpec(spec)
  if (nonlinear.length > 0) return { ok: false, spec, smt2: "", dafny: "", diagnostics: nonlinear }
  const ok = diagnostics.length === 0
  return {
    ok,
    spec,
    smt2: emitLayoutSmt2(spec),
    dafny: emitLayoutDafny(spec),
    diagnostics,
    receipt: ok && assertions > 0 ? mintLayoutIntervalReceipt("screenproof/critical-field-clipped", "fields", true, assertions) : undefined,
  }
}

/** Paired LTR/RTL concrete rect for P18c mirror verification. */
export interface RtlMirrorPair {
  readonly id: string
  readonly ltr: { readonly x: number; readonly width: number }
  readonly rtl: { readonly x: number; readonly width: number }
  readonly symmetric?: boolean
}

/** P18c: `dir="rtl"` geometry mirror check. */
export const checkRtlMirror = (
  pairs: readonly RtlMirrorPair[],
  viewportWidth: number,
  tolerancePx = 1
): { readonly ok: boolean; readonly diagnostics: readonly RuleDiagnostic[]; readonly receipt?: EngineReceipt } => {
  const diagnostics: RuleDiagnostic[] = []
  let assertions = 0
  for (const p of pairs) {
    if (p.symmetric === false) continue
    const expectedX = viewportWidth - (p.ltr.x + p.ltr.width)
    assertions += 2
    if (Math.abs(p.rtl.x - expectedX) > tolerancePx) {
      diagnostics.push({
        ruleId: "screenproof/rtl-mirror-mismatch",
        severity: "error",
        location: p.id,
        message: `Element '${p.id}' RTL x=${p.rtl.x} does not mirror LTR x=${p.ltr.x} (expected ${expectedX} ±${tolerancePx}px in ${viewportWidth}px viewport).`,
        proofLevel: "interval-proved",
      })
    }
    if (p.rtl.x < -tolerancePx || p.rtl.x + p.rtl.width > viewportWidth + tolerancePx) {
      diagnostics.push({
        ruleId: "screenproof/rtl-overflow",
        severity: "error",
        location: p.id,
        message: `Element '${p.id}' overflows viewport in dir="rtl" mode.`,
        proofLevel: "interval-proved",
      })
    }
  }
  const ok = diagnostics.length === 0
  return { ok, diagnostics, receipt: ok && assertions > 0 ? mintLayoutIntervalReceipt("screenproof/rtl-mirror", "rtl", true, assertions) : undefined }
}

/** Paired-state box (e.g., skeleton → loaded) for P17 `CLS = 0` checks. */
export interface ClsBoxPair {
  readonly id: string
  readonly before: { readonly x: number; readonly y: number; readonly width: number; readonly height: number }
  readonly after: { readonly x: number; readonly y: number; readonly width: number; readonly height: number }
  readonly isMedia?: boolean
}

/** P17: `CLS = 0` paired-state geometry and media `aspect-ratio` preservation check. */
export const checkClsZero = (
  pairs: readonly ClsBoxPair[],
  tolerancePx = 0.5,
  aspectTolerance = 0.01
): { readonly ok: boolean; readonly spec: LinearSpec; readonly smt2: string; readonly dafny: string; readonly diagnostics: readonly RuleDiagnostic[] } => {
  const diagnostics: RuleDiagnostic[] = []
  const properties: LinearConstraint[] = []
  for (const p of pairs) {
    properties.push(linearConstraint(`${p.id}_dx_upper`, lSub(lConst(p.after.x), lConst(p.before.x)), "<=", lConst(tolerancePx)))
    properties.push(linearConstraint(`${p.id}_dx_lower`, lSub(lConst(p.before.x), lConst(p.after.x)), "<=", lConst(tolerancePx)))
    properties.push(linearConstraint(`${p.id}_dy_upper`, lSub(lConst(p.after.y), lConst(p.before.y)), "<=", lConst(tolerancePx)))
    properties.push(linearConstraint(`${p.id}_dy_lower`, lSub(lConst(p.before.y), lConst(p.after.y)), "<=", lConst(tolerancePx)))
    properties.push(linearConstraint(`${p.id}_dw_upper`, lSub(lConst(p.after.width), lConst(p.before.width)), "<=", lConst(tolerancePx)))
    properties.push(linearConstraint(`${p.id}_dw_lower`, lSub(lConst(p.before.width), lConst(p.after.width)), "<=", lConst(tolerancePx)))
    properties.push(linearConstraint(`${p.id}_dh_upper`, lSub(lConst(p.after.height), lConst(p.before.height)), "<=", lConst(tolerancePx)))
    properties.push(linearConstraint(`${p.id}_dh_lower`, lSub(lConst(p.before.height), lConst(p.after.height)), "<=", lConst(tolerancePx)))
    if (
      Math.abs(p.after.x - p.before.x) > tolerancePx ||
      Math.abs(p.after.y - p.before.y) > tolerancePx ||
      Math.abs(p.after.width - p.before.width) > tolerancePx ||
      Math.abs(p.after.height - p.before.height) > tolerancePx
    ) {
      diagnostics.push({
        ruleId: "screenproof/cls-shift",
        severity: "error",
        location: p.id,
        message: `Paired state '${p.id}' shifts layout (CLS > 0): (${p.before.x},${p.before.y},${p.before.width}x${p.before.height}) -> (${p.after.x},${p.after.y},${p.after.width}x${p.after.height}).`,
        proofLevel: "interval-proved",
      })
    }
    if (p.isMedia === true && p.before.height > 0 && p.after.height > 0) {
      const r1 = p.before.width / p.before.height
      const r2 = p.after.width / p.after.height
      if (Math.abs(r1 - r2) > aspectTolerance) {
        diagnostics.push({
          ruleId: "screenproof/cls-aspect-ratio",
          severity: "error",
          location: p.id,
          message: `Media '${p.id}' aspect-ratio changed from ${r1.toFixed(3)} to ${r2.toFixed(3)}.`,
          proofLevel: "interval-proved",
        })
      }
    }
  }
  const spec: LinearSpec = { name: "cls_zero", logic: "QF_LRA", variables: [], constraints: [], properties }
  return { ok: diagnostics.length === 0, spec, smt2: emitLayoutSmt2(spec), dafny: emitLayoutDafny(spec), diagnostics }
}
