// Barrel entrypoint combining formal static jank verifiers and live CDP browser jank oracle.
import { createReceipt, type EngineReceipt, type ProofLevel, type ReceiptClaim, type ReceiptFinding, type TrustBoundaryItem, type VerificationReceipt } from "../../../receipt"
import { loadTypeScript } from "../../ast-utils"
import { browserProgram } from "./source-model"
import { analyzeCompositorAnimations, layerItemCounts, type CompositorAnimationOptions, type CompositorAnimationReport, type CompositorFinding } from "./compositor-animation"
import { analyzeFrameBudget, type FrameBudgetFinding, type FrameBudgetOptions, type FrameBudgetReport } from "./frame-budget"
import { analyzeLayoutThrash, type LayoutThrashFinding, type LayoutThrashOptions, type LayoutThrashReport } from "./layout-thrash"
import { LAYOUT_ITEM_BOUND } from "./execution-context"

/** Union of all static jank verification findings. */
export type JankDeepFinding = LayoutThrashFinding | CompositorFinding | FrameBudgetFinding

/** Options controlling `verifyJankDeep`. */
export interface JankDeepOptions extends FrameBudgetOptions, LayoutThrashOptions, CompositorAnimationOptions {}

/** Combined report returned by `verifyJankDeep`. */
export interface JankDeepReport {
  readonly ok: boolean
  readonly file: string
  readonly proofLevel: ProofLevel
  readonly findings: readonly JankDeepFinding[]
  readonly proved: readonly ReceiptClaim[]
  readonly receipts: readonly EngineReceipt[]
  readonly incomplete: readonly ReceiptFinding[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
  readonly verificationReceipt: VerificationReceipt
  readonly layoutThrash: LayoutThrashReport
  readonly compositorAnimation: CompositorAnimationReport
  readonly frameBudget: FrameBudgetReport
}

/** Check the rendering pipeline, compositor and hot frame execution from the same bound program. */
export const verifyJankDeep = async (source: string, fileName = "module.ts", opts: JankDeepOptions = {}): Promise<JankDeepReport> => verifyJankModule(source, fileName, opts)

export const verifyJankModule = async (source: string, fileName: string, opts: JankDeepOptions, shared?: import("../../ts-dataflow").DataflowProgram): Promise<JankDeepReport> => {
  const isCss = /\.css$/i.test(fileName)
  const ts = isCss ? undefined : await loadTypeScript()
  const model =
    ts === undefined
      ? undefined
      : await browserProgram(
          ts,
          [
            { path: fileName, code: opts.sourceFile?.text ?? source },
            ...(opts.peerModules ?? []).map((peer) => ({ path: peer.fileName, code: peer.sourceFile?.text ?? peer.source })),
          ],
          true,
          shared
        )
  const layout = isCss
    ? Promise.resolve<LayoutThrashReport>({
        ok: true,
        file: fileName,
        proofLevel: "property-checked",
        loopsChecked: 0,
        findings: [],
        loopReflowCount: 0,
        hotPathReflowCount: 0,
        trustBoundary: [],
      })
    : analyzeLayoutThrash(source, fileName, opts, model)
  const animation = analyzeCompositorAnimations(source, fileName, opts, model)
  const frame = isCss
    ? Promise.resolve<FrameBudgetReport>({
        ok: true,
        file: fileName,
        budgetMs: opts.budgetMs ?? (opts.targetFps === 120 ? 8.33 : 16.67),
        maxItems: opts.maxItems ?? 1000,
        proofLevel: "property-checked",
        solverStatus: "unknown",
        hotspots: [],
        findings: [],
        receipts: [],
        trustBoundary: [],
      })
    : analyzeFrameBudget(source, fileName, opts, model)
  const [layoutThrash, compositorAnimation, frameBudget] = await Promise.all([layout, animation, frame])

  const findings = [...layoutThrash.findings, ...compositorAnimation.findings, ...frameBudget.findings]
  const receipts = [...frameBudget.receipts, ...compositorAnimation.receipts]
  const trustBoundary = [...layoutThrash.trustBoundary, ...compositorAnimation.trustBoundary, ...frameBudget.trustBoundary]
  const incomplete: ReceiptFinding[] = [
    ...evidenceGaps(fileName, ["forced-reflow-loop-cycle", "forced-style-recalc-loop", "forced-reflow-hot-path"], layoutThrash.incomplete),
    ...evidenceGaps(
      fileName,
      ["layout-triggering-animation", "paint-triggering-animation", "transition-all", "gpu-layer-explosion", "non-passive-scroll-listener", "scroll-blocking-prevent-default"],
      compositorAnimation.incomplete
    ),
    ...evidenceGaps(fileName, ["frame-budget-exceeded", "nested-loop-hot-path", "sync-blocker-hot-path"], frameBudget.incomplete),
  ]
  const proved: ReceiptClaim[] = []
  if (layoutThrash.loopsChecked > 0 && layoutThrash.loopReflowCount === 0 && layoutThrash.incomplete === undefined) {
    proved.push({
      ruleId: "deep/jank/forced-reflow-loop-cycle",
      bounds: [{ dimension: "list length", min: 0, max: LAYOUT_ITEM_BOUND }],
      subject: `${fileName} rendering pipeline`,
      property: "no loop-carried forced synchronous layout",
      level: layoutThrash.proofLevel,
      detail: `Checked ${layoutThrash.loopsChecked} reachable loop site(s) at modeled collection sizes N=0 through N=${LAYOUT_ITEM_BOUND}.`,
    })
  }
  if (
    compositorAnimation.animTargetsChecked > 0 &&
    compositorAnimation.findings.length === 0 &&
    compositorAnimation.incomplete === undefined &&
    opts.flagPaintAnimations !== false
  ) {
    proved.push({
      ruleId: "deep/jank/gpu-layer-explosion",
      bounds: isCss ? [{ dimension: "items", min: 0, max: opts.maxItems ?? 500 }] : [{ dimension: "list length", values: layerItemCounts(opts.maxItems ?? 500) }],
      subject: `${fileName} compositor layer`,
      property: "compositor-safe animations, bounded layers, passive scroll listeners",
      level: compositorAnimation.proofLevel,
      detail: `Checked ${compositorAnimation.animTargetsChecked} target(s) in the CSS and browser execution models.`,
    })
  }
  if (frameBudget.hotspots.length > 0 && frameBudget.solverStatus === "unsat" && frameBudget.proofLevel === "smt-proved" && frameBudget.incomplete === undefined) {
    proved.push({
      ruleId: "deep/jank/frame-budget-exceeded",
      bounds: [{ dimension: "items", min: 1, max: frameBudget.maxItems }],
      subject: `${fileName} modeled hot scopes`,
      property: `T_frame(N) <= ${frameBudget.budgetMs}ms for integer N in [1, ${frameBudget.maxItems}]`,
      level: frameBudget.proofLevel,
      detail: `Checked the modeled cost of ${frameBudget.hotspots.length} distinct hot scope(s).`,
    })
  }
  const receiptFindings: ReceiptFinding[] = findings.map((f) => ({
    severity: f.severity,
    code: f.code,
    location: `${f.file}:${f.line}`,
    message: f.message,
    level: f.level,
  }))
  const verificationReceipt = createReceipt({ target: fileName, proved, trustBoundary, findings: [...receiptFindings, ...incomplete] })
  const proofLevel: ProofLevel =
    incomplete.length > 0
      ? "property-checked"
      : frameBudget.proofLevel === "smt-proved" || compositorAnimation.findings.some((f) => f.level === "smt-proved")
        ? "smt-proved"
        : layoutThrash.proofLevel === "bounded-model-checked" || compositorAnimation.proofLevel === "bounded-model-checked"
          ? "bounded-model-checked"
          : compositorAnimation.proofLevel

  return {
    ok: findings.every((f) => f.severity !== "error"),
    file: fileName,
    proofLevel,
    findings,
    proved,
    receipts,
    incomplete,
    trustBoundary,
    verificationReceipt,
    layoutThrash,
    compositorAnimation,
    frameBudget,
  }
}

const evidenceGaps = (file: string, codes: readonly string[], reasons: readonly string[] | undefined): ReceiptFinding[] => {
  return (reasons ?? []).flatMap((message) =>
    codesForReason(codes, message).map((code) => ({
      severity: "inconclusive",
      code: `deep/jank/${code}`,
      location: file,
      message,
      level: "unverified",
    }))
  )
}

const codesForReason = (codes: readonly string[], reason: string): readonly string[] => {
  if (!codes.includes("gpu-layer-explosion")) return codes
  if (/layer/i.test(reason)) return ["gpu-layer-explosion"]
  if (/listener|passive|cancel|capture/i.test(reason)) return ["non-passive-scroll-listener", "scroll-blocking-prevent-default"]
  if (/transition/i.test(reason)) return ["transition-all", "layout-triggering-animation", "paint-triggering-animation"]
  if (/WAAPI/i.test(reason)) return ["layout-triggering-animation", "paint-triggering-animation"]
  return codes
}

export {
  analyzeCompositorAnimations,
  classifyCompositorProperty,
  type CompositorAnimationOptions,
  type CompositorAnimationReport,
  type CompositorFinding,
  type CompositorFindingCode,
  type CompositorTier,
} from "./compositor-animation"
export {
  analyzeFrameBudget,
  DEFAULT_FRAME_COST_MODEL,
  type FrameBudgetFinding,
  type FrameBudgetHotspot,
  type FrameBudgetOptions,
  type FrameBudgetReport,
  type FrameCostModel,
} from "./frame-budget"
export {
  analyzeLayoutThrash,
  analyzeLayoutThrashModules,
  classifyLayoutRead,
  classifyLayoutWrite,
  joinPipelineState,
  type LayoutThrashFinding,
  type LayoutThrashModuleInput,
  type LayoutThrashOptions,
  type LayoutThrashReport,
  type PipelineState,
  type ThrashContext,
} from "./layout-thrash"
export { auditPageJank, type JankOracleFinding, type JankOracleOptions, type JankOracleReport, type RawJankSnapshot } from "./live-jank-oracle"
