// lemmascript-exempt(io-adapter): Barrel entrypoint combining formal static jank verifiers and live CDP browser jank oracle.
import { createReceipt, type EngineReceipt, type ProofLevel, type ReceiptClaim, type ReceiptFinding, type TrustBoundaryItem, type VerificationReceipt } from "../../../receipt"
import { getCachedAst, loadTypeScript } from "../../ast-utils"
import { analyzeCompositorAnimations, type CompositorAnimationOptions, type CompositorAnimationReport, type CompositorFinding } from "./compositor-animation"
import { analyzeFrameBudget, type FrameBudgetFinding, type FrameBudgetOptions, type FrameBudgetReport } from "./frame-budget"
import { analyzeLayoutThrash, type LayoutThrashFinding, type LayoutThrashOptions, type LayoutThrashReport } from "./layout-thrash"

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
  readonly trustBoundary: readonly TrustBoundaryItem[]
  readonly verificationReceipt: VerificationReceipt
  readonly layoutThrash: LayoutThrashReport
  readonly compositorAnimation: CompositorAnimationReport
  readonly frameBudget: FrameBudgetReport
}

/** Run layout-thrashing typestate, compositor-animation lattice, and Z3 QF_LRA frame-budget verification together. */
export const verifyJankDeep = async (source: string, fileName = "module.ts", opts: JankDeepOptions = {}): Promise<JankDeepReport> => {
  let sharedSf = opts.sourceFile
  if (sharedSf === undefined && !fileName.endsWith(".css")) {
    const ts = await loadTypeScript()
    if (ts !== undefined) {
      sharedSf = getCachedAst(ts, opts.astCache, fileName, source)
    }
  }

  const [layoutThrash, compositorAnimation, frameBudget] = await Promise.all([
    analyzeLayoutThrash(source, fileName, {
      ...(sharedSf ? { sourceFile: sharedSf } : {}),
      ...(opts.astCache ? { astCache: opts.astCache } : {}),
      ...(opts.peerModules ? { peerModules: opts.peerModules } : {}),
    }),
    analyzeCompositorAnimations(source, fileName, {
      ...(sharedSf ? { sourceFile: sharedSf } : {}),
      ...(opts.flagPaintAnimations !== undefined ? { flagPaintAnimations: opts.flagPaintAnimations } : {}),
    }),
    analyzeFrameBudget(source, fileName, {
      ...(sharedSf ? { sourceFile: sharedSf } : {}),
      ...(opts.astCache ? { astCache: opts.astCache } : {}),
      ...(opts.budgetMs !== undefined ? { budgetMs: opts.budgetMs } : {}),
      ...(opts.targetFps !== undefined ? { targetFps: opts.targetFps } : {}),
      ...(opts.maxItems !== undefined ? { maxItems: opts.maxItems } : {}),
      ...(opts.costModel !== undefined ? { costModel: opts.costModel } : {}),
      ...(opts.z3Path !== undefined ? { z3Path: opts.z3Path } : {}),
      ...(opts.timeoutMs !== undefined ? { timeoutMs: opts.timeoutMs } : {}),
      ...(opts.cache !== undefined ? { cache: opts.cache } : {}),
      ...(opts.signal !== undefined ? { signal: opts.signal } : {}),
    }),
  ])

  const findings: readonly JankDeepFinding[] = [...layoutThrash.findings, ...compositorAnimation.findings, ...frameBudget.findings]
  const receipts: readonly EngineReceipt[] = [...frameBudget.receipts]
  const trustBoundary: readonly TrustBoundaryItem[] = [...layoutThrash.trustBoundary, ...compositorAnimation.trustBoundary, ...frameBudget.trustBoundary]
  const proved: ReceiptClaim[] = []
  const hasLayoutCue =
    /\b(?:getBoundingClientRect|offsetWidth|offsetHeight|offsetTop|offsetLeft|clientWidth|clientHeight|scrollTop|scrollLeft|getComputedStyle|style\.|classList)\b/.test(source)
  const hasAnimCue = /\b(?:will-change|@keyframes|transition|animation|requestAnimationFrame|addEventListener)\b/.test(source)
  if (hasLayoutCue) {
    proved.push({
      subject: `${fileName} rendering pipeline`,
      property: "no loop-carried forced synchronous layout",
      level: layoutThrash.proofLevel,
      detail: layoutThrash.ok ? "0 forced reflow loop cycles detected." : `${layoutThrash.loopReflowCount} loop reflow finding(s).`,
    })
  }
  if (hasAnimCue) {
    proved.push({
      subject: `${fileName} compositor layer`,
      property: "compositor-safe animations, bounded layers, passive scroll listeners",
      level: compositorAnimation.proofLevel,
      detail: compositorAnimation.ok ? "0 compositor error findings." : `${compositorAnimation.findings.filter((f) => f.severity === "error").length} compositor error(s).`,
    })
  }
  if (frameBudget.hotspots.length > 0) {
    proved.push({
      subject: `${fileName} frame budget`,
      property: `T_frame(N) <= ${frameBudget.budgetMs}ms for N in [1, ${frameBudget.maxItems}]`,
      level: frameBudget.proofLevel,
      detail:
        frameBudget.thresholdN !== undefined
          ? `Violated at N*=${frameBudget.thresholdN} (${frameBudget.projectedAtThresholdMs}ms > ${frameBudget.budgetMs}ms).`
          : `Solver status: ${frameBudget.solverStatus} across ${frameBudget.hotspots.length} hot scope(s).`,
    })
  }

  const receiptFindings: ReceiptFinding[] = findings.map((f) => ({
    severity: f.severity,
    code: f.code,
    location: `${f.file}:${f.line}`,
    message: f.message,
    level: f.level,
  }))
  const verificationReceipt = createReceipt({ target: fileName, proved, trustBoundary, findings: receiptFindings })
  const proofLevel: ProofLevel = frameBudget.proofLevel === "smt-proved" ? "smt-proved" : "static-ir-proved"

  return {
    ok: findings.every((f) => f.severity !== "error"),
    file: fileName,
    proofLevel,
    findings,
    proved,
    receipts,
    trustBoundary,
    verificationReceipt,
    layoutThrash,
    compositorAnimation,
    frameBudget,
  }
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
