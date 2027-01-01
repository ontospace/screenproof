import { extractSolidPropModels } from "./props-model"
import { previewReactiveCheck, reactiveSourceChecks, setReactiveCheck } from "../../verify/symbolic-reactive-analysis"
import { analyzeReactiveCycles, setReactiveCycleDecision } from "../../verify/symbolic-reactive-cycle"
import { lowerReactiveProgram } from "../../verify/symbolic-reactive-source"
// Browser-safe TypeScript AST extractor for SolidJS reactive owner and tracking obligations.
import { lineOf, type TsModule, type TsSourceFile } from "../../verify/ast-utils"
import {
  SOLID_CUE_SUBSTRINGS,
  collectSignals,
  collectSolidImports,
  emit,
  type ExtractCtx,
  type SolidDetailKind,
  type SolidExtractionResult,
  type SolidObligation,
  type SolidObligationKind,
  type SolidResourceKind,
  type SolidRuleId,
} from "./extract-helpers"

export { getSolidCycleEdges } from "./extract-guards"
export type { SolidDetailKind, SolidExtractionResult, SolidObligation, SolidObligationKind, SolidResourceKind, SolidRuleId }

/** Fast substring check for whether source text may import from SolidJS. */
export const hasSolidImportCue = (code: string): boolean => SOLID_CUE_SUBSTRINGS.some((s) => code.includes(s))

/** Extract SolidJS reactive owner and tracking obligations from a single parsed source file. */
export const extractSolidFromSourceFile = async (ts: TsModule, file: string, sf: TsSourceFile): Promise<SolidExtractionResult> => {
  const { aliases, imports } = collectSolidImports(ts, sf)
  if (imports.length === 0) return { filesScanned: 0, obligations: [], imports: [] }
  const env = collectSignals(ts, sf, aliases)
  const ctx: ExtractCtx = { ts, sf, file, aliases, env, obligations: [], edges: [], counter: 0 }
  const program = await lowerReactiveProgram(ts, sf, "solid")
  await extractSolidPropModels(ctx, program)
  for (const site of await analyzeReactiveCycles(program)) {
    const safe = site.decision.status === "proved"
    emit(
      ctx,
      "solid/effect-signal-cycle",
      safe,
      lineOf(sf, site.callback.node),
      site.subject,
      safe ? "acyclic-effect" : site.componentSize > 1 ? "two-node-cycle" : "direct-cycle",
      site.decision.detail,
      site.decision.counterexample !== undefined ? { counterexample: site.decision.counterexample } : undefined
    )
    const ob = ctx.obligations.at(-1)
    if (ob !== undefined) setReactiveCycleDecision(ob, site.decision, site.fixedPoint)
  }
  for (const { site, check } of reactiveSourceChecks(program)) {
    const preview = previewReactiveCheck(check)
    if (check.kind === "cleanup" && !preview.relevant && preview.safe) continue
    const rule: SolidRuleId = check.kind === "purity" ? "solid/memo-impure-write" : check.kind === "cleanup" ? "solid/effect-missing-cleanup" : "solid/async-owner-loss"
    const kind: SolidDetailKind =
      check.kind === "purity" ? (preview.safe ? "pure-memo" : "impure-memo") : check.kind === "cleanup" ? "timer" : preview.safe ? "pre-await-owner" : "async-read"
    emit(ctx, rule, preview.safe, lineOf(sf, site.node), site.nodeName, kind, preview.message)
    const ob = ctx.obligations.at(-1)
    if (ob !== undefined) setReactiveCheck(ob, check)
  }
  return { filesScanned: 1, obligations: ctx.obligations, imports }
}
