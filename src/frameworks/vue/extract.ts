import { flatMapAsync, forEachChildAsync } from "../../lang/ts/async"
import { extractVueDestructure } from "./destructure"
import type { ReactiveProgram } from "../../verify/symbolic-reactive-program"
import { previewReactiveCheck, reactiveSourceChecks, setReactiveCheck, type ReactiveCheck } from "../../verify/symbolic-reactive-analysis"
import { analyzeReactiveCycles, setReactiveCycleDecision } from "../../verify/symbolic-reactive-cycle"
import { lowerReactiveProgram } from "../../verify/symbolic-reactive-source"
// TypeScript AST extractor for Vue 3 reactivity obligations across SFCs and composables.
import { getCachedAst, type SharedAstCache, type TsModule, type TsNode, type TsSourceFile } from "../../verify/ast-utils"
import { VUE_RULE_IDS, mappedLine, scanImports, type FnNode, type VueCtx, type VueObligation, type VueRuleId } from "./extract-helpers"
import { SfcRejectedError, type SfcRejection } from "../../lang/vue/project-package"
import { extractVueScriptBlocks, mapSfcLine, syntheticSfcPath, type VueScriptBlock } from "./sfc"

export { VUE_RULE_IDS, type VueObligation, type VueRuleId }

/** Return true when a parsed TypeScript/JavaScript source file imports `vue`, `@vue/*`, or `pinia`. */
export const hasVueImport = (ts: TsModule, sf: TsSourceFile): boolean => scanImports(ts, sf).hasVue

const checkCycles = async (ctx: VueCtx, program: ReactiveProgram): Promise<void> => {
  for (const site of await analyzeReactiveCycles(program)) {
    const ob: VueObligation = {
      ruleId: "vue/watch-cycle-divergence",
      file: ctx.file,
      line: mappedLine(ctx, site.callback.node),
      subject: site.subject,
      safe: site.decision.status === "proved",
      message: site.decision.detail,
      ...(site.decision.counterexample !== undefined ? { counterexample: site.decision.counterexample } : {}),
    }
    ctx.obs.push(ob)
    setReactiveCycleDecision(ob, site.decision, site.fixedPoint)
  }
}

const isSetupFn = (ctx: VueCtx, n: TsNode): n is FnNode =>
  (ctx.ts.isMethodDeclaration(n) || ctx.ts.isFunctionDeclaration(n)) && n.name?.getText(ctx.sf) === "setup" && n.body !== undefined
const recordCheck = (ctx: VueCtx, node: TsNode, subject: string, check: ReactiveCheck): void => {
  const ruleId: VueRuleId =
    check.kind === "purity" ? "vue/computed-impure-write" : check.kind === "watch-race" ? "vue/watch-async-stale-race" : "vue/watch-effect-async-tracking-loss"
  const preview = previewReactiveCheck(check)
  const ob: VueObligation = { ruleId, file: ctx.file, line: mappedLine(ctx, node), subject, safe: preview.safe, message: preview.message }
  ctx.obs.push(ob)
  setReactiveCheck(ob, check)
}
const runAnalysis = async (ctx: VueCtx): Promise<readonly VueObligation[]> => {
  const program = await lowerReactiveProgram(ctx.ts, ctx.sf, "vue", ctx.isSfc)
  ctx.obs.push(...(await extractVueDestructure(program, ctx.file, ctx.lineOffset)))
  await checkCycles(ctx, program)
  for (const { site, check } of reactiveSourceChecks(program)) recordCheck(ctx, site.node, site.nodeName, check)
  const visitSetup = async (node: TsNode): Promise<void> => {
    if (isSetupFn(ctx, node) && ctx.ts.getCombinedModifierFlags(node) & ctx.ts.ModifierFlags.Async) {
      const check: ReactiveCheck = { kind: "async-boundary", program, fn: await program.lower.lowerFunction(node) }
      recordCheck(ctx, node, "setup", check)
    }
    await forEachChildAsync(node, visitSetup)
  }
  await visitSetup(program.bindings.sf)
  return ctx.obs
}

const makeCtx = (ts: TsModule, sf: TsSourceFile, file: string, lineOffset: number, isSfc: boolean, isSetup: boolean, imp: ReturnType<typeof scanImports>): VueCtx => ({
  ts,
  sf,
  file,
  lineOffset,
  isSfc,
  isSetup,
  aliases: imp.aliases,
  shadowed: imp.shadowed,
  reactiveVars: new Set(),
  storeVars: new Set(),
  refVars: new Set(),
  propVars: new Set(),
  obs: [],
})

/** Extract Vue 3 reactivity obligations from a `.ts`/`.tsx`/`.js`/`.jsx` file (no-op unless importing Vue/Pinia). */
export const extractVueObligationsFromCodeFile = async (
  ts: TsModule,
  astCache: SharedAstCache | undefined,
  filePath: string,
  code: string,
  existingSf?: TsSourceFile
): Promise<readonly VueObligation[]> => {
  const sf = existingSf ?? (await getCachedAst(ts, astCache, filePath, code))
  const imp = scanImports(ts, sf)
  return imp.hasVue ? await runAnalysis(makeCtx(ts, sf, filePath, 0, false, false, imp)) : []
}

/** One undecided obligation per rule, so that a component the compiler rejects never counts as checked. */
const rejectedObligations = (file: string, { reason, line }: SfcRejection): readonly VueObligation[] =>
  VUE_RULE_IDS.map((ruleId) => {
    const ob: VueObligation = { ruleId, file, line, subject: "component", safe: false, message: reason }
    setReactiveCycleDecision(ob, { status: "unknown", level: "unverified", detail: reason })
    return ob
  })

/** Extract Vue 3 reactivity obligations from all `<script>` / `<script setup>` blocks of a `.vue` SFC with exact line mapping.
 * `root` is the project directory whose Vue compiler has priority. */
export const extractVueObligationsFromSfc = async (
  ts: TsModule,
  astCache: SharedAstCache | undefined,
  vuePath: string,
  source: string,
  root?: string
): Promise<readonly VueObligation[]> => {
  let blocks: readonly VueScriptBlock[]
  try {
    blocks = extractVueScriptBlocks(source, vuePath, root)
  } catch (error) {
    if (error instanceof SfcRejectedError) return rejectedObligations(vuePath, error.rejection)
    throw error
  }
  return await flatMapAsync(blocks, async (block) => {
    const sf = await getCachedAst(ts, astCache, syntheticSfcPath(vuePath, block), block.content)
    return await runAnalysis(makeCtx(ts, sf, vuePath, mapSfcLine(block, 1) - 1, true, block.isSetup, scanImports(ts, sf)))
  })
}
