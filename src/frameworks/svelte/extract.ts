import { parseSource } from "../../lang/ts/client"
import { referenceCheckSites } from "../../verify/symbolic-reactive-reference"
import { previewReactiveCheck, reactiveSourceChecks, setReactiveCheck } from "../../verify/symbolic-reactive-analysis"
import { analyzeReactiveCycles, setReactiveCycleDecision } from "../../verify/symbolic-reactive-cycle"
import { lowerReactiveProgram } from "../../verify/symbolic-reactive-source"
import { attachFeedback, projectFeedback } from "./feedback"
import { domStorage } from "./dom-storage"
import type { SvelteTypeContext } from "./type-context"
// AST extractor for Svelte 5 runes obligations across .svelte scripts and .svelte.ts/.js modules.
import type { RawWriteOp } from "./extract-checks"
import { parseSvelteSfc, type SvelteSfcResult } from "../../lang/svelte/parse"
import type { SfcRejection } from "../../lang/vue/project-package"
import { extractSvelteScripts, isSvelteSfcPath, mapScriptLineToSfc } from "./sfc"

type TS = typeof import("../../lang/ts")

export type SvelteRuleId =
  | "svelte/effect-state-cycle"
  | "svelte/derived-impure-write"
  | "svelte/effect-async-tracking-loss"
  | "svelte/state-raw-inplace-mutation"
  | "svelte/effect-missing-cleanup"

export const SVELTE_RULE_IDS: readonly SvelteRuleId[] = [
  "svelte/effect-state-cycle",
  "svelte/derived-impure-write",
  "svelte/effect-async-tracking-loss",
  "svelte/state-raw-inplace-mutation",
  "svelte/effect-missing-cleanup",
]

export interface SvelteObligation {
  readonly id: string
  readonly ruleId: SvelteRuleId
  readonly file: string
  readonly line: number
  readonly status: "safe" | "violation"
  readonly subject: string
  readonly message: string
  readonly counterexample?: string
  readonly stores?: readonly number[]
  readonly detail: SvelteObligationDetail
}

export type SvelteObligationDetail =
  | { readonly kind: "effect-cycle"; readonly edge: "acyclic" | "direct" | "derived"; readonly hasGuard: boolean; readonly chain?: readonly string[] }
  | { readonly kind: "derived-purity"; readonly writesCount: number; readonly branches?: readonly import("../../verify/symbolic-reactive").PurityBranchSpec[] }
  | {
      readonly kind: "async-boundary"
      readonly preAwaitReads: number
      readonly postAwaitReads: number
      readonly postAwaitCleanup: boolean
      readonly branches?: readonly import("../../verify/symbolic-reactive").AsyncBoundaryBranchSpec[]
    }
  | { readonly kind: "raw-mutation"; readonly freshRef: boolean; readonly ops?: readonly RawWriteOp[] }
  | {
      readonly kind: "effect-cleanup"
      readonly acquiresResource: boolean
      readonly returnsCleanup: boolean
      readonly cleanupAfterAwait: boolean
      readonly branches?: readonly import("../../verify/symbolic-reactive").CleanupBranchSpec[]
    }

const extractFromSource = async (
  ts: TS,
  file: string,
  code: string,
  kind: import("../../lang/ts").ScriptKind,
  mapLine: (l: number) => number,
  out: SvelteObligation[],
  types?: SvelteTypeContext,
  bindings?: ReadonlyMap<string, string | undefined>
): Promise<void> => {
  const path = isSvelteSfcPath(file) ? `${file}.${kind === ts.ScriptKind.TS ? "ts" : "js"}` : file
  const sf = await parseSource(path, code)
  const program = await lowerReactiveProgram(ts, sf, "svelte", false, new Set(), await types?.(sf))
  const dom = bindings ? await domStorage(program, bindings) : new Map<string, string>()
  for (const site of await analyzeReactiveCycles(program)) {
    const graph = await projectFeedback(program, site, dom)
    const decision = graph?.replay ?? site.decision
    const safe = decision.status === "proved"
    const ob: SvelteObligation = {
      id: `svelte/effect-state-cycle:${out.length + 1}`,
      file,
      ruleId: "svelte/effect-state-cycle",
      line: mapLine(sf.getLineAndCharacterOfPosition(site.callback.node.getStart()).line + 1),
      status: safe ? "safe" : "violation",
      subject: site.subject,
      message: decision.detail,
      ...(graph ? { stores: [...new Set(graph.stores.map((store) => mapLine(store.line)))] } : {}),
      detail: { kind: "effect-cycle", edge: site.componentSize > 1 ? "derived" : safe ? "acyclic" : "direct", hasGuard: false },
      ...(decision.counterexample !== undefined ? { counterexample: decision.counterexample } : {}),
    }
    out.push(ob)
    if (graph) attachFeedback(ob, graph)
    setReactiveCycleDecision(ob, decision, site.fixedPoint)
  }
  for (const { site, check } of reactiveSourceChecks(program)) {
    const preview = previewReactiveCheck(check)
    if (check.kind === "cleanup" && !preview.relevant && preview.safe) continue
    const ruleId: SvelteRuleId =
      check.kind === "purity" ? "svelte/derived-impure-write" : check.kind === "cleanup" ? "svelte/effect-missing-cleanup" : "svelte/effect-async-tracking-loss"
    const detail: SvelteObligationDetail =
      check.kind === "purity"
        ? { kind: "derived-purity", writesCount: 0 }
        : check.kind === "cleanup"
          ? { kind: "effect-cleanup", acquiresResource: preview.relevant, returnsCleanup: preview.safe, cleanupAfterAwait: false }
          : { kind: "async-boundary", preAwaitReads: 0, postAwaitReads: 0, postAwaitCleanup: false }
    const ob: SvelteObligation = {
      id: `${ruleId}:${out.length + 1}`,
      file,
      ruleId,
      status: preview.safe ? "safe" : "violation",
      subject: site.nodeName,
      line: mapLine(sf.getLineAndCharacterOfPosition(site.node.getStart()).line + 1),
      message: preview.message,
      detail,
    }
    out.push(ob)
    setReactiveCheck(ob, check)
  }
  for (const { node, subject, check } of await referenceCheckSites(program)) {
    const preview = previewReactiveCheck(check)
    const ruleId = "svelte/state-raw-inplace-mutation"
    const ob: SvelteObligation = {
      id: `${ruleId}:${out.length + 1}`,
      file,
      ruleId,
      status: preview.safe ? "safe" : "violation",
      subject,
      line: mapLine(sf.getLineAndCharacterOfPosition(node.getStart()).line + 1),
      message: preview.message,
      detail: { kind: "raw-mutation", freshRef: preview.safe },
    }
    out.push(ob)
    setReactiveCheck(ob, check)
  }
}

/** One undecided obligation per rule, so that a component the compiler rejects never counts as checked. */
const rejectedObligations = (file: string, { reason, line }: SfcRejection): readonly SvelteObligation[] =>
  SVELTE_RULE_IDS.map((ruleId, index) => {
    const ob: SvelteObligation = {
      id: `${ruleId}:${index + 1}`,
      ruleId,
      file,
      line,
      status: "violation",
      subject: "component",
      message: reason,
      detail: { kind: "effect-cycle", edge: "acyclic", hasGuard: false },
    }
    setReactiveCycleDecision(ob, { status: "unknown", level: "unverified", detail: reason })
    return ob
  })

/** Extract Svelte 5 rune obligations from a `.svelte` SFC, `.svelte.ts`/`.svelte.js` module, or `.ts` file with rune calls.
 * `parsed` is the component model when the caller already read the file. */
export const extractSvelteObligations = async (ts: TS, file: string, code: string, types?: SvelteTypeContext, parsed?: SvelteSfcResult): Promise<readonly SvelteObligation[]> => {
  const out: SvelteObligation[] = []
  if (!isSvelteSfcPath(file)) {
    await extractFromSource(ts, file, code, file.endsWith(".js") ? ts.ScriptKind.JS : ts.ScriptKind.TS, (l) => l, out, types)
    return out
  }
  const component = parsed ?? parseSvelteSfc(code)
  if (component.rejected) return rejectedObligations(file, component.rejected)
  for (const block of extractSvelteScripts(code, component)) {
    const kind = block.scriptKind === "ts" ? ts.ScriptKind.TS : ts.ScriptKind.JS
    await extractFromSource(ts, file, block.code, kind, (l) => mapScriptLineToSfc(block, l), out, types, block.isModule ? undefined : component.sfc.elementBindings)
  }
  return out
}
