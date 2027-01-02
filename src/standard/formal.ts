// Source plugins share the compiler snapshot. Each group owns the checks
// listed in its definition and can be run independently.
import { mapAsync } from "../lang/ts/async"
import { batch, packs, rules, sourceBatch } from "./define"
import { verifyAgentUiSource } from "../verify/agent-ui/index"
import { hostAnalyses } from "../plugins/host-analysis"
import { runZ3Smt2 } from "../verify/smt"
import { AGENT_UI_CUE_RE } from "../verify/formal-cues"
import { verifyHydration } from "../verify/hydration/index"
import { runFormalMachineAndLensPasses } from "../verify/formal-machine-pass"
import { mapSeverity, runFormalTsContractAndAutoPasses, shouldIncludeFile } from "../verify/formal-ts-pass"
import { makeReactPlugin } from "../plugins/react-source"
import * as reactApi from "../verify/react/index"
import { checkSubscriptionProjections } from "../verify/react/subscription-check"
import { verifyRenderCostSource } from "../verify/render-cost/index"

import { makeRenderCostPlugin, makeRenderPlugin } from "../plugins/render-source"
import { makeSignalPlugin } from "../plugins/signal-source"
import { jsonRuntimePlugin } from "../plugins/json-runtime"
import { makeCssPlugin } from "../plugins/css"
import { makeCssMarkupPlugin } from "../plugins/css-markup"

const FAST_REACT_MAX_STATE_CELLS = 50_000
const boundedReactApi = {
  ...reactApi,
  verifyReactComponent: (source: string, opts?: Parameters<typeof reactApi.verifyReactComponent>[1]) =>
    reactApi.verifyReactComponent(source, opts?.skipSmt === true && opts.maxStateCells === undefined ? { ...opts, maxStateCells: FAST_REACT_MAX_STATE_CELLS } : opts),
  checkSubscriptionProjections,
}

export const hydration = makeRenderPlugin("core/hydration-proof", verifyHydration, false)
export const renderCost = makeRenderCostPlugin(verifyRenderCostSource, false)
export const signals = makeSignalPlugin(runZ3Smt2)
export const reactAnalysis = makeReactPlugin(boundedReactApi, false)

const host = hostAnalyses(runZ3Smt2)
export const origins = batch("origins", rules("core/postmessage-sandbox"), host.origins.phase, host.origins.run)
export const objects = batch("objects", rules("core/proto-clobber"), host.objects.phase, host.objects.run)
export const sinks = batch("sinks", rules("core/sanitizer-safety", "security/trusted-types"), host.sinks.phase, host.sinks.run)
export const taint = batch("taint", rules("security/pii-taint"), host.taint.phase, host.taint.run)
export const capabilities = batch("capabilities", rules("security/ocap"), host.capabilities.phase, host.capabilities.run)

export const agentInterface = sourceBatch("agentInterface", packs("agentic"), "project", async ({ opts, getAst, astCache, codeFiles, findings }) => {
  const { enabledRuleIds, onlyFiles } = opts
  // 10. P27 Agentic UI AST extraction
  if ([...enabledRuleIds].some((id) => id.startsWith("agentic/"))) {
    const agentFiles = codeFiles.filter((f) => shouldIncludeFile(f.path, onlyFiles) && AGENT_UI_CUE_RE.test(f.code))
    if (agentFiles.length > 0) {
      const report = await verifyAgentUiSource(await mapAsync(agentFiles, async (f) => ({ ...f, sourceFile: await getAst(f.path, f.code) })), { astCache })
      if (report.extractedApprovals > 0 || report.extractedExecutions > 0 || report.findings.length > 0) {
        for (const f of report.findings) {
          const ruleId = f.code.includes("privilege")
            ? "agentic/monotonic-privilege"
            : f.code.includes("citation")
              ? "agentic/citation-grounding"
              : f.code.includes("integrity") || f.code.includes("confidentiality")
                ? "agentic/dual-lattice-ifc"
                : "agentic/hitl-toctou"
          if (!enabledRuleIds.has(ruleId)) continue
          findings.push({ severity: mapSeverity(f.severity), code: ruleId, location: f.location, message: f.message, level: report.proofLevel })
        }
      }
    }
  }
})

export const machines = sourceBatch(
  "machines",
  [...packs("prove"), ...rules("core/storage-lenses")],
  "source",
  async ({ opts, codeFiles, findings, proved, trustBoundary, coveredRuleIds }) => {
    const { enabledRuleIds, onlyFiles } = opts
    // 11. Auto-discovered Bayleaf UI machines & bidirectional storage lenses (skipped on --profile fast)
    if (opts.skipSmt !== true) {
      await runFormalMachineAndLensPasses({
        codeFiles,
        enabledRuleIds,
        shouldIncludeFile: (rel) => shouldIncludeFile(rel, onlyFiles),
        mapSeverity,
        skipProve: opts.skipProve === true || ![...enabledRuleIds].some((id) => id.startsWith("prove/") || id === "machine-verification" || id === "smt-inconclusive"),
        ...(opts.timeoutMs !== undefined ? { timeoutMs: opts.timeoutMs } : {}),
        ...(opts.cache !== undefined ? { cache: opts.cache } : {}),
        ...(opts.signal !== undefined ? { signal: opts.signal } : {}),
        findings,
        proved,
        trustBoundary,
        coveredRuleIds,
      })
    }
  }
)

export const typescript = sourceBatch(
  "typescript",
  packs("auto-proof", "ts-dafny", "jsdoc-contracts"),
  "project",
  async ({ opts, getAst, astCache, codeFiles, findings, proved, trustBoundary, coveredRuleIds }) => {
    const { project, onlyFiles } = opts
    // 12–14. JSDoc contracts, native //@ ts-dafny contracts, and zero-annotation auto-proofs
    {
      await runFormalTsContractAndAutoPasses({
        project,
        enabledRuleIds: opts.enabledRuleIds,
        codeFiles,
        astCache,
        getAst,
        ...(onlyFiles !== undefined ? { onlyFiles } : {}),
        skipSmt: opts.skipSmt === true,
        skipProve: opts.skipProve === true,
        ...(opts.timeoutMs !== undefined ? { timeoutMs: opts.timeoutMs } : {}),
        ...(opts.seeds !== undefined ? { seeds: opts.seeds } : {}),
        ...(opts.checkMutations !== undefined ? { checkMutations: opts.checkMutations } : {}),
        ...(opts.cache !== undefined ? { cache: opts.cache } : {}),
        ...(opts.signal !== undefined ? { signal: opts.signal } : {}),
        findings,
        proved,
        trustBoundary,
        coveredRuleIds,
      })
    }
  }
)

export const FORMAL_PLUGINS = [
  reactAnalysis,
  origins,
  objects,
  sinks,
  taint,
  capabilities,
  hydration,
  signals,
  renderCost,
  agentInterface,
  machines,
  typescript,
  jsonRuntimePlugin,
  makeCssPlugin(runZ3Smt2),
  makeCssMarkupPlugin(runZ3Smt2),
]
