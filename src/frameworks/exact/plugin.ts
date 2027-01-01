import { compileExactContract } from "../../exact/index"
import type { ReceiptClaim, ReceiptFinding, TrustBoundaryItem } from "../../receipt"
import { createVcCache } from "../../verify/cache"
import { getOrCreateDataflowProgram } from "../../verify/ts-dataflow"
import { exactRule, missingProof, recordProof, type ExpoKernelComposeResult } from "../expo/proof"
import { loadSourceCompiler } from "../expo/source-bindings"
import { inScope, makePluginComposeOpts } from "../plugin-helpers"
import { exactRules } from "../rule-definitions"
import type { FrameworkPlugin, FrameworkVerifyContext, FrameworkVerifyOutput } from "../types"
import { verifyExactContractWithBayleaf, verifyExactMachineWithBayleaf } from "./compose"
import { extractProgramExactMachines } from "./extract"

const isContract = (path: string): boolean => path.toLowerCase().endsWith(".contract")
const hasExactCue = (ctx: FrameworkVerifyContext): boolean =>
  ctx.allProjectPaths.some((rel) => inScope(rel, ctx.onlyFiles) && isContract(rel)) ||
  ctx.codeFiles.some((file) => inScope(file.path, ctx.onlyFiles) && /@ontoapp\/exact|\b(?:NoCmd|SendRequest|LogError|Cmd)\b/.test(file.code))

const unknown = (subject: string, reason: string): ExpoKernelComposeResult =>
  missingProof(
    { kernelId: "exact/UiMachineKernel", ruleId: exactRule, subject, property: "Exact initialization and dispatch stay in the declared state model" },
    "ExactUiMachineKernel",
    reason
  )

const verifyExact = async (ctx: FrameworkVerifyContext): Promise<FrameworkVerifyOutput> => {
  const findings: ReceiptFinding[] = []
  const proved: ReceiptClaim[] = []
  const coveredRuleIds = new Set<string>()
  const trustBoundary: TrustBoundaryItem[] = []
  if (ctx.enabledRuleIds !== undefined && !ctx.enabledRuleIds.has(exactRule)) return { findings, proved, coveredRuleIds, trustBoundary }
  const opts = makePluginComposeOpts(ctx, ctx.cache ?? createVcCache())
  const outcomes: ExpoKernelComposeResult[] = []

  for (const rel of ctx.allProjectPaths.filter((p) => inScope(p, ctx.onlyFiles) && isContract(p))) {
    const content = ctx.project?.readFile(rel)
    if (content === undefined) {
      outcomes.push(unknown(rel, "Could not read the Exact contract."))
      continue
    }
    const parsed = compileExactContract(content)
    if (!parsed.contract.hasContractHeader || !parsed.ok || parsed.diagnostics.length > 0) {
      const reason = parsed.diagnostics[0]?.message ?? "The file has no Exact 0.x contract header."
      outcomes.push(unknown(rel, reason))
      trustBoundary.push({ surface: rel, reason, mitigation: "Supply a complete, supported Exact 0.x contract." })
      continue
    }
    outcomes.push(ctx.skipSmt === true ? unknown(rel, "SMT verification is disabled.") : await verifyExactContractWithBayleaf(parsed.contract, opts, rel))
  }

  const ts = loadSourceCompiler()
  if (ts !== undefined && ctx.codeFiles.some((file) => file.code.includes("@ontoapp/exact") || /\b(?:NoCmd|SendRequest|LogError|Cmd)\b/.test(file.code))) {
    const program = getOrCreateDataflowProgram(ts, ctx.codeFiles)
    for (const file of ctx.codeFiles.filter((f) => inScope(f.path, ctx.onlyFiles))) {
      const models = extractProgramExactMachines(program, file.path)
      for (const model of models) {
        outcomes.push(ctx.skipSmt === true ? unknown(file.path, "SMT verification is disabled.") : await verifyExactMachineWithBayleaf(model, opts))
      }
    }
  } else if (ts === undefined && ctx.codeFiles.some((file) => file.code.includes("@ontoapp/exact"))) {
    outcomes.push(unknown("@ontoapp/exact", "TypeScript is unavailable for Exact source lowering."))
  }
  for (const item of outcomes) recordProof(item, findings, proved)
  if (outcomes.length > 0 && outcomes.every((item) => item.result.status === "proved" || item.result.status === "refuted")) coveredRuleIds.add(exactRule)
  return { findings, proved, coveredRuleIds, trustBoundary }
}

export const exactFrameworkPlugin: FrameworkPlugin = {
  apiVersion: 1,
  id: "exact",
  displayName: "Exact",
  phase: "extract",
  packages: ["@ontoapp/exact"],
  kernels: [{ id: "exact/UiMachineKernel", moduleName: "ExactUiMachineKernel" }],
  rules: exactRules,
  cue: hasExactCue,
  verify: verifyExact,
}
