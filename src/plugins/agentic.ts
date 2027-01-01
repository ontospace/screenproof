// Built-in agenticPlugin pack (category policy, preset agentic) covering P27 AgentUIProof rules.
import type { AgentTraceInput } from "../check/agent/index"
import { definePlugin, defineRule } from "../kernel/define"
import type { ProjectSnapshot, RuleContext, RuleDiagnostic } from "../kernel/types"
import { hasAnyFile, makeDiag, readMatchingJson } from "./shared"

const appliesToAgentic = (p: ProjectSnapshot): boolean => p.capabilities?.aiBoundary === true || hasAnyFile(p, (f) => /agent-trace\.json$/i.test(f))

const runTraceCodes = async (ruleId: string, ctx: RuleContext, property: Parameters<RuleContext["check"]["agentTrace"]>[1]): Promise<readonly RuleDiagnostic[]> => {
  const out: RuleDiagnostic[] = []
  for (const { path, data } of await readMatchingJson<AgentTraceInput>(ctx, /agent-trace\.json$/i, out)) {
    if (property === "dual-lattice-ifc" && !data.flows.length) continue
    if (property === "monotonic-privilege" && !data.events.some((e) => e.kind === "privilege-change")) continue
    if (property === "hitl-toctou" && !data.events.some((e) => e.kind === "action-exec" && e.privileged)) continue
    if (property === "citation-grounding" && !data.claims?.length) continue
    const { result: report, receipt } = ctx.check.agentTrace(data, property)
    for (const f of report.findings) {
      out.push(
        makeDiag({
          ctx: { ...ctx, ruleId },
          location: `${path}:${f.subject}`,
          message: f.message,
          proofLevel: report.proofLevel,
          receipt,
          ...(f.counterexample !== undefined ? { counterexample: f.counterexample } : {}),
        })
      )
    }
  }
  return out
}

const dualLatticeIfcRule = defineRule({
  id: "agentic/dual-lattice-ifc",
  title: "P27 dual-lattice integrity and confidentiality IFC enforcement",
  category: "policy",
  preset: "agentic",
  defaultSeverity: "error",
  proofLevel: "model-checked",
  trustBoundary: "agent trace artifacts, flows, and declared endorsement/declassification policies",
  needs: ["model-checker"],
  appliesTo: appliesToAgentic,
  run: async (ctx) => await runTraceCodes(ctx.ruleId, ctx, "dual-lattice-ifc"),
})

const hitlToctouRule = defineRule({
  id: "agentic/hitl-toctou",
  title: "P27 HITL single-use nonce and canonical argument digest binding",
  category: "policy",
  preset: "agentic",
  defaultSeverity: "error",
  proofLevel: "model-checked",
  trustBoundary: "agent trace HITL approval and privileged action execution events",
  needs: ["model-checker"],
  appliesTo: appliesToAgentic,
  run: async (ctx) => await runTraceCodes(ctx.ruleId, ctx, "hitl-toctou"),
})

const monotonicPrivilegeRule = defineRule({
  id: "agentic/monotonic-privilege",
  title: "P27 monotonic privilege attenuation without explicit user grant",
  category: "policy",
  preset: "agentic",
  defaultSeverity: "error",
  proofLevel: "model-checked",
  trustBoundary: "agent trace privilege change events",
  needs: ["model-checker"],
  appliesTo: appliesToAgentic,
  run: async (ctx) => await runTraceCodes(ctx.ruleId, ctx, "monotonic-privilege"),
})

const citationGroundingRule = defineRule({
  id: "agentic/citation-grounding",
  title: "P27 citation grounding against retrieved source documents",
  category: "policy",
  preset: "agentic",
  defaultSeverity: "error",
  proofLevel: "model-checked",
  trustBoundary: "exact source ID and substring quote checks over agent trace documents",
  needs: ["model-checker"],
  appliesTo: appliesToAgentic,
  run: async (ctx) => await runTraceCodes(ctx.ruleId, ctx, "citation-grounding"),
})

/** Opt-in agentic AI UI safety policy plugin pack (`presets.agentic`). */
export const agenticPlugin = definePlugin({
  name: "@ontoapp/screenproof/agentic",
  version: "1.0.0",
  rules: [dualLatticeIfcRule, hitlToctouRule, monotonicPrivilegeRule, citationGroundingRule],
})
