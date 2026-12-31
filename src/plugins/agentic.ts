// lemmascript-exempt(io-adapter): Built-in agenticPlugin pack (category policy, preset agentic) covering P27 AgentUIProof rules.
import { verifyAgentTrace, type AgentTraceInput } from "../check/agent/index"
import { definePlugin, defineRule } from "../kernel/define"
import type { ProjectSnapshot, RuleDiagnostic } from "../kernel/types"
import { hasAnyFile, makeDiag, readMatchingJson } from "./shared"

const appliesToAgentic = (p: ProjectSnapshot): boolean => p.capabilities?.aiBoundary === true || hasAnyFile(p, (f) => /agent-trace\.json$/i.test(f))

const runTraceCodes = (ruleId: string, ctx: Parameters<Parameters<typeof defineRule>[0]["run"]>[0], codes: ReadonlySet<string>): readonly RuleDiagnostic[] => {
  const out: RuleDiagnostic[] = []
  for (const { path, data } of readMatchingJson<AgentTraceInput>(ctx.project, /agent-trace\.json$/i, ctx)) {
    const report = ctx.memo ? ctx.memo(`agent-trace:${path}`, () => verifyAgentTrace(data)) : verifyAgentTrace(data)
    ctx.markChecked?.(1)
    for (const f of report.findings) {
      if (!codes.has(f.code)) continue
      out.push(
        makeDiag({
          ctx: { ...ctx, ruleId },
          location: `${path}:${f.subject}`,
          message: f.message,
          proofLevel: report.proofLevel,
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
  proofLevel: "static-ir-proved",
  trustBoundary: "agent trace artifacts, flows, and declared endorsement/declassification policies",
  needs: [],
  appliesTo: appliesToAgentic,
  run: (ctx) => runTraceCodes(ctx.ruleId, ctx, new Set(["integrity-violation", "confidentiality-violation"])),
})

const hitlToctouRule = defineRule({
  id: "agentic/hitl-toctou",
  title: "P27 HITL single-use nonce and canonical argument digest binding",
  category: "policy",
  preset: "agentic",
  defaultSeverity: "error",
  proofLevel: "static-ir-proved",
  trustBoundary: "agent trace HITL approval and privileged action execution events",
  needs: [],
  appliesTo: appliesToAgentic,
  run: (ctx) => runTraceCodes(ctx.ruleId, ctx, new Set(["hitl-missing-approval", "hitl-arg-digest-mismatch", "hitl-nonce-replay", "hitl-out-of-order"])),
})

const monotonicPrivilegeRule = defineRule({
  id: "agentic/monotonic-privilege",
  title: "P27 monotonic privilege attenuation without explicit user grant",
  category: "policy",
  preset: "agentic",
  defaultSeverity: "error",
  proofLevel: "static-ir-proved",
  trustBoundary: "agent trace privilege change events",
  needs: [],
  appliesTo: appliesToAgentic,
  run: (ctx) => runTraceCodes(ctx.ruleId, ctx, new Set(["privilege-escalation"])),
})

const citationGroundingRule = defineRule({
  id: "agentic/citation-grounding",
  title: "P27 citation grounding against retrieved source documents",
  category: "policy",
  preset: "agentic",
  defaultSeverity: "error",
  proofLevel: "static-ir-proved",
  trustBoundary: "exact source ID and substring quote checks over agent trace documents",
  needs: [],
  appliesTo: appliesToAgentic,
  run: (ctx) => runTraceCodes(ctx.ruleId, ctx, new Set(["citation-unknown-source", "citation-quote-mismatch", "citation-missing"])),
})

/** Opt-in agentic AI UI safety policy plugin pack (`presets.agentic`). */
export const agenticPlugin = definePlugin({
  name: "@ontoapp/screenproof/agentic",
  version: "1.0.0",
  rules: [dualLatticeIfcRule, hitlToctouRule, monotonicPrivilegeRule, citationGroundingRule],
})
