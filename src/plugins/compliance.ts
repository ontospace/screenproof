import { appliesToReflow, reflowAnalysis } from "./reflow-analysis"
// Built-in compliancePlugin pack (category policy, preset compliance) covering P20 and P18b.
import type { DarkPatternSpec } from "../check/compliance/index"
import type { CriticalFieldSpec, LinearConstraint, LinearVar, ViewportRange } from "../check/layout/index"
import { definePlugin, defineRule } from "../kernel/define"
import type { RuleDiagnostic } from "../kernel/types"
import { hasAnyFile, readMatchingJson } from "./shared"

const consentCancelSymmetryRule = defineRule({
  id: "compliance/consent-cancel-symmetry",
  title: "P20 consent and subscription cancellation path symmetry",
  category: "policy",
  preset: "compliance",
  defaultSeverity: "error",
  proofLevel: "model-checked",
  trustBoundary: "structural FSM distances declared in compliance.json; excludes natural-language persuasion",
  needs: ["model-checker"],
  appliesTo: (p) => hasAnyFile(p, (f) => /compliance\.json$/i.test(f)),
  run: async (ctx) => {
    const out: RuleDiagnostic[] = []
    for (const { path, data } of await readMatchingJson<DarkPatternSpec>(ctx, /compliance\.json$/i, out)) {
      if (data.consentFsm === undefined && data.cancelFsm === undefined) continue
      const { result: report, receipt } = ctx.check.consent({
        ...(data.consentFsm !== undefined ? { consentFsm: data.consentFsm } : {}),
        ...(data.cancelFsm !== undefined ? { cancelFsm: data.cancelFsm } : {}),
      })
      for (const d of report.diagnostics) out.push({ ...d, ruleId: ctx.ruleId, location: `${path}:${d.location}`, receipt })
    }
    return out
  },
})

const prominenceParityRule = defineRule({
  id: "compliance/prominence-parity",
  title: "P20 accept/reject visual prominence parity",
  category: "policy",
  preset: "compliance",
  defaultSeverity: "error",
  proofLevel: "interval-proved",
  trustBoundary: "declared CTA prominence metrics in compliance.json",
  needs: ["interval"],
  appliesTo: (p) => hasAnyFile(p, (f) => /compliance\.json$/i.test(f)),
  run: async (ctx) => {
    const out: RuleDiagnostic[] = []
    for (const { path, data } of await readMatchingJson<DarkPatternSpec>(ctx, /compliance\.json$/i, out)) {
      if (data.prominencePair === undefined) continue
      const { result: report, receipt } = ctx.check.prominence(data.prominencePair)
      for (const d of report.diagnostics) out.push({ ...d, ruleId: ctx.ruleId, location: `${path}:${d.location}`, receipt })
    }
    return out
  },
})

const preConsentSilenceRule = defineRule({
  id: "compliance/pre-consent-silence",
  title: "P20 zero non-essential tracking or cookies before user consent",
  category: "policy",
  preset: "compliance",
  defaultSeverity: "error",
  proofLevel: "static-ir-proved",
  trustBoundary: "declared pre-consent request/cookie lists and unchecked toggle checks",
  needs: ["model-checker"],
  appliesTo: (p) => hasAnyFile(p, (f) => /compliance\.json$/i.test(f)),
  run: async (ctx) => {
    const out: RuleDiagnostic[] = []
    for (const { path, data } of await readMatchingJson<DarkPatternSpec>(ctx, /compliance\.json$/i, out)) {
      if (data.preConsentRequests === undefined && data.preConsentCookies === undefined && data.toggles === undefined) continue
      const { result: report, receipt } = ctx.check.consent({
        ...(data.preConsentRequests !== undefined ? { preConsentRequests: data.preConsentRequests } : {}),
        ...(data.preConsentCookies !== undefined ? { preConsentCookies: data.preConsentCookies } : {}),
        ...(data.toggles !== undefined ? { toggles: data.toggles } : {}),
      })
      for (const d of report.diagnostics) out.push({ ...d, ruleId: ctx.ruleId, location: path + ":" + d.location, receipt })
    }
    return out
  },
})

const zeroDripPricingRule = defineRule({
  id: "compliance/zero-drip-pricing",
  title: "P20 zero hidden fees or drip-pricing mismatches at checkout",
  category: "policy",
  preset: "compliance",
  defaultSeverity: "error",
  proofLevel: "interval-proved",
  trustBoundary: "declared checkout pricing summaries in integer minor units",
  needs: ["interval"],
  appliesTo: (p) => hasAnyFile(p, (f) => /compliance\.json$/i.test(f)),
  run: async (ctx) => {
    const out: RuleDiagnostic[] = []
    for (const { path, data } of await readMatchingJson<DarkPatternSpec>(ctx, /compliance\.json$/i, out)) {
      if (data.pricing === undefined) continue
      const { result: report, receipt } = ctx.check.pricing(data.pricing)
      for (const d of report.diagnostics) out.push({ ...d, ruleId: ctx.ruleId, location: `${path}:${d.location}`, receipt })
    }
    return out
  },
})

const criticalFieldNonClippingRule = defineRule({
  id: "compliance/critical-field-non-clipping",
  title: "P18b critical price, fee, legal, and consent fields must never clip",
  category: "policy",
  preset: "compliance",
  defaultSeverity: "error",
  proofLevel: "interval-proved",
  trustBoundary: "Declared field boxes and the geometry of marked critical fields and checkout prices.",
  needs: ["interval"],
  analysis: reflowAnalysis,
  explicitModels: true,
  appliesTo: (p) => appliesToReflow(p) || hasAnyFile(p, (f) => /critical-fields\.json$/i.test(f)),
  run: async (ctx) => {
    const out: RuleDiagnostic[] = []
    for (const { path, data } of await readMatchingJson<{
      readonly fields: readonly CriticalFieldSpec[]
      readonly viewport?: ViewportRange
      readonly textExpansionFactor?: number
      readonly variables?: readonly LinearVar[]
      readonly extraConstraints?: readonly LinearConstraint[]
    }>(ctx, /critical-fields\.json$/i, out)) {
      if (!Array.isArray(data.fields)) continue
      const { result: res, receipt } = ctx.check.criticalFields(data.fields, data.viewport, data)
      for (const d of res.diagnostics) out.push({ ...d, ruleId: ctx.ruleId, location: `${path}:${d.location}`, receipt })
    }
    return out
  },
})

/** Opt-in compliance policy plugin pack (`presets.compliance`). */
export const compliancePlugin = definePlugin({
  name: "@ontoapp/screenproof/compliance",
  version: "1.0.0",
  rules: [consentCancelSymmetryRule, prominenceParityRule, preConsentSilenceRule, zeroDripPricingRule, criticalFieldNonClippingRule],
})
