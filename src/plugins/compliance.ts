// lemmascript-exempt(io-adapter): Built-in compliancePlugin pack (category policy, preset compliance) covering P20 and P18b.
import { checkDarkPatterns, type DarkPatternSpec } from "../check/compliance/index"
import { checkCriticalFieldNonClipping, type CriticalFieldSpec } from "../check/layout/index"
import { definePlugin, defineRule } from "../kernel/define"
import type { RuleDiagnostic } from "../kernel/types"
import { hasAnyFile, isCssFile, isTsxFile, readMatchingJson, readTextFiles, scanRegexDiagnostics } from "./shared"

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
  run: (ctx) => {
    const out: RuleDiagnostic[] = []
    for (const { path, data } of readMatchingJson<DarkPatternSpec>(ctx.project, /compliance\.json$/i, ctx)) {
      if (data.consentFsm === undefined && data.cancelFsm === undefined) continue
      const report = checkDarkPatterns({
        ...(data.consentFsm !== undefined ? { consentFsm: data.consentFsm } : {}),
        ...(data.cancelFsm !== undefined ? { cancelFsm: data.cancelFsm } : {}),
      })
      const count = (data.consentFsm?.transitions.length ?? 0) + (data.cancelFsm?.transitions.length ?? 0)
      const receipt = ctx.modelChecker.record(`compliance-symmetry:${path}`, Math.max(1, count))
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
  run: (ctx) => {
    const out: RuleDiagnostic[] = []
    for (const { path, data } of readMatchingJson<DarkPatternSpec>(ctx.project, /compliance\.json$/i, ctx)) {
      if (data.prominencePair === undefined) continue
      const report = checkDarkPatterns({ prominencePair: data.prominencePair })
      const receipt = ctx.interval.verify(`compliance-prominence:${path}`, report.ok, 4)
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
  needs: [],
  appliesTo: (p) => hasAnyFile(p, (f) => /compliance\.json$/i.test(f)),
  run: (ctx) => {
    const out: RuleDiagnostic[] = []
    for (const { path, data } of readMatchingJson<DarkPatternSpec>(ctx.project, /compliance\.json$/i, ctx)) {
      if (data.preConsentRequests === undefined && data.preConsentCookies === undefined && data.toggles === undefined) continue
      const report = checkDarkPatterns({
        ...(data.preConsentRequests !== undefined ? { preConsentRequests: data.preConsentRequests } : {}),
        ...(data.preConsentCookies !== undefined ? { preConsentCookies: data.preConsentCookies } : {}),
        ...(data.toggles !== undefined ? { toggles: data.toggles } : {}),
      })
      for (const d of report.diagnostics) out.push({ ...d, ruleId: ctx.ruleId, location: `${path}:${d.location}` })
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
  run: (ctx) => {
    const out: RuleDiagnostic[] = []
    for (const { path, data } of readMatchingJson<DarkPatternSpec>(ctx.project, /compliance\.json$/i, ctx)) {
      if (data.pricing === undefined) continue
      const report = checkDarkPatterns({ pricing: data.pricing })
      const receipt = ctx.interval.verify(`compliance-pricing:${path}`, report.ok, Math.max(1, (data.pricing.lineItems?.length ?? 0) + 1))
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
  trustBoundary: "declared critical field boxes and static CSS truncation hazards",
  needs: ["interval"],
  appliesTo: (p) => hasAnyFile(p, (f) => /critical-fields\.json$/i.test(f) || isCssFile(f) || isTsxFile(f)),
  run: (ctx) => {
    const out: RuleDiagnostic[] = []
    for (const { path, data } of readMatchingJson<{ readonly fields: readonly CriticalFieldSpec[] }>(ctx.project, /critical-fields\.json$/i)) {
      if (!Array.isArray(data.fields)) continue
      const res = checkCriticalFieldNonClipping(data.fields)
      const receipt = ctx.interval.verify(`critical-fields:${path}`, res.ok, Math.max(1, data.fields.length))
      for (const d of res.diagnostics) out.push({ ...d, ruleId: ctx.ruleId, location: `${path}:${d.location}`, receipt })
    }
    out.push(
      ...scanRegexDiagnostics({
        ctx,
        files: readTextFiles(ctx.project, (f) => isCssFile(f) || isTsxFile(f)),
        pattern: /(?:price|total|fee|consent|terms|legal)[^{;]{0,80}(?:text-overflow\s*:\s*ellipsis|line-clamp)/i,
        message: () => "Critical pricing or legal/consent field appears truncated via ellipsis or line-clamp.",
        severity: "warn",
      })
    )
    return out
  },
})

/** Opt-in compliance policy plugin pack (`presets.compliance`). */
export const compliancePlugin = definePlugin({
  name: "@ontoapp/screenproof/compliance",
  version: "1.0.0",
  rules: [consentCancelSymmetryRule, prominenceParityRule, preConsentSilenceRule, zeroDripPricingRule, criticalFieldNonClippingRule],
})
