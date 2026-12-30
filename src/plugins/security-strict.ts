// lemmascript-exempt(io-adapter): Built-in securityStrictPlugin pack (category policy, preset securityStrict) covering P13b, P19, P22, P24b, P25, P26.
import { verifyCssExfilSurface, type CssExfilPolicy } from "../check/css-exfil/index"
import { verifyHeaderPolicies, type RouteHeaderPolicy } from "../check/headers/index"
import { checkInContextClickjacking, type ClickjackingSpec } from "../check/layout/index"
import { definePlugin, defineRule } from "../kernel/define"
import type { RuleDiagnostic } from "../kernel/types"
import { hasAnyFile, isCodeFile, isCssFile, isHtmlFile, makeDiag, readMatchingJson, readTextFiles, scanRegexDiagnostics } from "./shared"

const inContextClickjackingRule = defineRule({
  id: "security/incontext-clickjacking",
  title: "P13b InContext anti-clickjacking overlay and opacity checks",
  category: "policy",
  preset: "securityStrict",
  defaultSeverity: "error",
  proofLevel: "interval-proved",
  trustBoundary: "declarative stacking specs for sensitive actions",
  needs: [],
  appliesTo: (p) => hasAnyFile(p, (f) => /clickjacking\.json$/i.test(f)),
  run: (ctx) => {
    const out: RuleDiagnostic[] = []
    for (const { path, data } of readMatchingJson<ClickjackingSpec>(ctx.project, /clickjacking\.json$/i)) {
      const res = checkInContextClickjacking(data)
      for (const d of res.diagnostics) out.push({ ...d, ruleId: ctx.ruleId, location: `${path}:${d.location}`, receipt: res.receipt })
    }
    return out
  },
})

const piiTaintRule = defineRule({
  id: "security/pii-taint",
  title: "P19 PII/secret taint-to-sink hygiene and pre-submit barrier",
  category: "policy",
  preset: "securityStrict",
  defaultSeverity: "error",
  proofLevel: "static-ir-proved",
  trustBoundary: "static identifier taint patterns; full inter-procedural analysis runs in @ontoapp/screenproof/verify",
  needs: [],
  appliesTo: (p) => hasAnyFile(p, isCodeFile),
  run: (ctx) =>
    scanRegexDiagnostics({
      ctx,
      files: readTextFiles(ctx.project, isCodeFile),
      pattern:
        /\b(?:console\.(?:log|info|debug)|analytics\.track|localStorage\.setItem|sessionStorage\.setItem)\([^)]*\b(?:password|ssn|creditCard|apiKey|accessToken|secret|privateKey)\b/i,
      message: (m) => `Potential PII/secret taint leak into sink: ${m[0].slice(0, 60)}.`,
    }),
})

const xsLeakHeadersRule = defineRule({
  id: "security/xs-leak-headers",
  title: "P22 XS-Leak multi-header isolation (COOP, CORP, frame-ancestors, nosniff)",
  category: "policy",
  preset: "securityStrict",
  defaultSeverity: "error",
  proofLevel: "static-ir-proved",
  trustBoundary: "declared route header policy specs",
  needs: [],
  appliesTo: (p) => hasAnyFile(p, (f) => /headers\.json$/i.test(f)),
  run: (ctx) => {
    const out: RuleDiagnostic[] = []
    for (const { path, data } of readMatchingJson<{ readonly routes: readonly RouteHeaderPolicy[] }>(ctx.project, /headers\.json$/i)) {
      if (!Array.isArray(data.routes)) continue
      const report = verifyHeaderPolicies(data.routes)
      for (const f of report.findings) {
        out.push(makeDiag({ ctx, location: `${path}:${f.route}`, message: f.message, proofLevel: "static-ir-proved", severity: f.severity === "error" ? "error" : "warn" }))
      }
    }
    return out
  },
})

const trustedTypesRule = defineRule({
  id: "security/trusted-types",
  title: "P24b Trusted Types CSP directive and raw DOM sink avoidance",
  category: "policy",
  preset: "securityStrict",
  defaultSeverity: "error",
  proofLevel: "static-ir-proved",
  trustBoundary: "static CSP header and HTML/code sink checks",
  needs: [],
  appliesTo: (p) => hasAnyFile(p, (f) => isHtmlFile(f) || isCodeFile(f)),
  run: (ctx) => {
    const out: RuleDiagnostic[] = []
    for (const file of readTextFiles(ctx.project, isHtmlFile)) {
      if (/Content-Security-Policy/i.test(file.content) && !/require-trusted-types-for\s+['"]script['"]/i.test(file.content)) {
        out.push(
          makeDiag({
            ctx,
            location: `${file.path}:1`,
            message: "CSP meta tag omits require-trusted-types-for 'script'.",
            proofLevel: "static-ir-proved",
            severity: "warn",
          })
        )
      }
    }
    out.push(
      ...scanRegexDiagnostics({
        ctx,
        files: readTextFiles(ctx.project, isCodeFile),
        pattern: /\.insertAdjacentHTML\s*\(|\brange\.createContextualFragment\s*\(/,
        message: (m) => `Sink "${m[0].trim()}" requires a TrustedHTML policy under Trusted Types.`,
      })
    )
    return out
  },
})

const ocapRule = defineRule({
  id: "security/ocap",
  title: "P25 object-capability confinement for ambient host globals",
  category: "policy",
  preset: "securityStrict",
  defaultSeverity: "error",
  proofLevel: "static-ir-proved",
  trustBoundary: "static ambient capability reference scan; full reachability runs in @ontoapp/screenproof/verify",
  needs: [],
  appliesTo: (p) => hasAnyFile(p, isCodeFile),
  run: (ctx) =>
    scanRegexDiagnostics({
      ctx,
      files: readTextFiles(ctx.project, isCodeFile),
      pattern: /\b(?:document\.cookie|navigator\.clipboard|navigator\.geolocation|globalThis\.eval)\b/,
      message: (m) => `Ambient capability "${m[0]}" violates oCap confinement; pass an explicit capability handle instead.`,
      severity: "warn",
    }),
})

const cssExfilRule = defineRule({
  id: "security/css-exfil",
  title: "P26 CSS attribute-selector exfiltration and external url()/@import surface",
  category: "policy",
  preset: "securityStrict",
  defaultSeverity: "error",
  proofLevel: "static-ir-proved",
  trustBoundary: "CSS source files scanned against P26 exfiltration policy",
  needs: [],
  appliesTo: (p) => hasAnyFile(p, isCssFile),
  run: (ctx) => {
    const out: RuleDiagnostic[] = []
    const policy: CssExfilPolicy = { hasUntrustedCss: true }
    for (const file of readTextFiles(ctx.project, isCssFile)) {
      const report = verifyCssExfilSurface(file.content, policy)
      for (const f of report.findings) {
        out.push(makeDiag({ ctx, location: file.path, message: f.message, proofLevel: "static-ir-proved", severity: f.severity === "error" ? "error" : "warn" }))
      }
    }
    return out
  },
})

/** Opt-in strict security policy plugin pack (`presets.securityStrict`). */
export const securityStrictPlugin = definePlugin({
  name: "@ontoapp/screenproof/security-strict",
  version: "1.0.0",
  rules: [inContextClickjackingRule, piiTaintRule, xsLeakHeadersRule, trustedTypesRule, ocapRule, cssExfilRule],
})
