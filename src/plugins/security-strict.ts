import { portableHost } from "./host-analysis"
import { sourceHandler } from "../kernel/analysis"
// Built-in securityStrictPlugin pack (category policy, preset securityStrict) covering P13b, P19, P22, P24b, P25, P26.
import { verifyCssExfilSurface, type CssExfilPolicy } from "../check/css-exfil/index"
import { type RouteHeaderPolicy } from "../check/headers/index"
import { type ClickjackingSpec } from "../check/layout/index"
import { readProjectStyles, sassLoadPaths } from "../extract/css/project-styles"
import { definePlugin, defineRule } from "../kernel/define"
import type { RuleDiagnostic } from "../kernel/types"
import type { CompiledSource } from "../lang/scss/origin"
import { hasAnyFile, isCodeFile, isHtmlFile, makeDiag, readMatchingJson } from "./shared"
import { appliesToCss } from "./style-analysis"

const inContextClickjackingRule = defineRule({
  id: "security/incontext-clickjacking",
  title: "P13b InContext anti-clickjacking overlay and opacity checks",
  category: "policy",
  preset: "securityStrict",
  defaultSeverity: "error",
  proofLevel: "interval-proved",
  trustBoundary: "declarative stacking specs for sensitive actions",
  needs: ["interval"],
  appliesTo: (p) => hasAnyFile(p, (f) => /clickjacking\.json$/i.test(f)),
  run: async (ctx) => {
    const out: RuleDiagnostic[] = []
    for (const { path, data } of await readMatchingJson<ClickjackingSpec>(ctx, /clickjacking\.json$/i, out)) {
      const { result: res, receipt } = ctx.check.clickjacking(data)
      for (const d of res.diagnostics) out.push({ ...d, ruleId: ctx.ruleId, location: `${path}:${d.location}`, receipt })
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
  trustBoundary: "Resolved call graph and fixed point over the configured source and sink labels.",
  needs: ["ast"],
  appliesTo: (p) => hasAnyFile(p, isCodeFile),
  ...sourceHandler(portableHost.taint),
})

const xsLeakHeadersRule = defineRule({
  id: "security/xs-leak-headers",
  title: "P22 XS-Leak multi-header isolation (COOP, CORP, frame-ancestors, nosniff)",
  category: "policy",
  preset: "securityStrict",
  defaultSeverity: "error",
  proofLevel: "static-ir-proved",
  trustBoundary: "declared route header policy specs",
  needs: ["model-checker"],
  appliesTo: (p) => hasAnyFile(p, (f) => /headers\.json$/i.test(f)),
  run: async (ctx) => {
    const out: RuleDiagnostic[] = []
    for (const { path, data } of await readMatchingJson<{ readonly routes: readonly RouteHeaderPolicy[] }>(ctx, /headers\.json$/i, out)) {
      if (!Array.isArray(data.routes)) continue
      const { result: report, receipt } = ctx.check.headers(data.routes)
      for (const f of report.findings) {
        out.push(
          makeDiag({ ctx, location: `${path}:${f.route}`, message: f.message, receipt, proofLevel: "static-ir-proved", severity: f.severity === "error" ? "error" : "warn" })
        )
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
  trustBoundary: "HTML policy declarations and Trusted Types factory flows in the loaded code.",
  needs: ["ast"],
  appliesTo: (p) => hasAnyFile(p, (f) => isHtmlFile(f) || isCodeFile(f)),
  ...sourceHandler(portableHost.sinks),
})

const ocapRule = defineRule({
  id: "security/ocap",
  title: "P25 object-capability confinement for ambient host globals",
  category: "policy",
  preset: "securityStrict",
  defaultSeverity: "error",
  proofLevel: "static-ir-proved",
  trustBoundary: "Reachable imports and transitive capabilities from the selected entry.",
  needs: ["ast"],
  appliesTo: (p) => hasAnyFile(p, isCodeFile),
  ...sourceHandler(portableHost.capabilities),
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
  optionsSchema: { type: "object", properties: { sassLoadPaths: { type: "array" } }, additionalProperties: false },
  appliesTo: appliesToCss,
  run: async (ctx, options) => {
    const out: RuleDiagnostic[] = []
    const policy: CssExfilPolicy = { hasUntrustedCss: true, allowSafeDataImages: true, allowRelativeUrls: true, allowLocalImports: true }
    const loadPaths = sassLoadPaths(new Map([[ctx.ruleId, { ...options }]]), [ctx.ruleId])
    const styles = await readProjectStyles(ctx.project, ctx.project.files, {
      components: true,
      sassLoadPaths: loadPaths,
      ...(ctx.signal === undefined ? {} : { signal: ctx.signal }),
    })
    const unread = (location: string, message: string): void => void out.push(makeDiag({ ctx, location, message, proofLevel: "unverified", severity: "inconclusive" }))
    for (const path of styles.unavailable) unread(path, "CSS source is unavailable.")
    for (const path of styles.unusedPartials) unread(path, "No stylesheet entry loads this Sass partial, so its rules were not checked.")
    const sheets: readonly CompiledSource[] = [...styles.files, ...styles.components.flatMap((component) => component.sheets)]
    for (const { filePath, source, origin } of sheets) {
      if (origin?.failure !== undefined) {
        unread(`${origin.failure.file}:${origin.failure.line}`, origin.failure.message)
        continue
      }
      const path = filePath.split("?")[0]!
      const report = verifyCssExfilSurface(source, policy)
      for (const f of report.findings) {
        const location = f.line !== undefined ? `${path}:${f.line}` : path
        if (f.severity === "inconclusive") unread(location, f.message)
        else out.push(makeDiag({ ctx, location, message: f.message, proofLevel: "static-ir-proved", severity: f.severity === "error" ? "error" : "warn" }))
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
