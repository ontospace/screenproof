import { mapAsync } from "../lang/ts/async"
import { runSourceBatch, type LowerSources } from "../kernel/source-batch"
import { compilerAnalysis } from "../kernel/analysis-evidence"
import type { Analysis } from "../kernel/analysis"
import { mapSeverity, shouldIncludeFile, stripLoc } from "../kernel/location"
import { originPolicy } from "../verify/cross-origin/options"
import { verifyCrossOrigin } from "../verify/cross-origin/index"
import { hasSanitizerCue, OCAP_CUE_RE, TAINT_CUE_RE } from "../verify/formal-cues"
import { verifyOcapConfinement } from "../verify/ocap/index"
import { verifyPortableObjectFlow, type ProtoClobberOptions } from "../verify/proto-clobber/portable"
import { verifySanitizerDominance } from "../verify/sanitizer/index"
import { verifyTaintHygiene } from "../verify/taint/index"
import { documentPolicies } from "./policy-documents"

const analyze = (phase: Analysis["phase"], lower: LowerSources, html?: "core/postmessage-sandbox" | "security/trusted-types") =>
  compilerAnalysis({
    phase,
    run: async (opts) =>
      runSourceBatch(opts, async (ctx) => {
        if (html) documentPolicies(ctx, html)
        await lower(ctx)
      }),
  })

export const hostAnalyses = (solve?: ProtoClobberOptions["solve"]) => {
  const origins = analyze(
    "project",
    async ({ opts, getAst, astCache, codeFiles, findings, proved, coveredRuleIds }) => {
      const { enabledRuleIds, onlyFiles } = opts
      // 2. P21 Cross-origin postMessage NFA -> DFA refutation
      if (enabledRuleIds.has("core/postmessage-sandbox")) {
        const coFiles = codeFiles.filter((f) => shouldIncludeFile(f.path, onlyFiles))
        if (coFiles.length > 0) {
          const policy = opts.allowedOrigins ?? originPolicy(opts.options?.get("core/postmessage-sandbox"))
          const report = await verifyCrossOrigin(await mapAsync(coFiles, async (f) => ({ ...f, sourceFile: await getAst(f.path, f.code) })), {
            ...(policy === undefined ? {} : { allowedOrigins: policy }),
            ...(astCache instanceof Map ? { astCache } : {}),
          })
          if (report.obligations > 0) coveredRuleIds.add("core/postmessage-sandbox")
          for (const f of report.findings) {
            findings.push({
              severity: mapSeverity(f.severity),
              code: "core/postmessage-sandbox",
              location: f.location,
              message: f.message,
              level: f.severity === "inconclusive" ? "unverified" : report.proofLevel,
              ...(f.witness !== undefined ? { counterexample: `Spoofable origin: ${f.witness}` } : {}),
            })
          }
          if (report.obligations > 0 && report.ok && !report.inconclusive && report.findings.length === 0) {
            proved.push({
              ruleId: "core/postmessage-sandbox",
              subject: "core/postmessage-sandbox",
              property: `${report.obligations} cross-origin obligation(s), including ${report.guardChecks.length} origin DFA check(s)`,
              level: report.proofLevel,
              detail:
                policy === undefined
                  ? "Checked that each modeled origin guard accepts a finite nonempty language. Supply allowedOrigins to check authorization."
                  : "Checked guard inclusion in the configured allowedOrigins with a DFA product.",
            })
          }
        }
      }
    },
    "core/postmessage-sandbox"
  )

  const objects = analyze("source", async ({ opts, getAst, astCache, codeFiles, findings, proved, coveredRuleIds }) => {
    const { enabledRuleIds, onlyFiles } = opts
    // 3. P23 Prototype pollution & DOM clobbering CFG guard dominance
    if (enabledRuleIds.has("core/proto-clobber")) {
      const pcFiles = codeFiles.filter((f) => shouldIncludeFile(f.path, onlyFiles))
      if (pcFiles.length > 0) {
        const report = await verifyPortableObjectFlow(await mapAsync(codeFiles, async (f) => ({ ...f, sourceFile: await getAst(f.path, f.code) })), {
          ...(onlyFiles ? { onlyFiles } : {}),
          solve,
          signal: opts.signal,
          useSmt: opts.skipSmt !== true,
          skipSmt: opts.skipSmt === true,
          ...(opts.timeoutMs !== undefined ? { smtTimeoutMs: opts.timeoutMs } : {}),
          astCache,
          ...(opts.cache !== undefined ? { cache: opts.cache } : {}),
        })
        if (report.obligations || report.findings.length) coveredRuleIds.add("core/proto-clobber")
        for (const f of report.findings) {
          findings.push({
            severity: mapSeverity(f.severity),
            code: "core/proto-clobber",
            location: f.location,
            message: f.message,
            level: f.severity === "inconclusive" ? "unverified" : f.receipt ? "smt-proved" : "static-ir-proved",
            ...(f.receipt ? { receipt: f.receipt } : {}),
          })
        }
        if (report.obligations > 0 && report.ok && !report.inconclusive && report.findings.length === 0) {
          proved.push({
            ruleId: "core/proto-clobber",
            subject: "core/proto-clobber",
            ...(report.receipts.length ? { receipts: report.receipts } : {}),
            property: `Guard dominance for ${report.obligations} modeled property writes`,
            level: report.proofLevel,
            detail: `Checked the finite key exclusion sets and ${report.receipts.length} symbolic guard obligations.`,
          })
        }
      }
    }
  })

  const sinks = analyze(
    "source",
    async ({ opts, getAst, astCache, codeFiles, findings, proved, coveredRuleIds }) => {
      const { enabledRuleIds, onlyFiles } = opts
      // 4. P24a/P24b Sanitizer dominance & anti-mXSS
      if (enabledRuleIds.has("core/sanitizer-safety") || enabledRuleIds.has("security/trusted-types")) {
        const sanFiles = codeFiles
        if (sanFiles.some((f) => hasSanitizerCue(f.code))) {
          const report = await verifySanitizerDominance(await mapAsync(sanFiles, async (f) => ({ ...f, sourceFile: await getAst(f.path, f.code) })), { astCache })
          if (enabledRuleIds.has("core/sanitizer-safety")) coveredRuleIds.add("core/sanitizer-safety")
          for (const f of report.findings) {
            const targetRule = f.code.includes("trusted-type") && enabledRuleIds.has("security/trusted-types") ? "security/trusted-types" : "core/sanitizer-safety"
            if (!enabledRuleIds.has(targetRule) || !shouldIncludeFile(stripLoc(f.location), onlyFiles)) continue
            findings.push({
              severity: mapSeverity(f.severity),
              code: targetRule,
              location: f.location,
              message: f.message,
              level: f.severity === "inconclusive" ? "unverified" : report.proofLevel,
            })
          }
          if (report.obligations > 0 && report.ok && report.findings.length === 0 && enabledRuleIds.has("core/sanitizer-safety") && !onlyFiles) {
            proved.push({
              ruleId: "core/sanitizer-safety",
              subject: "core/sanitizer-safety",
              property: `HTML state at ${report.obligations} modeled writes`,
              level: report.proofLevel,
              detail: "Lexically scoped HTML states after propagation of function returns.",
            })
          }
        }
      }
    },
    "security/trusted-types"
  )

  const taint = analyze("project", async ({ opts, getAst, astCache, codeFiles, findings, proved, coveredRuleIds }) => {
    const { enabledRuleIds, onlyFiles } = opts
    // 5. P19 Inter-procedural PII taint lattice
    if (enabledRuleIds.has("security/pii-taint") && codeFiles.length > 0) {
      const taintFiles = codeFiles
      coveredRuleIds.add("security/pii-taint")
      if (taintFiles.some((f) => TAINT_CUE_RE.test(f.code))) {
        const report = await verifyTaintHygiene(await mapAsync(taintFiles, async (f) => ({ ...f, sourceFile: await getAst(f.path, f.code) })), { astCache })
        for (const f of report.findings) {
          if (!shouldIncludeFile(stripLoc(f.location), onlyFiles)) continue
          findings.push({
            severity: mapSeverity(f.severity),
            code: "security/pii-taint",
            location: f.location,
            message: f.message,
            level: report.proofLevel,
            meta: { trace: f.trace },
          })
        }
        if (report.obligations > 0 && report.ok && report.findings.length === 0 && !onlyFiles) {
          proved.push({
            ruleId: "security/pii-taint",
            subject: "security/pii-taint",
            property: `Inter-procedural taint lattice (${taintFiles.length} file(s))`,
            level: report.proofLevel,
            detail: `Reached a fixed point for ${report.functionSummaries.length} summaries and checked ${report.obligations} sink arguments against their label bounds.`,
          })
        }
      }
    }
  })

  const capabilities = analyze("project", async ({ opts, astCache, codeFiles, findings, coveredRuleIds }) => {
    const { enabledRuleIds, onlyFiles } = opts
    // 6. P25 Transitive oCap confinement
    if (enabledRuleIds.has("security/ocap") && codeFiles.length > 0) {
      coveredRuleIds.add("security/ocap")
      if (codeFiles.some((f) => OCAP_CUE_RE.test(f.code))) {
        const entry = opts.entry ?? codeFiles.find((f) => /^(?:src\/)?(?:main|index)\.[tj]sx?$/.test(f.path))?.path ?? codeFiles[0]!.path
        const report = await verifyOcapConfinement(codeFiles, entry, { allowed: [], astCache })
        for (const f of report.findings) {
          if (!shouldIncludeFile(stripLoc(f.location), onlyFiles)) continue
          findings.push({
            severity: mapSeverity(f.severity === "error" ? "warn" : f.severity),
            code: "security/ocap",
            location: f.location,
            message: f.message,
            level: report.proofLevel,
          })
        }
      }
    }
  })

  return { origins, objects, sinks, taint, capabilities }
}
export const portableHost = hostAnalyses()
