// lemmascript-exempt(io-adapter): Wires all 11 formal AST/SMT/Bayleaf verifiers in src/verify/* into screenproof check with shared AST caching.
import type { ProjectSnapshot } from "../kernel/types"
import type { ReceiptClaim, ReceiptFinding, TrustBoundaryItem } from "../receipt"
import { verifyAgentUiSource } from "./agent-ui/index"
import { getCachedAst, isCodeRel, isTsxRel, loadTypeScript, type SharedAstCache } from "./ast-utils"
import type { VcCache } from "./cache"
import { proveUiMachineSource } from "./core"
import { verifyCrossOrigin } from "./cross-origin/index"
import {
  AGENT_UI_CUE_RE,
  hasCrossOriginCue,
  hasHydrationCue,
  hasProtoClobberCue,
  hasReactSignal,
  hasRenderCostCue,
  hasSanitizerCue,
  hasSignalApi,
  isLensMigrationSource,
  OCAP_CUE_RE,
  REACT_CODE_TO_RULE,
  TAINT_CUE_RE,
} from "./formal-cues"
import { isUiMachineSource } from "./harness"
import { hasSsrCues, verifyHydration } from "./hydration/index"
import { hasJsdocContractCue, verifyJsdocContracts } from "./jsdoc-contracts"
import { verifyStorageLensMigration } from "./lens/index"
import { verifyOcapConfinement } from "./ocap/index"
import { PoolAbortedError, runPool } from "./pool"
import { verifyProtoClobber } from "./proto-clobber/index"
import { verifyReactComponent } from "./react/index"
import { verifyRenderCostSource } from "./render-cost/index"
import { verifySanitizerDominance } from "./sanitizer/index"
import { verifySignalSource } from "./signals/index"
import { verifyTaintHygiene } from "./taint/index"

export interface FormalAuditResult {
  readonly findings: readonly ReceiptFinding[]
  readonly proved: readonly ReceiptClaim[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
  /** Rule IDs covered by a real formal verifier so callers can suppress redundant regex fallbacks. */
  readonly coveredRuleIds: ReadonlySet<string>
}

export interface FormalAuditOptions {
  readonly project: ProjectSnapshot
  readonly enabledRuleIds: ReadonlySet<string>
  readonly cache?: VcCache
  readonly skipSmt?: boolean
  /** Skip only Bayleaf UI machine proving (step 11) while keeping SMT checks in other verifiers active. */
  readonly skipProve?: boolean
  readonly allowedOrigins?: readonly string[]
  readonly signal?: AbortSignal
  /** Optional relative-file filter (e.g. from `--since <ref>`) restricting per-file reports while keeping full module graph. */
  readonly onlyFiles?: ReadonlySet<string>
  /** Optional shared AST cache across formal, auto-extract, and deep auditors. */
  readonly astCache?: SharedAstCache
  /** Restrict execution to `"per-file"` or `"global"` passes for multi-core sharding (default `"all"`). */
  readonly passMode?: "all" | "per-file" | "global"
}

const shouldIncludeFile = (rel: string, onlyFiles: ReadonlySet<string> | undefined): boolean => onlyFiles === undefined || onlyFiles.has(rel)

const isReactNativeSource = (code: string): boolean => /from\s+["'](?:react-native|expo(?:\/|-))/.test(code)

const isSsrHydrationCandidate = (code: string, projectHasSsr: boolean): boolean => (hasSsrCues(code) ? true : projectHasSsr && !isReactNativeSource(code))

const SEV_MAP: Readonly<Record<string, "error" | "warning" | "inconclusive">> = { warn: "warning", warning: "warning", info: "warning", inconclusive: "inconclusive" }
const mapSeverity = (sev: "error" | "warn" | "warning" | "info" | "inconclusive" | undefined): "error" | "warning" | "inconclusive" =>
  (sev !== undefined ? SEV_MAP[sev] : undefined) ?? "error"

/** Run all relevant formal AST/SMT/Bayleaf verifiers from `src/verify/*` against real project files. */
export const runFormalVerifiers = async (opts: FormalAuditOptions): Promise<FormalAuditResult> => {
  const stripLoc = (loc: string): string => loc.replace(/:\d+(?::\d+)?$/, "")
  const { project, enabledRuleIds, onlyFiles } = opts
  const runPerFile = opts.passMode !== "global"
  const runGlobal = opts.passMode !== "per-file"
  const findings: ReceiptFinding[] = []
  const proved: ReceiptClaim[] = []
  const trustBoundary: TrustBoundaryItem[] = []
  const coveredRuleIds = new Set<string>()
  const ts = await loadTypeScript()
  if (ts === undefined) return { findings, proved, trustBoundary, coveredRuleIds }

  const codeFiles: { path: string; code: string }[] = []
  const tsxFiles: { path: string; code: string }[] = []
  const astCache = opts.astCache ?? new Map<string, import("typescript").SourceFile>()

  for (const rel of project.files) {
    if (!isCodeRel(rel)) continue
    const code = project.readFile(rel)
    if (code === undefined) continue
    codeFiles.push({ path: rel, code })
    if (isTsxRel(rel)) tsxFiles.push({ path: rel, code })
  }

  const getAst = (rel: string, code: string): import("typescript").SourceFile => getCachedAst(ts, astCache, rel, code)

  // 1. P11 Deep React AST/HIR verification
  const reactRulesActive = runPerFile && [...enabledRuleIds].some((id) => id.startsWith("react/"))
  if (reactRulesActive && tsxFiles.length > 0) {
    const candidates = tsxFiles.filter((f) => shouldIncludeFile(f.path, onlyFiles) && hasReactSignal(f.code))
    let reactChecked = 0
    let reactHasOpaque = false
    for (const f of candidates) {
      const report = await verifyReactComponent(f.code, {
        fileName: f.path,
        sourceFile: getAst(f.path, f.code),
        skipSmt: opts.skipSmt === true,
        ...(opts.cache !== undefined ? { cache: opts.cache } : {}),
      })
      reactChecked += 1
      for (const finding of report.findings) {
        if (finding.code === "opaque-hook-unmodeled") {
          reactHasOpaque = true
          trustBoundary.push({
            surface: `react:${f.path}:${finding.line}`,
            reason: finding.message,
            mitigation: "Provide hookSummaries or verify behavior with browser checks.",
          })
          continue
        }
        const mappedRule = REACT_CODE_TO_RULE[finding.code]
        if (!enabledRuleIds.has(mappedRule) && !(mappedRule === "react/hook-order" && reactRulesActive)) continue
        findings.push({
          severity: mapSeverity(finding.severity),
          code: mappedRule,
          location: `${f.path}:${finding.line}`,
          message: finding.message,
          level: report.proofLevel,
          ...(finding.counterexample !== undefined ? { counterexample: finding.counterexample } : {}),
        })
      }
    }
    if (reactChecked > 0) {
      for (const r of [
        "react/lost-updates",
        "react/async-unmount-race",
        "react/strict-mode-idempotency",
        "react/effect-termination",
        "react/ref-purity",
        "react/sync-external-store-stability",
        "react/provider-key-composition",
      ]) {
        if (enabledRuleIds.has(r)) {
          coveredRuleIds.add(r)
          const hasAnyFinding = findings.some((d) => d.code === r)
          if (!hasAnyFinding && !reactHasOpaque) {
            proved.push({ subject: r, property: `Deep React AST analysis (${reactChecked} file(s))`, level: "static-ir-proved", detail: "Verified via src/verify/react." })
          }
        }
      }
    }
  }

  // 2. P21 Cross-origin postMessage NFA -> DFA refutation
  if (runGlobal && enabledRuleIds.has("core/postmessage-sandbox")) {
    const coFiles = codeFiles.filter((f) => shouldIncludeFile(f.path, onlyFiles) && hasCrossOriginCue(f.code))
    if (coFiles.length > 0) {
      const report = await verifyCrossOrigin(
        coFiles.map((f) => ({ ...f, sourceFile: getAst(f.path, f.code) })),
        { allowedOrigins: opts.allowedOrigins ?? [], ...(astCache instanceof Map ? { astCache } : {}) }
      )
      coveredRuleIds.add("core/postmessage-sandbox")
      for (const f of report.findings) {
        findings.push({
          severity: mapSeverity(f.severity),
          code: "core/postmessage-sandbox",
          location: f.location,
          message: f.message,
          level: report.proofLevel,
          ...(f.witness !== undefined ? { counterexample: `Spoofable origin: ${f.witness}` } : {}),
        })
      }
      if (report.ok && !report.inconclusive && report.findings.length === 0) {
        proved.push({
          subject: "core/postmessage-sandbox",
          property: `Origin-guard NFA->DFA verification (${coFiles.length} file(s))`,
          level: report.proofLevel,
          detail: "Verified via src/verify/cross-origin.",
        })
      }
    }
  }

  // 3. P23 Prototype pollution & DOM clobbering CFG guard dominance
  if (runPerFile && enabledRuleIds.has("core/proto-clobber")) {
    const pcFiles = codeFiles.filter((f) => shouldIncludeFile(f.path, onlyFiles) && hasProtoClobberCue(f.code))
    if (pcFiles.length > 0) {
      const report = await verifyProtoClobber(
        pcFiles.map((f) => ({ ...f, sourceFile: getAst(f.path, f.code) })),
        {
          useSmt: opts.skipSmt !== true,
          skipSmt: opts.skipSmt === true,
          astCache,
          ...(opts.cache !== undefined ? { cache: opts.cache } : {}),
        }
      )
      coveredRuleIds.add("core/proto-clobber")
      for (const f of report.findings) {
        findings.push({
          severity: mapSeverity(f.severity),
          code: "core/proto-clobber",
          location: f.location,
          message: f.message,
          level: report.proofLevel,
        })
      }
      if (report.ok && !report.inconclusive && report.findings.length === 0) {
        proved.push({
          subject: "core/proto-clobber",
          property: `CFG guard dominance (${pcFiles.length} file(s))`,
          level: report.proofLevel,
          detail: "Verified via src/verify/proto-clobber.",
        })
      }
    }
  }

  // 4. P24a/P24b Sanitizer dominance & anti-mXSS
  if (runPerFile && (enabledRuleIds.has("core/sanitizer-safety") || enabledRuleIds.has("security/trusted-types"))) {
    const sanFiles = codeFiles.filter((f) => shouldIncludeFile(f.path, onlyFiles) && hasSanitizerCue(f.code))
    if (sanFiles.length > 0) {
      const report = await verifySanitizerDominance(
        sanFiles.map((f) => ({ ...f, sourceFile: getAst(f.path, f.code) })),
        { astCache }
      )
      if (enabledRuleIds.has("core/sanitizer-safety")) coveredRuleIds.add("core/sanitizer-safety")
      for (const f of report.findings) {
        const targetRule = f.code.includes("trusted-type") && enabledRuleIds.has("security/trusted-types") ? "security/trusted-types" : "core/sanitizer-safety"
        if (!enabledRuleIds.has(targetRule)) continue
        findings.push({ severity: mapSeverity(f.severity), code: targetRule, location: f.location, message: f.message, level: report.proofLevel })
      }
      if (report.ok && report.findings.length === 0 && enabledRuleIds.has("core/sanitizer-safety")) {
        proved.push({
          subject: "core/sanitizer-safety",
          property: `Sanitizer dominance & anti-mXSS (${sanFiles.length} file(s))`,
          level: report.proofLevel,
          detail: "Verified via src/verify/sanitizer.",
        })
      }
    }
  }

  // 5. P19 Inter-procedural PII taint lattice
  if (runGlobal && enabledRuleIds.has("security/pii-taint") && codeFiles.length > 0) {
    const taintFiles = codeFiles.filter((f) => TAINT_CUE_RE.test(f.code))
    coveredRuleIds.add("security/pii-taint")
    if (taintFiles.length > 0) {
      const report = await verifyTaintHygiene(
        taintFiles.map((f) => ({ ...f, sourceFile: getAst(f.path, f.code) })),
        { astCache }
      )
      for (const f of report.findings) {
        if (!shouldIncludeFile(stripLoc(f.location), onlyFiles)) continue
        findings.push({ severity: mapSeverity(f.severity), code: "security/pii-taint", location: f.location, message: f.message, level: report.proofLevel })
      }
      if (report.ok && report.findings.length === 0) {
        proved.push({
          subject: "security/pii-taint",
          property: `Inter-procedural taint lattice (${taintFiles.length} file(s))`,
          level: report.proofLevel,
          detail: "Verified via src/verify/taint.",
        })
      }
    }
  }

  // 6. P25 Transitive oCap confinement
  if (runGlobal && enabledRuleIds.has("security/ocap") && codeFiles.length > 0) {
    coveredRuleIds.add("security/ocap")
    if (codeFiles.some((f) => OCAP_CUE_RE.test(f.code))) {
      const entry = codeFiles.find((f) => /^(?:src\/)?(?:main|index)\.[tj]sx?$/.test(f.path))?.path ?? codeFiles[0]!.path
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

  // 7. P28 Hydration determinism (honest static-ir-proved)
  if (runPerFile && enabledRuleIds.has("core/hydration-proof")) {
    coveredRuleIds.add("core/hydration-proof")
    const projectHasSsr = project.capabilities?.ssr === true
    const hydFiles = tsxFiles.filter((f) => shouldIncludeFile(f.path, onlyFiles) && isSsrHydrationCandidate(f.code, projectHasSsr) && hasHydrationCue(f.code, true))
    if (hydFiles.length > 0) {
      let hydOk = true
      let hydCount = 0
      for (const f of hydFiles) {
        const report = await verifyHydration(f.code, {
          fileName: f.path,
          sourceFile: getAst(f.path, f.code),
          flagUnknownExternalCalls: false,
          checkSsrDrift: true,
          skipSmt: opts.skipSmt === true,
          ...(opts.cache !== undefined ? { cache: opts.cache } : {}),
          ...(opts.signal !== undefined ? { signal: opts.signal } : {}),
        })
        if (!report.ok) hydOk = false
        hydCount += report.findings.length
        for (const h of report.findings) {
          findings.push({ severity: mapSeverity(h.severity), code: "core/hydration-proof", location: `${f.path}:${h.line ?? 1}`, message: h.message, level: report.proofLevel })
        }
      }
      if (hydOk && hydCount === 0) {
        proved.push({
          subject: "core/hydration-proof",
          property: `SSR/CSR hydration determinism (${hydFiles.length} file(s))`,
          level: "static-ir-proved",
          detail: "Verified via src/verify/hydration.",
        })
      }
    }
  }

  // 8. P29 SignalProof extraction & graph verification
  if (runPerFile && enabledRuleIds.has("core/signal-proof")) {
    const sigFiles = codeFiles.filter((f) => shouldIncludeFile(f.path, onlyFiles) && hasSignalApi(f.code))
    if (sigFiles.length > 0) {
      coveredRuleIds.add("core/signal-proof")
      let allOk = true
      let sigCount = 0
      for (const f of sigFiles) {
        const { report } = await verifySignalSource(f.code, { fileName: f.path, sourceFile: getAst(f.path, f.code) })
        if (!report.ok) allOk = false
        sigCount += report.findings.length
        for (const sf of report.findings) {
          findings.push({
            severity: mapSeverity(sf.severity),
            code: "core/signal-proof",
            location: `${f.path}:${sf.nodeId ?? sf.code}`,
            message: sf.message,
            level: "static-ir-proved",
          })
        }
      }
      if (allOk && sigCount === 0) {
        proved.push({
          subject: "core/signal-proof",
          property: `Signal graph acyclicity & purity (${sigFiles.length} file(s))`,
          level: "static-ir-proved",
          detail: "Verified via src/verify/signals.",
        })
      }
    }
  }

  // 9. P32 Render cost AST
  if (runPerFile && enabledRuleIds.has("performance/dom-cardinality")) {
    const rcFiles = tsxFiles.filter((f) => shouldIncludeFile(f.path, onlyFiles) && hasRenderCostCue(f.code))
    if (rcFiles.length > 0) {
      coveredRuleIds.add("performance/dom-cardinality")
      for (const f of rcFiles) {
        const report = await verifyRenderCostSource(f.code, { fileName: f.path, sourceFile: getAst(f.path, f.code) })
        for (const rf of report.findings) {
          findings.push({
            severity: mapSeverity(rf.severity === "error" ? "warn" : rf.severity),
            code: "performance/dom-cardinality",
            location: `${f.path}:${rf.line ?? 1}`,
            message: rf.message,
            level: report.proofLevel,
          })
        }
      }
    }
  }

  // 10. P27 Agentic UI AST extraction
  if (runGlobal && [...enabledRuleIds].some((id) => id.startsWith("agentic/"))) {
    const agentFiles = codeFiles.filter((f) => shouldIncludeFile(f.path, onlyFiles) && AGENT_UI_CUE_RE.test(f.code))
    if (agentFiles.length > 0) {
      const report = await verifyAgentUiSource(
        agentFiles.map((f) => ({ ...f, sourceFile: getAst(f.path, f.code) })),
        { astCache }
      )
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

  // 11. Auto-discovered Bayleaf UI machines & bidirectional storage lenses (skipped on --profile fast)
  if (runPerFile && opts.skipSmt !== true) {
    const machineCandidates = opts.skipProve === true ? [] : codeFiles.filter((f) => shouldIncludeFile(f.path, onlyFiles) && isUiMachineSource(f.code))
    if (machineCandidates.length > 0) {
      let results: readonly { readonly path: string; readonly res: Awaited<ReturnType<typeof proveUiMachineSource>> }[] = []
      try {
        results = await runPool(
          machineCandidates,
          async (f, _i, sig) => ({
            path: f.path,
            res: await proveUiMachineSource(f.code, {
              fileName: f.path,
              ...(opts.cache !== undefined ? { cache: opts.cache } : {}),
              signal: sig,
            }),
          }),
          ...(opts.signal !== undefined ? [{ signal: opts.signal }] : [{}])
        )
      } catch (err) {
        if (err instanceof PoolAbortedError || opts.signal?.aborted) {
          trustBoundary.push({ surface: "machine:pool", reason: "Proof pool aborted before completion.", mitigation: "Re-run without cancellation or raise --max-duration." })
        } else {
          throw err
        }
      }
      for (const { path, res } of results) {
        if (res.ok && res.level === "smt-proved" && res.receipt !== undefined) {
          proved.push({
            subject: path,
            property: "UI machine invariant preservation",
            level: "smt-proved",
            detail: `Auto-discovered and proved (${res.backendUsed ?? "auto"}).`,
          })
        } else if (res.status === "refuted" || res.status === "vacuous") {
          const cleanMsg = res.reason ?? `Proof ${res.status}.`
          findings.push({
            severity: "error",
            code: "prove/refuted",
            location: path,
            message: cleanMsg,
            ...(res.counterexample !== undefined ? { counterexample: res.counterexample } : {}),
          })
        } else {
          trustBoundary.push({ surface: `machine:${path}`, reason: res.reason ?? res.status, mitigation: "Keep machine in HIR subset or run screenproof fuzz." })
        }
      }
    }

    if (enabledRuleIds.has("core/storage-lenses")) {
      const lensFiles = codeFiles.filter((f) => shouldIncludeFile(f.path, onlyFiles) && isLensMigrationSource(f.code))
      for (const f of lensFiles) {
        const report = await verifyStorageLensMigration({ name: f.path, storageKind: "localStorage", source: f.code })
        coveredRuleIds.add("core/storage-lenses")
        for (const lf of report.findings) {
          findings.push({ severity: mapSeverity(lf.severity), code: "core/storage-lenses", location: f.path, message: lf.message, level: report.proofLevel })
        }
        if (report.ok && report.findings.length === 0) {
          proved.push({
            subject: `core/storage-lenses:${f.path}`,
            property: "Bidirectional migration round-trip",
            level: report.proofLevel,
            detail: `Verified via ${report.backendUsed}.`,
          })
        }
      }
    }
  }

  // 12. JSDoc consumer & purity contracts (@screenproof-*)
  if (runGlobal && codeFiles.length > 0 && codeFiles.some((f) => hasJsdocContractCue(f.code))) {
    const jsdocReport = await verifyJsdocContracts(
      codeFiles.map((f) => ({ ...f, sourceFile: getAst(f.path, f.code) })),
      {
        rootDir: project.rootDir,
        astCache,
        skipSmt: opts.skipSmt === true,
        ...(opts.cache !== undefined ? { cache: opts.cache } : {}),
        ...(opts.signal !== undefined ? { signal: opts.signal } : {}),
      }
    )
    for (const jf of jsdocReport.findings) {
      if (!shouldIncludeFile(stripLoc(jf.location), onlyFiles)) continue
      findings.push({
        severity: mapSeverity(jf.severity),
        code: jf.code,
        location: jf.location,
        message: jf.message,
        level: jf.level,
        ...(jf.counterexample !== undefined ? { counterexample: jf.counterexample } : {}),
      })
    }
    proved.push(...jsdocReport.proved)
    trustBoundary.push(...jsdocReport.trustBoundary)
  }

  return { findings, proved, trustBoundary, coveredRuleIds }
}
