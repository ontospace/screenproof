// lemmascript-exempt(io-adapter): Wires all 11 formal AST/SMT/Bayleaf verifiers in src/verify/* into screenproof check with shared AST caching.
import type { ProjectSnapshot } from "../kernel/types"
import type { ReceiptClaim, ReceiptFinding, TrustBoundaryItem } from "../receipt"
import { verifyAgentUiSource } from "./agent-ui/index"
import type { VcCache } from "./cache"
import { proveUiMachineSource } from "./core"
import { verifyCrossOrigin } from "./cross-origin/index"
import { isUiMachineSource } from "./harness"
import { loadTypeScript } from "./hir"
import { verifyHydration } from "./hydration/index"
import { verifyStorageLensMigration } from "./lens/index"
import { verifyOcapConfinement } from "./ocap/index"
import { runPool } from "./pool"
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
  readonly allowedOrigins?: readonly string[]
  readonly signal?: AbortSignal
  /** Optional relative-file filter (e.g. from `--since <ref>`) restricting per-file reports while keeping full module graph. */
  readonly onlyFiles?: ReadonlySet<string>
  /** Optional shared AST cache across formal, auto-extract, and deep auditors. */
  readonly astCache?: Map<string, import("typescript").SourceFile>
}

const isCodeRel = (f: string): boolean => /\.(?:ts|tsx|mts|cts|js|jsx|mjs|cjs)$/.test(f) && !/\.(?:test|spec)\.[cm]?[jt]sx?$/.test(f)
const isTsxRel = (f: string): boolean => /\.(?:tsx|jsx)$/.test(f) && !/\.(?:test|spec)\.[jt]sx$/.test(f)

const REACT_CODE_TO_RULE: Readonly<Record<string, string>> = {
  "batched-lost-update": "react/lost-updates",
  "async-unmount-race": "react/async-unmount-race",
  "strict-mode-missing-cleanup": "react/strict-mode-idempotency",
  "effect-infinite-loop": "react/effect-termination",
  "effect-unstable-cycle": "react/effect-termination",
  "use-ref-render-mutation": "react/ref-purity",
  "use-sync-external-store-unstable-snapshot": "react/sync-external-store-stability",
  "use-sync-external-store-missing-ssr-snapshot": "react/sync-external-store-stability",
  "missing-context-provider": "react/provider-key-composition",
  "list-key-index": "react/provider-key-composition",
  "list-key-missing": "react/provider-key-composition",
  "missing-effect-dep": "react/effect-termination",
  "unstable-effect-dep": "react/effect-termination",
  "conditional-hook": "react/provider-key-composition",
  "hook-in-loop": "react/provider-key-composition",
}

const shouldIncludeFile = (rel: string, onlyFiles: ReadonlySet<string> | undefined): boolean => onlyFiles === undefined || onlyFiles.has(rel)

const mapSeverity = (sev: "error" | "warn" | "warning" | "inconclusive" | undefined): "error" | "warning" | "inconclusive" =>
  sev === "warn" || sev === "warning" ? "warning" : sev === "inconclusive" ? "inconclusive" : "error"

const hasReactSignal = (code: string): boolean =>
  code.includes("useState") ||
  code.includes("useEffect") ||
  code.includes("useLayoutEffect") ||
  code.includes("useRef") ||
  code.includes("useSyncExternalStore") ||
  code.includes("useContext") ||
  code.includes("createContext")

const hasSignalApi = (code: string): boolean =>
  code.includes("createSignal") || code.includes("createMemo") || code.includes("createEffect") || code.includes("$state") || code.includes("$derived") || code.includes("signal(")

const hasCrossOriginCue = (code: string): boolean =>
  code.includes("postMessage") ||
  code.includes('addEventListener("message"') ||
  code.includes("addEventListener('message'") ||
  code.includes("<iframe") ||
  code.includes("window.open")

const hasSanitizerCue = (code: string): boolean =>
  code.includes("innerHTML") ||
  code.includes("outerHTML") ||
  code.includes("dangerouslySetInnerHTML") ||
  code.includes("insertAdjacentHTML") ||
  code.includes("document.write") ||
  code.includes("DOMPurify") ||
  code.includes("createPolicy") ||
  code.includes("createContextualFragment")

const hasHydrationCue = (code: string): boolean =>
  code.includes("Date.now") ||
  code.includes("new Date") ||
  code.includes("Math.random") ||
  code.includes("randomUUID") ||
  code.includes("window.") ||
  code.includes("document.") ||
  code.includes("localStorage") ||
  code.includes("<p") ||
  code.includes("<button") ||
  code.includes("<a ")

const hasRenderCostCue = (code: string): boolean => code.includes(".map(") || code.includes(".Provider") || code.includes("React.memo") || code.includes("memo(")

const isLensMigrationSource = (code: string): boolean =>
  /\bexport\s+(?:const|function)\s+up\b/.test(code) &&
  /\bexport\s+(?:const|function)\s+down\b/.test(code) &&
  /\b(?:type|interface)\s+V1\b/.test(code) &&
  /\b(?:type|interface)\s+V2\b/.test(code)

/** Run all relevant formal AST/SMT/Bayleaf verifiers from `src/verify/*` against real project files. */
export const runFormalVerifiers = async (opts: FormalAuditOptions): Promise<FormalAuditResult> => {
  const { project, enabledRuleIds, onlyFiles } = opts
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

  const getAst = (rel: string, code: string): import("typescript").SourceFile => {
    const existing = astCache.get(rel)
    if (existing !== undefined) return existing
    const kind = rel.endsWith(".tsx") || rel.endsWith(".jsx") ? ts.ScriptKind.TSX : ts.ScriptKind.TS
    const sf = ts.createSourceFile(rel, code, ts.ScriptTarget.ES2024, true, kind)
    astCache.set(rel, sf)
    return sf
  }

  // 1. P11 Deep React AST/HIR verification
  const reactRulesActive = [...enabledRuleIds].some((id) => id.startsWith("react/"))
  if (reactRulesActive && tsxFiles.length > 0) {
    const candidates = tsxFiles.filter((f) => shouldIncludeFile(f.path, onlyFiles) && hasReactSignal(f.code))
    let reactChecked = 0
    for (const f of candidates) {
      const report = await verifyReactComponent(f.code, {
        fileName: f.path,
        sourceFile: getAst(f.path, f.code),
        ...(opts.cache !== undefined ? { cache: opts.cache } : {}),
      })
      reactChecked += 1
      for (const finding of report.findings) {
        if (finding.code === "opaque-hook-unmodeled") continue
        const mappedRule = REACT_CODE_TO_RULE[finding.code] ?? "react/provider-key-composition"
        if (!enabledRuleIds.has(mappedRule)) continue
        findings.push({
          severity: mapSeverity(finding.severity),
          code: mappedRule,
          location: `${f.path}:${finding.line ?? 1}`,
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
      ]) {
        if (enabledRuleIds.has(r)) {
          coveredRuleIds.add(r)
          const hasErr = findings.some((d) => d.code === r && d.severity === "error")
          if (!hasErr)
            proved.push({ subject: r, property: `Deep React AST analysis (${reactChecked} file(s))`, level: "static-ir-proved", detail: "Verified via src/verify/react." })
        }
      }
    }
  }

  // 2. P21 Cross-origin postMessage NFA -> DFA refutation
  if (enabledRuleIds.has("core/postmessage-sandbox")) {
    const coFiles = codeFiles.filter((f) => shouldIncludeFile(f.path, onlyFiles) && hasCrossOriginCue(f.code))
    if (coFiles.length > 0) {
      const report = await verifyCrossOrigin(coFiles, { allowedOrigins: opts.allowedOrigins ?? [] })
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
      if (report.ok && !report.inconclusive) {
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
  if (enabledRuleIds.has("core/proto-clobber")) {
    const pcFiles = codeFiles.filter((f) => shouldIncludeFile(f.path, onlyFiles) && (f.code.includes("__proto__") || f.code.includes("Object.assign") || /\]\s*=[^=]/.test(f.code)))
    if (pcFiles.length > 0) {
      const report = await verifyProtoClobber(pcFiles, { useSmt: opts.skipSmt !== true })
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
      if (report.ok) {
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
  if (enabledRuleIds.has("core/sanitizer-safety") || enabledRuleIds.has("security/trusted-types")) {
    const sanFiles = codeFiles.filter((f) => shouldIncludeFile(f.path, onlyFiles) && hasSanitizerCue(f.code))
    if (sanFiles.length > 0) {
      const report = await verifySanitizerDominance(sanFiles)
      if (enabledRuleIds.has("core/sanitizer-safety")) coveredRuleIds.add("core/sanitizer-safety")
      for (const f of report.findings) {
        const targetRule = f.code.includes("trusted-type") && enabledRuleIds.has("security/trusted-types") ? "security/trusted-types" : "core/sanitizer-safety"
        if (!enabledRuleIds.has(targetRule)) continue
        findings.push({ severity: mapSeverity(f.severity), code: targetRule, location: f.location, message: f.message, level: report.proofLevel })
      }
      if (report.ok && enabledRuleIds.has("core/sanitizer-safety")) {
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
  if (enabledRuleIds.has("security/pii-taint") && codeFiles.length > 0) {
    const report = await verifyTaintHygiene(codeFiles)
    coveredRuleIds.add("security/pii-taint")
    for (const f of report.findings) {
      const filePart = f.location.split(":")[0] ?? ""
      if (!shouldIncludeFile(filePart, onlyFiles)) continue
      findings.push({ severity: mapSeverity(f.severity), code: "security/pii-taint", location: f.location, message: f.message, level: report.proofLevel })
    }
    if (report.ok) {
      proved.push({
        subject: "security/pii-taint",
        property: `Inter-procedural taint lattice (${codeFiles.length} file(s))`,
        level: report.proofLevel,
        detail: "Verified via src/verify/taint.",
      })
    }
  }

  // 6. P25 Transitive oCap confinement
  if (enabledRuleIds.has("security/ocap") && codeFiles.length > 0) {
    const entry = codeFiles.find((f) => /^(?:src\/)?(?:main|index)\.[tj]sx?$/.test(f.path))?.path ?? codeFiles[0]!.path
    const report = await verifyOcapConfinement(
      codeFiles.map((f) => ({ path: f.path, code: f.code })),
      entry,
      { allowed: [] }
    )
    coveredRuleIds.add("security/ocap")
    for (const f of report.findings) {
      const filePart = f.location.split(":")[0] ?? ""
      if (!shouldIncludeFile(filePart, onlyFiles)) continue
      findings.push({
        severity: mapSeverity(f.severity === "error" ? "warn" : f.severity),
        code: "security/ocap",
        location: f.location,
        message: f.message,
        level: report.proofLevel,
      })
    }
  }

  // 7. P28 Hydration determinism (honest static-ir-proved)
  if (enabledRuleIds.has("core/hydration-proof") && tsxFiles.length > 0) {
    const hydFiles = tsxFiles.filter((f) => shouldIncludeFile(f.path, onlyFiles) && hasHydrationCue(f.code))
    if (hydFiles.length > 0) {
      coveredRuleIds.add("core/hydration-proof")
      let hydOk = true
      for (const f of hydFiles) {
        const report = await verifyHydration(f.code, { fileName: f.path, flagUnknownExternalCalls: false })
        if (!report.ok) hydOk = false
        for (const h of report.findings) {
          findings.push({ severity: mapSeverity(h.severity), code: "core/hydration-proof", location: `${f.path}:${h.line ?? 1}`, message: h.message, level: report.proofLevel })
        }
      }
      if (hydOk) {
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
  if (enabledRuleIds.has("core/signal-proof")) {
    const sigFiles = codeFiles.filter((f) => shouldIncludeFile(f.path, onlyFiles) && hasSignalApi(f.code))
    if (sigFiles.length > 0) {
      coveredRuleIds.add("core/signal-proof")
      let allOk = true
      for (const f of sigFiles) {
        const { report } = await verifySignalSource(f.code, { fileName: f.path })
        if (!report.ok) allOk = false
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
      if (allOk) {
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
  if (enabledRuleIds.has("performance/dom-cardinality")) {
    const rcFiles = tsxFiles.filter((f) => shouldIncludeFile(f.path, onlyFiles) && hasRenderCostCue(f.code))
    if (rcFiles.length > 0) {
      coveredRuleIds.add("performance/dom-cardinality")
      for (const f of rcFiles) {
        const report = await verifyRenderCostSource(f.code, { fileName: f.path })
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
  if ([...enabledRuleIds].some((id) => id.startsWith("agentic/"))) {
    const agentFiles = codeFiles.filter((f) => shouldIncludeFile(f.path, onlyFiles))
    if (agentFiles.length > 0) {
      const report = await verifyAgentUiSource(agentFiles)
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
  if (opts.skipSmt !== true) {
    const machineCandidates = codeFiles.filter((f) => shouldIncludeFile(f.path, onlyFiles) && isUiMachineSource(f.code))
    if (machineCandidates.length > 0) {
      const results = await runPool(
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
      for (const { path, res } of results) {
        if (res.ok && res.level === "smt-proved" && res.receipt !== undefined) {
          proved.push({
            subject: path,
            property: "UI machine invariant preservation",
            level: "smt-proved",
            detail: `Auto-discovered and proved via Bayleaf (${res.backendUsed ?? "auto"}).`,
          })
        } else if (res.status === "refuted" || res.status === "vacuous") {
          findings.push({
            severity: "error",
            code: "prove/refuted",
            location: path,
            message: res.reason ?? `Proof ${res.status}.`,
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
        if (report.ok) {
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

  return { findings, proved, trustBoundary, coveredRuleIds }
}
