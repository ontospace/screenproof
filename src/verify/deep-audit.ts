// Wires all 5 deep formal verification suites (react-tree, concurrency, security, systems, jank) into screenproof check with lazy shared ASTs, rule filtering, and bounded pool execution.
import type { ProjectSnapshot } from "../kernel/types"
import type { ReceiptClaim, ReceiptFinding, TrustBoundaryItem } from "../receipt"
import { getCachedAst, isCodeRel, isCssRel, isTsxRel, loadTypeScript, type SharedAstCache } from "./ast-utils"
import type { VcCache } from "./cache"
import { shouldIncludeFile as inScope } from "./formal-ts-pass"
import { runFrameworkPlugins, type InternalFrameworkVerifyContext } from "../frameworks/index"
import { verifyConcurrencyDeep } from "./deep/concurrency/index"
import { verifyJankDeep } from "./deep/jank/index"
import { verifySecurityDeep } from "./deep/security/index"
import { matchSystemsCues, verifySystemsDeep } from "./deep/systems/index"
import type { FormalAuditResult } from "./formal-verifiers"
import { PoolAbortedError, runPool } from "./pool"

export interface DeepAuditOptions {
  readonly project: ProjectSnapshot
  readonly skipSmt?: boolean
  readonly onlyFiles?: ReadonlySet<string>
  readonly timeoutMs?: number
  readonly astCache?: SharedAstCache
  /** Optional enabled rule IDs allowing callers to disable slow `deep/*` suites or checks. */
  readonly enabledRuleIds?: ReadonlySet<string>
  readonly cache?: VcCache
  readonly signal?: AbortSignal
  readonly concurrency?: number
  readonly reactTreeGroup?: "a" | "b"
}

const isDeepSuiteEnabled = (enabledRuleIds: ReadonlySet<string> | undefined, prefix: string): boolean => {
  if (enabledRuleIds === undefined) return true
  if (enabledRuleIds.has(prefix) || enabledRuleIds.has(`${prefix}/*`)) return true
  for (const id of enabledRuleIds) {
    if (id.startsWith(`${prefix}/`)) return true
  }
  return false
}

const hasConcurrencyCue = (c: string): boolean =>
  c.includes("useQuery") ||
  c.includes("useInfiniteQuery") ||
  c.includes("useSuspenseQuery") ||
  c.includes("useMutation") ||
  c.includes("useSWR") ||
  c.includes("createPortal") ||
  c.includes("attachShadow") ||
  c.includes("onBlur") ||
  c.includes("onComposition") ||
  c.includes("useSearchParams") ||
  c.includes("indexedDB") ||
  c.includes("skipWaiting") ||
  c.includes("AbortController") ||
  c.includes("BroadcastChannel") ||
  c.includes("flushSync") ||
  /\bfetch\s*\(/.test(c)

const hasSystemsCue = (c: string, rel: string): boolean => {
  const cues = matchSystemsCues(c, rel)
  return cues.css || cues.resource || cues.financial || cues.schema
}

const JANK_HIGH_FREQ_EVENT_RE = /addEventListener\s*\(\s*["'`](?:scroll|wheel|touchstart|touchmove|mousemove|pointermove|resize)["'`]/
const JANK_CSS_ANIM_RE = /\b(?:transition|animation)\s*[:=]/

const hasJankCue = (c: string): boolean =>
  c.includes("getBoundingClientRect") ||
  c.includes("offsetWidth") ||
  c.includes("offsetHeight") ||
  c.includes("clientWidth") ||
  c.includes("scrollTop") ||
  c.includes("getComputedStyle") ||
  c.includes("requestAnimationFrame") ||
  c.includes("useLayoutEffect") ||
  c.includes("will-change") ||
  c.includes("@keyframes") ||
  c.includes(".animate(") ||
  JANK_CSS_ANIM_RE.test(c) ||
  JANK_HIGH_FREQ_EVENT_RE.test(c)

const SECURITY_SERVER_CACHE_RE = /["']use server["']|["']use cache["']|\bunstable_cache\b|\bgetServerSideProps\b/

const SECURITY_CUE_RE =
  /\b(?:logout|logOut|signOut|switchOrg|switchOrganization|switchTenant|changeTenant|changeOrg|setSession|clearSession|resetSession|handleLogout|handleSignOut|tenant|oauth|code_verifier|response_type|postMessage|clientDataJSON|authenticatorData|verifyAuthenticationResponse|verifyRegistrationResponse|isAdmin|hasRole|hasPermission|requireAdmin|requireRole|requireAuth|checkRole|getServerSession|AdminGuard|AdminOnly|RoleGuard|RequireAdmin|RequireRole|RequireAuth|AuthGuard|PermissionGate|permissions)\b|\brole\s*(?:===|!==|==|!=)\s*["'](?:admin|owner|moderator|staff)["']/

const hasSecurityCue = (c: string, projectHasServerOrCache: boolean): boolean =>
  c.includes("use server") ||
  c.includes("use cache") ||
  c.includes("revalidateTag") ||
  c.includes("unstable_cache") ||
  (projectHasServerOrCache && c.includes("use client")) ||
  SECURITY_CUE_RE.test(c) ||
  c.includes("navigator.credentials") ||
  c.includes("window.opener") ||
  c.includes("getServerSideProps") ||
  c.includes("localStorage") ||
  c.includes("sessionStorage") ||
  c.includes("<iframe")

const readStr = (obj: unknown, key: string): string | undefined => {
  if (typeof obj !== "object" || obj === null) return undefined
  const v = (obj as Record<string, unknown>)[key]
  return typeof v === "string" ? v : undefined
}

const readNum = (obj: unknown, key: string): number | undefined => {
  if (typeof obj !== "object" || obj === null) return undefined
  const v = (obj as Record<string, unknown>)[key]
  return typeof v === "number" ? v : undefined
}

const readSev = (obj: unknown): "error" | "warning" | "inconclusive" => {
  const s = readStr(obj, "severity")
  return s === "warning" || s === "warn" ? "warning" : s === "inconclusive" ? "inconclusive" : "error"
}

/** Run Screenproof's 5 deep multi-file formal verification suites with shared ASTs and keyword pre-filters. */
export const runDeepAudit = async (opts: DeepAuditOptions): Promise<FormalAuditResult> => {
  const { project, onlyFiles, enabledRuleIds, signal, concurrency } = opts
  const findings: ReceiptFinding[] = []
  const proved: ReceiptClaim[] = []
  const trustBoundary: TrustBoundaryItem[] = []
  const coveredRuleIds = new Set<string>()
  const useSmt = opts.skipSmt !== true
  const isAborted = (): boolean => signal?.aborted === true
  if (!useSmt || isAborted()) return { findings, proved, trustBoundary, coveredRuleIds }
  const ts = await loadTypeScript()
  if (ts === undefined || isAborted()) return { findings, proved, trustBoundary, coveredRuleIds }

  const poolOpts = { ...(signal !== undefined ? { signal } : {}), ...(concurrency !== undefined ? { concurrency } : {}) }
  const codeFiles: { path: string; code: string }[] = []
  const tsxFiles: { path: string; code: string }[] = []
  const cssFiles: { path: string; code: string }[] = []
  const astCache = opts.astCache ?? new Map<string, import("typescript").SourceFile>()
  const getAst = (rel: string, code: string): import("typescript").SourceFile => getCachedAst(ts, astCache, rel, code)

  for (const rel of project.files) {
    if (isCssRel(rel)) {
      const code = project.readFile(rel)
      if (code !== undefined) cssFiles.push({ path: rel, code })
      continue
    }
    if (!isCodeRel(rel)) continue
    const code = project.readFile(rel)
    if (code === undefined) continue
    codeFiles.push({ path: rel, code })
    if (isTsxRel(rel)) tsxFiles.push({ path: rel, code })
  }

  const seenTrustSurfaces = new Set<string>()
  const addTrust = (items: readonly TrustBoundaryItem[]): void => {
    for (const item of items) {
      if (seenTrustSurfaces.has(item.surface)) continue
      seenTrustSurfaces.add(item.surface)
      trustBoundary.push(item)
    }
  }
  const normalizeLoc = (rawLoc: string | undefined, fallbackFile: string, fallbackLine = 1): string => {
    if (rawLoc !== undefined && /^.+:\d+$/.test(rawLoc)) return rawLoc
    if (rawLoc !== undefined && rawLoc.includes(".")) return `${rawLoc}:${fallbackLine}`
    return `${fallbackFile}:${fallbackLine}`
  }

  const sharedDeepOpts = {
    ...(opts.timeoutMs !== undefined ? { timeoutMs: opts.timeoutMs } : {}),
    astCache,
    ...(opts.cache !== undefined ? { cache: opts.cache } : {}),
    ...(signal !== undefined ? { signal } : {}),
  }
  const tasks: Promise<void>[] = []

  // 1. Registered deep-phase framework plugins (built-in: React 18/19 + all 5 React Dafny kernels)
  tasks.push(
    (async () => {
      const fwCtx: InternalFrameworkVerifyContext = {
        project,
        codeFiles,
        tsxFiles,
        allProjectPaths: project.files,
        ...(enabledRuleIds !== undefined ? { enabledRuleIds } : {}),
        ...(onlyFiles !== undefined ? { onlyFiles } : {}),
        skipSmt: !useSmt,
        ...(opts.timeoutMs !== undefined ? { timeoutMs: opts.timeoutMs } : {}),
        astCache,
        ...(opts.cache !== undefined ? { cache: opts.cache } : {}),
        ...(signal !== undefined ? { signal } : {}),
        ...(opts.reactTreeGroup !== undefined ? { reactTreeGroup: opts.reactTreeGroup } : {}),
      }
      const fwOut = await runFrameworkPlugins(fwCtx, "deep")
      findings.push(...fwOut.findings)
      proved.push(...fwOut.proved)
      for (const id of fwOut.coveredRuleIds) coveredRuleIds.add(id)
      addTrust(fwOut.trustBoundary)
    })()
  )

  // 2. Hyperproperty security (whole-app tenant purge, RSC, OAuth/WebAuthn, permission/XS-Leak)
  const projectHasServerOrCache = isDeepSuiteEnabled(enabledRuleIds, "deep/security") && codeFiles.some((f) => SECURITY_SERVER_CACHE_RE.test(f.code))
  const securityFiles = isDeepSuiteEnabled(enabledRuleIds, "deep/security") ? codeFiles.filter((f) => hasSecurityCue(f.code, projectHasServerOrCache)) : []
  if (securityFiles.length > 0) {
    tasks.push(
      (async () => {
        const rep = await verifySecurityDeep(securityFiles, sharedDeepOpts)
        const fallbackFile = securityFiles[0]?.path ?? "unknown.ts"
        for (const f of rep.findings) {
          const rawLoc = readStr(f, "location")
          const fFile = readStr(f, "file")
          const fLine = readNum(f, "line") ?? 1
          const loc = normalizeLoc(rawLoc, fFile ?? fallbackFile, fLine)
          const fileOnly = loc.slice(0, loc.lastIndexOf(":"))
          if (!inScope(fileOnly, onlyFiles)) continue
          const msg = readStr(f, "message") ?? ""
          const witness = readStr(f, "counterexample") ?? readStr(f, "witness")
          findings.push({
            severity: readSev(f),
            code: `deep/security/${f.code}`,
            location: loc,
            message: msg,
            level: readStr(f, "level") === "smt-proved" ? "smt-proved" : rep.proofLevel,
            ...(witness !== undefined ? { counterexample: witness } : {}),
          })
        }
        proved.push(...rep.proved)
        addTrust(rep.trustBoundary)
      })()
    )
  }

  // 3. Concurrency, query-cache, event-loop, promise graph, multi-tab SW/IDB
  const concurrencyFiles = isDeepSuiteEnabled(enabledRuleIds, "deep/concurrency") ? codeFiles.filter((f) => inScope(f.path, onlyFiles) && hasConcurrencyCue(f.code)) : []
  if (concurrencyFiles.length > 0) {
    tasks.push(
      (async () => {
        const reports = await runPool(
          concurrencyFiles,
          async (f) => ({
            path: f.path,
            rep: await verifyConcurrencyDeep(f.code, {
              fileName: f.path,
              sourceFile: getAst(f.path, f.code),
              useSmt,
              ...(opts.timeoutMs !== undefined ? { smtTimeoutMs: opts.timeoutMs } : {}),
              astCache,
              ...(opts.cache !== undefined ? { cache: opts.cache } : {}),
              ...(signal !== undefined ? { signal } : {}),
            }),
          }),
          poolOpts
        )
        for (const { path, rep } of reports) {
          for (const d of rep.findings) {
            const witness = readStr(d, "witness")
            findings.push({
              severity: readSev(d),
              code: `deep/concurrency/${d.code}`,
              location: `${path}:${d.line}`,
              message: d.message,
              level: d.level,
              ...(witness !== undefined ? { counterexample: witness } : {}),
            })
          }
          proved.push(...rep.proved)
          addTrust(rep.trustBoundary)
        }
      })()
    )
  }

  // 4. Symbolic CSS, browser resource typestate, financial/CRDT/undo BMC, schema refinement
  const systemsFiles = isDeepSuiteEnabled(enabledRuleIds, "deep/systems") ? codeFiles.filter((f) => inScope(f.path, onlyFiles) && hasSystemsCue(f.code, f.path)) : []
  if (systemsFiles.length > 0) {
    tasks.push(
      (async () => {
        const reports = await runPool(
          systemsFiles,
          async (f) => ({ file: f, rep: await verifySystemsDeep({ source: f.code, fileName: f.path, sourceFile: getAst(f.path, f.code), ...sharedDeepOpts }) }),
          poolOpts
        )
        const ranSystems = new Set<string>()
        const pendingSkipped: TrustBoundaryItem[] = []
        for (const { file: f, rep } of reports) {
          for (const d of rep.findings) {
            const cx = readStr(d, "counterexample") ?? readStr(d, "witness")
            findings.push({
              severity: readSev(d),
              code: `deep/systems/${d.code}`,
              location: `${f.path}:${readNum(d, "line") ?? 1}`,
              message: readStr(d, "message") ?? "",
              level: rep.proofLevel,
              ...(cx !== undefined ? { counterexample: cx } : {}),
            })
          }
          const cues = matchSystemsCues(f.code, f.path)
          if (cues.css) ranSystems.add("symbolic-css")
          if (cues.resource) ranSystems.add("resource-typestate")
          if (cues.financial) ranSystems.add("financial-bmc")
          if (cues.schema) ranSystems.add("schema-refinement")
          const relevantSystems: { readonly name: string; readonly relevant: boolean; readonly level: import("../receipt").ProofLevel }[] = [
            { name: "symbolic-css", relevant: cues.css, level: rep.reports.symbolicCss.proofLevel },
            { name: "resource-typestate", relevant: cues.resource, level: rep.reports.resourceTypestate.proofLevel },
            { name: "financial-bmc", relevant: cues.financial && rep.reports.financialBmc.checked === true, level: rep.reports.financialBmc.proofLevel },
            { name: "schema-refinement", relevant: cues.schema, level: rep.reports.schemaRefinement.proofLevel },
          ]
          for (const s of relevantSystems) {
            if (s.relevant && rep.proved.includes(s.name)) {
              proved.push({ subject: f.path, property: s.name, level: s.level, detail: `${s.name} check passed` })
            }
          }
          for (const item of rep.trustBoundary) {
            if (item.reason.startsWith("Skipped (")) pendingSkipped.push(item)
            else addTrust([item])
          }
        }
        addTrust(pendingSkipped.filter((item) => !ranSystems.has(item.surface)))
      })()
    )
  }

  // 5. Formal browser jank (layout-thrash CFG, compositor lattice, frame-budget QF_LRA)
  const jankCodeFiles = isDeepSuiteEnabled(enabledRuleIds, "deep/jank") ? codeFiles.filter((f) => inScope(f.path, onlyFiles) && hasJankCue(f.code)) : []
  const jankCssFiles = isDeepSuiteEnabled(enabledRuleIds, "deep/jank") ? cssFiles.filter((f) => inScope(f.path, onlyFiles) && hasJankCue(f.code)) : []
  if (jankCodeFiles.length > 0 || jankCssFiles.length > 0) {
    tasks.push(
      (async () => {
        const jankItems = [...jankCodeFiles.map((f) => ({ path: f.path, code: f.code, isCss: false })), ...jankCssFiles.map((f) => ({ path: f.path, code: f.code, isCss: true }))]
        const reports = await runPool(
          jankItems,
          async (item) => ({
            path: item.path,
            rep: await verifyJankDeep(item.code, item.path, item.isCss ? sharedDeepOpts : { sourceFile: getAst(item.path, item.code), ...sharedDeepOpts }),
          }),
          poolOpts
        )
        for (const { path, rep } of reports) {
          for (const d of rep.findings) {
            findings.push({
              severity: readSev(d),
              code: `deep/jank/${d.code}`,
              location: `${path}:${readNum(d, "line") ?? 1}`,
              message: d.message,
              level: d.level,
            })
          }
          proved.push(...rep.proved)
          addTrust(rep.trustBoundary)
        }
      })()
    )
  }

  const settled = await Promise.allSettled(tasks)
  let aborted = isAborted()
  for (const outcome of settled) {
    if (outcome.status === "fulfilled") continue
    if (outcome.reason instanceof PoolAbortedError || isAborted()) aborted = true
    else throw outcome.reason
  }
  if (aborted) {
    addTrust([
      {
        surface: "deep-audit",
        reason: "Deep audit aborted by caller signal; returning partial results.",
        mitigation: "Re-run with a larger --max-duration or without cancelling.",
      },
    ])
  }
  return { findings, proved, trustBoundary, coveredRuleIds }
}
