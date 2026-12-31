// lemmascript-exempt(io-adapter): Wires all 5 deep formal verification suites (react-tree, concurrency, security, systems, jank) into screenproof check with lazy shared ASTs, rule filtering, and bounded pool execution.
import type { ProjectSnapshot } from "../kernel/types"
import type { ReceiptClaim, ReceiptFinding, TrustBoundaryItem } from "../receipt"
import { getCachedAst, isCodeRel, isTsxRel, loadTypeScript, type SharedAstCache } from "./ast-utils"
import type { VcCache } from "./cache"
import { verifyConcurrencyDeep } from "./deep/concurrency/index"
import { verifyJankDeep } from "./deep/jank/index"
import { verifyReactTreeDeep } from "./deep/react-tree/index"
import { verifySecurityDeep } from "./deep/security/index"
import { verifySystemsDeep } from "./deep/systems/index"
import type { FormalAuditResult } from "./formal-verifiers"
import { runPool } from "./pool"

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
}

const isCssRel = (f: string): boolean => /\.css$/i.test(f)

const inScope = (rel: string, onlyFiles: ReadonlySet<string> | undefined): boolean => onlyFiles === undefined || onlyFiles.has(rel)

const isDeepSuiteEnabled = (enabledRuleIds: ReadonlySet<string> | undefined, prefix: string): boolean => {
  if (enabledRuleIds === undefined) return true
  if (enabledRuleIds.has(prefix) || enabledRuleIds.has(`${prefix}/*`)) return true
  for (const id of enabledRuleIds) {
    if (id.startsWith(`${prefix}/`)) return true
  }
  return false
}

const REACT_TREE_CUE_RE =
  /\b(?:useState|useEffect|useLayoutEffect|useOptimistic|startTransition|useTransition|useDeferredValue|useActionState|useSyncExternalStore|useReducer|useImperativeHandle|useRef|ErrorBoundary|componentDidCatch|flushSync|createContext)\b|<Activity\b|\.Provider\b|\bmemo\s*\(|["']use client["']|["']use server["']/

const hasReactTreeCue = (c: string): boolean => REACT_TREE_CUE_RE.test(c)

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
  c.includes("flushSync")

const OVERFLOW_SIZE_CUE_RE = /(?:w-\[|h-\[|max-w-|min-w-|width\s*:|height\s*:|calc\(|clamp\(|nowrap|whitespace-nowrap)/
const FINANCIAL_CORE_CUE_RE = /\b(?:price|subtotal|discount|coupon|currency|checkout|cents|taxAmount|feeAmount|toFixed|calculateTotal|idempotencyKey|Idempotency-Key)\b/i
const FINANCIAL_TOTAL_CTX_RE = /(?:\$|price|subtotal|discount|coupon|tax|fee|amount|currency|cents|checkout|pay|charge|invoice|toFixed|Math\.max|\*\s*0?\.\d)/i
const FINANCIAL_ROUND_CTX_RE = /\b(?:price|total|subtotal|amount|discount|coupon|tax|fee|currency|cents|cost|balance|charge)\b/i

const hasSystemsCue = (c: string): boolean =>
  c.includes("createObjectURL") ||
  c.includes("ResizeObserver") ||
  c.includes("IntersectionObserver") ||
  c.includes("MutationObserver") ||
  c.includes("getUserMedia") ||
  c.includes("createBuffer") ||
  c.includes("AudioContext") ||
  c.includes("SharedArrayBuffer") ||
  c.includes("Atomics.") ||
  c.includes("structuredClone") ||
  c.includes("postMessage") ||
  c.includes("will-change") ||
  c.includes("z-index") ||
  c.includes("z-[") ||
  (c.includes("overflow-hidden") && OVERFLOW_SIZE_CUE_RE.test(c)) ||
  c.includes("overflow:") ||
  c.includes("position: fixed") ||
  c.includes("z.object") ||
  FINANCIAL_CORE_CUE_RE.test(c) ||
  (/\btotal\b/i.test(c) && FINANCIAL_TOTAL_CTX_RE.test(c)) ||
  (/\bamount\b/i.test(c) && FINANCIAL_TOTAL_CTX_RE.test(c)) ||
  (c.includes("Math.round") && FINANCIAL_ROUND_CTX_RE.test(c))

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

  const timeoutMs = opts.timeoutMs ?? 4000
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
    timeoutMs,
    astCache,
    ...(opts.cache !== undefined ? { cache: opts.cache } : {}),
    ...(signal !== undefined ? { signal } : {}),
  }
  const tasks: Promise<void>[] = []

  // 1. Inter-component React tree & concurrent rendering (lazy ASTs only when suite has cues)
  if (isDeepSuiteEnabled(enabledRuleIds, "deep/react") && tsxFiles.some((f) => hasReactTreeCue(f.code))) {
    tasks.push(
      (async () => {
        const parsedTsx = tsxFiles.filter((f) => hasReactTreeCue(f.code)).map((f) => ({ path: f.path, code: f.code, sourceFile: getAst(f.path, f.code) }))
        const rep = await verifyReactTreeDeep(parsedTsx, sharedDeepOpts)
        for (const f of rep.findings) {
          if (!inScope(f.file, onlyFiles)) continue
          findings.push({
            severity: f.severity,
            code: `deep/react/${f.code}`,
            location: `${f.file}:${f.line}`,
            message: f.message,
            level: f.level,
            ...(f.counterexample !== undefined ? { counterexample: f.counterexample } : {}),
          })
        }
        proved.push(...rep.proved)
        addTrust(rep.trustBoundary)
      })()
    )
  }

  // 2. Hyperproperty security (whole-app tenant purge, RSC, OAuth/WebAuthn, permission/XS-Leak)
  const projectHasServerOrCache = isDeepSuiteEnabled(enabledRuleIds, "deep/security") && codeFiles.some((f) => SECURITY_SERVER_CACHE_RE.test(f.code))
  const securityFiles = isDeepSuiteEnabled(enabledRuleIds, "deep/security") ? codeFiles.filter((f) => hasSecurityCue(f.code, projectHasServerOrCache)) : []
  if (securityFiles.length > 0) {
    tasks.push(
      (async () => {
        const parsedSec = securityFiles.map((f) => ({ path: f.path, code: f.code, sourceFile: getAst(f.path, f.code) }))
        const rep = await verifySecurityDeep(parsedSec, sharedDeepOpts)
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
              smtTimeoutMs: timeoutMs,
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
  const systemsFiles = isDeepSuiteEnabled(enabledRuleIds, "deep/systems") ? codeFiles.filter((f) => inScope(f.path, onlyFiles) && hasSystemsCue(f.code)) : []
  if (systemsFiles.length > 0) {
    tasks.push(
      (async () => {
        const reports = await runPool(
          systemsFiles,
          async (f) => ({ file: f, rep: await verifySystemsDeep({ source: f.code, fileName: f.path, sourceFile: getAst(f.path, f.code), ...sharedDeepOpts }) }),
          poolOpts
        )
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
          const relevantSystems: { readonly name: string; readonly relevant: boolean; readonly level: import("../receipt").ProofLevel }[] = [
            {
              name: "symbolic-css",
              relevant: /\b(?:z-index|z-\[|overflow-hidden|overflow:|position:\s*fixed|will-change)\b/.test(f.code),
              level: rep.reports.symbolicCss.proofLevel,
            },
            {
              name: "resource-typestate",
              relevant:
                /\b(?:createObjectURL|ResizeObserver|IntersectionObserver|MutationObserver|getUserMedia|createBuffer|AudioContext|SharedArrayBuffer|Atomics\.|structuredClone|postMessage)\b/.test(
                  f.code
                ),
              level: rep.reports.resourceTypestate.proofLevel,
            },
            {
              name: "financial-bmc",
              relevant: /\b(?:price|total|subtotal|amount|discount|currency|toFixed|Math\.round)\b/.test(f.code),
              level: rep.reports.financialBmc.proofLevel,
            },
            { name: "schema-refinement", relevant: /\bz\.object\b/.test(f.code), level: rep.reports.schemaRefinement.proofLevel },
          ]
          for (const s of relevantSystems) {
            if (s.relevant && rep.proved.includes(s.name)) {
              proved.push({ subject: f.path, property: s.name, level: s.level, detail: `${s.name} check passed` })
            }
          }
          addTrust(rep.trustBoundary)
        }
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

  await Promise.all(tasks)
  return { findings, proved, trustBoundary, coveredRuleIds }
}
