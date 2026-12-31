// lemmascript-exempt(io-adapter): Wires all 5 deep formal verification suites (react-tree, concurrency, security, systems, jank) into screenproof check with shared ASTs and fast prechecks.
import type { ProjectSnapshot } from "../kernel/types"
import type { ReceiptClaim, ReceiptFinding, TrustBoundaryItem } from "../receipt"
import { verifyConcurrencyDeep } from "./deep/concurrency/index"
import { verifyJankDeep } from "./deep/jank/index"
import { verifyReactTreeDeep } from "./deep/react-tree/index"
import { verifySecurityDeep } from "./deep/security/index"
import { verifySystemsDeep } from "./deep/systems/index"
import type { FormalAuditResult } from "./formal-verifiers"
import { loadTypeScript } from "./hir"

export interface DeepAuditOptions {
  readonly project: ProjectSnapshot
  readonly skipSmt?: boolean
  readonly onlyFiles?: ReadonlySet<string>
  readonly timeoutMs?: number
  readonly astCache?: Map<string, import("typescript").SourceFile>
}

const isCodeRel = (f: string): boolean => /\.(?:ts|tsx|mts|cts|js|jsx|mjs|cjs)$/.test(f) && !/\.(?:test|spec)\.[cm]?[jt]sx?$/.test(f)
const isTsxRel = (f: string): boolean => /\.(?:tsx|jsx)$/.test(f) && !/\.(?:test|spec)\.[jt]sx$/.test(f)
const isCssRel = (f: string): boolean => /\.css$/i.test(f)

const inScope = (rel: string, onlyFiles: ReadonlySet<string> | undefined): boolean => onlyFiles === undefined || onlyFiles.has(rel)

const hasConcurrencyCue = (c: string): boolean =>
  c.includes("useQuery") ||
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
  c.includes("BroadcastChannel")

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
  c.includes("z-[") ||
  c.includes("randomUUID") ||
  c.includes("z.object")

const hasJankCue = (c: string): boolean =>
  c.includes("getBoundingClientRect") ||
  c.includes("offsetWidth") ||
  c.includes("offsetHeight") ||
  c.includes("clientWidth") ||
  c.includes("scrollTop") ||
  c.includes("getComputedStyle") ||
  c.includes("requestAnimationFrame") ||
  c.includes("will-change") ||
  c.includes("@keyframes") ||
  c.includes("addEventListener(")

const hasSecurityCue = (c: string): boolean =>
  c.includes("use server") ||
  c.includes("use client") ||
  c.includes("use cache") ||
  c.includes("revalidateTag") ||
  c.includes("unstable_cache") ||
  c.includes("logout") ||
  c.includes("signOut") ||
  c.includes("switchOrg") ||
  c.includes("switchTenant") ||
  c.includes("oauth") ||
  c.includes("code_verifier") ||
  c.includes("navigator.credentials") ||
  c.includes("window.opener") ||
  c.includes("getServerSideProps") ||
  c.includes("AdminGuard")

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
  const { project, onlyFiles } = opts
  const findings: ReceiptFinding[] = []
  const proved: ReceiptClaim[] = []
  const trustBoundary: TrustBoundaryItem[] = []
  const coveredRuleIds = new Set<string>()
  const ts = await loadTypeScript()
  if (ts === undefined) return { findings, proved, trustBoundary, coveredRuleIds }

  const timeoutMs = opts.timeoutMs ?? 4000
  const useSmt = opts.skipSmt !== true
  if (!useSmt) return { findings, proved, trustBoundary, coveredRuleIds }
  const codeFiles: { path: string; code: string; sourceFile: import("typescript").SourceFile }[] = []
  const tsxFiles: { path: string; code: string; sourceFile: import("typescript").SourceFile }[] = []
  const cssFiles: { path: string; code: string }[] = []
  const astCache = opts.astCache ?? new Map<string, import("typescript").SourceFile>()

  const getAst = (rel: string, code: string): import("typescript").SourceFile => {
    const hit = astCache.get(rel)
    if (hit !== undefined) return hit
    const kind = rel.endsWith(".tsx") || rel.endsWith(".jsx") ? ts.ScriptKind.TSX : ts.ScriptKind.TS
    const sf = ts.createSourceFile(rel, code, ts.ScriptTarget.ES2024, true, kind)
    astCache.set(rel, sf)
    return sf
  }

  for (const rel of project.files) {
    if (isCssRel(rel)) {
      const code = project.readFile(rel)
      if (code !== undefined) cssFiles.push({ path: rel, code })
      continue
    }
    if (!isCodeRel(rel)) continue
    const code = project.readFile(rel)
    if (code === undefined) continue
    const sourceFile = getAst(rel, code)
    const entry = { path: rel, code, sourceFile }
    codeFiles.push(entry)
    if (isTsxRel(rel)) tsxFiles.push(entry)
  }

  const tasks: Promise<void>[] = []

  // 1. Inter-component React tree & concurrent rendering
  if (
    tsxFiles.length > 0 &&
    tsxFiles.some(
      (f) =>
        f.code.includes("useState") || f.code.includes("useEffect") || f.code.includes("useLayoutEffect") || f.code.includes("useOptimistic") || f.code.includes("startTransition")
    )
  ) {
    tasks.push(
      (async () => {
        const rep = await verifyReactTreeDeep(tsxFiles, { timeoutMs })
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
        trustBoundary.push(...rep.trustBoundary)
      })()
    )
  }

  // 2. Hyperproperty security (whole-app tenant purge, RSC, OAuth/WebAuthn, permission/XS-Leak)
  if (codeFiles.some((f) => hasSecurityCue(f.code))) {
    tasks.push(
      (async () => {
        const rep = await verifySecurityDeep(codeFiles, { timeoutMs })
        for (const f of rep.findings) {
          const loc = readStr(f, "location") ?? `${readStr(f, "file") ?? "app"}:${readNum(f, "line") ?? 1}`
          const fileOnly = loc.split(":")[0] ?? ""
          if (!inScope(fileOnly, onlyFiles)) continue
          const msg = readStr(f, "message") ?? ""
          const witness = readStr(f, "counterexample") ?? readStr(f, "witness")
          findings.push({
            severity: readSev(f),
            code: `deep/security/${f.code}`,
            location: loc,
            message: msg,
            level: rep.proofLevel,
            ...(witness !== undefined ? { counterexample: witness } : {}),
          })
        }
        proved.push(...rep.proved)
        trustBoundary.push(...rep.trustBoundary)
      })()
    )
  }

  // 3. Concurrency, query-cache, event-loop, promise graph, multi-tab SW/IDB
  tasks.push(
    (async () => {
      for (const f of codeFiles) {
        if (!inScope(f.path, onlyFiles) || !hasConcurrencyCue(f.code)) continue
        const rep = await verifyConcurrencyDeep(f.code, { fileName: f.path, sourceFile: f.sourceFile, useSmt, smtTimeoutMs: timeoutMs })
        for (const d of rep.findings) {
          const witness = readStr(d, "witness")
          findings.push({
            severity: readSev(d),
            code: `deep/concurrency/${d.code}`,
            location: `${f.path}:${d.line}`,
            message: d.message,
            level: d.level,
            ...(witness !== undefined ? { counterexample: witness } : {}),
          })
        }
        proved.push(...rep.proved)
      }
    })()
  )

  // 4. Symbolic CSS, browser resource typestate, financial/CRDT/undo BMC, schema refinement
  tasks.push(
    (async () => {
      for (const f of codeFiles) {
        if (!inScope(f.path, onlyFiles) || !hasSystemsCue(f.code)) continue
        const rep = await verifySystemsDeep({ source: f.code, fileName: f.path, sourceFile: f.sourceFile, timeoutMs })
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
      }
    })()
  )

  // 5. Formal browser jank (layout-thrash CFG, compositor lattice, frame-budget QF_LRA)
  tasks.push(
    (async () => {
      for (const f of codeFiles) {
        if (!inScope(f.path, onlyFiles) || !hasJankCue(f.code)) continue
        const rep = await verifyJankDeep(f.code, f.path, { sourceFile: f.sourceFile, timeoutMs })
        for (const d of rep.findings) {
          findings.push({
            severity: readSev(d),
            code: `deep/jank/${d.code}`,
            location: `${f.path}:${readNum(d, "line") ?? 1}`,
            message: d.message,
            level: d.level,
          })
        }
        proved.push(...rep.proved)
      }
      for (const css of cssFiles) {
        if (!inScope(css.path, onlyFiles) || !hasJankCue(css.code)) continue
        const rep = await verifyJankDeep(css.code, css.path, { timeoutMs })
        for (const d of rep.findings) {
          findings.push({
            severity: readSev(d),
            code: `deep/jank/${d.code}`,
            location: `${css.path}:${readNum(d, "line") ?? 1}`,
            message: d.message,
            level: d.level,
          })
        }
      }
    })()
  )

  await Promise.all(tasks)
  return { findings, proved, trustBoundary, coveredRuleIds }
}
