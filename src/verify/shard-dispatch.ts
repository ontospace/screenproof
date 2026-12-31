// lemmascript-exempt(io-adapter): Multi-core worker_threads dispatcher with byte-balanced sharding, AbortSignal termination, and deterministic merging.
import { existsSync } from "node:fs"
import { cpus } from "node:os"
import { fileURLToPath } from "node:url"
import { isMainThread, Worker } from "node:worker_threads"
import type { ProjectSnapshot } from "../kernel/types"
import type { ReceiptClaim, ReceiptFinding, TrustBoundaryItem } from "../receipt"
import { isCodeRel, isTsxRel } from "./ast-utils"
import type { ShardWorkerInput, ShardWorkerOutput } from "./shard-worker"

const MIN_CODE_FILES_FOR_SHARDS = 60

export interface ShardDispatchOptions {
  readonly rootDir: string
  readonly project: ProjectSnapshot
  readonly enabledRuleIds: ReadonlySet<string>
  readonly deepEnabledRuleIds: ReadonlySet<string>
  readonly skipSmt: boolean
  readonly onlyFiles?: ReadonlySet<string>
  readonly cacheDir?: string
  readonly timeoutMs?: number
  readonly signal?: AbortSignal
}

export interface ShardDispatchResult {
  readonly findings: readonly ReceiptFinding[]
  readonly proved: readonly ReceiptClaim[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
  readonly coveredRuleIds: ReadonlySet<string>
  readonly jsxFilesScanned: number
  readonly jsxOk: boolean
}

const AGGREGATE_FORMAL_SUBJECTS = new Set([
  "react/lost-updates",
  "react/async-unmount-race",
  "react/strict-mode-idempotency",
  "react/effect-termination",
  "react/ref-purity",
  "react/sync-external-store-stability",
  "react/provider-key-composition",
  "core/proto-clobber",
  "core/sanitizer-safety",
  "core/hydration-proof",
  "core/signal-proof",
])

const resolveWorkerUrl = (): URL | undefined => {
  const mjsUrl = new URL("./shard-worker.mjs", import.meta.url)
  try {
    if (existsSync(fileURLToPath(mjsUrl))) return mjsUrl
  } catch {
    // Ignore non-file URLs.
  }
  const tsUrl = new URL("./shard-worker.ts", import.meta.url)
  try {
    if (existsSync(fileURLToPath(tsUrl))) return tsUrl
  } catch {
    // Ignore non-file URLs.
  }
  return undefined
}

/** Return true when multi-core worker sharding should run for this scan. */
export const shouldUseParallelShards = (files: readonly string[], isSingleFile: boolean, aborted: boolean): boolean => {
  if (isSingleFile || aborted || !isMainThread) return false
  if (process.env.SCREENPROOF_SHARDS === "0") return false
  if (resolveWorkerUrl() === undefined) return false
  if (cpus().length < 2) return false
  let codeCount = 0
  for (const rel of files) {
    if (isCodeRel(rel)) codeCount += 1
    if (codeCount >= MIN_CODE_FILES_FOR_SHARDS) return true
  }
  return false
}

const binPackFiles = (files: readonly string[], shardCount: number): string[][] => {
  const count = Math.max(1, shardCount)
  const buckets: string[][] = Array.from({ length: count }, () => [])
  const sorted = [...files].sort((a, b) => (a < b ? -1 : a > b ? 1 : 0))
  for (let i = 0; i < sorted.length; i += 1) {
    buckets[i % count]!.push(sorted[i]!)
  }
  return buckets.filter((b) => b.length > 0)
}

const DEEP_REACT_TS_CUE_RE =
  /\b(?:createContext|useContext|useState|useReducer|useEffect|useLayoutEffect|useRef|useSyncExternalStore|useMemo|useCallback|useTransition|useDeferredValue|useOptimistic|Provider|Store)\b/

const runWorker = (workerUrl: URL, input: ShardWorkerInput, signal: AbortSignal | undefined, activeWorkers: Set<Worker>): Promise<ShardWorkerOutput> =>
  new Promise((resolvePromise, rejectPromise) => {
    if (signal?.aborted) {
      resolvePromise({ kind: input.kind, findings: [], proved: [], trustBoundary: [], coveredRuleIds: [], jsxFilesScanned: 0, jsxOk: true })
      return
    }
    let settled = false
    const worker = new Worker(workerUrl, { workerData: input })
    activeWorkers.add(worker)

    const cleanup = (): void => {
      activeWorkers.delete(worker)
      signal?.removeEventListener("abort", onAbort)
    }
    const finishOk = (msg: ShardWorkerOutput): void => {
      if (settled) return
      settled = true
      cleanup()
      if (msg.error !== undefined) rejectPromise(new Error(`Shard worker (${input.kind}) failed: ${msg.error}`))
      else resolvePromise(msg)
    }
    const finishErr = (err: unknown): void => {
      if (settled) return
      settled = true
      cleanup()
      rejectPromise(err)
    }
    const onAbort = (): void => {
      if (settled) return
      settled = true
      cleanup()
      void worker.terminate()
      resolvePromise({ kind: input.kind, findings: [], proved: [], trustBoundary: [], coveredRuleIds: [], jsxFilesScanned: 0, jsxOk: true })
    }

    signal?.addEventListener("abort", onAbort, { once: true })
    worker.once("message", finishOk)
    worker.once("error", finishErr)
    worker.once("exit", (code) => {
      if (!settled) {
        if (code === 0) finishOk({ kind: input.kind, findings: [], proved: [], trustBoundary: [], coveredRuleIds: [], jsxFilesScanned: 0, jsxOk: true })
        else finishErr(new Error(`Shard worker (${input.kind}) exited with code ${code}`))
      }
    })
  })

const parseFileCountFromProperty = (prop: string): number => {
  const m = /\((\d+)\s+file\(s\)\)/.exec(prop)
  return m?.[1] !== undefined ? Number(m[1]) : 0
}

const mergeOutputs = (outputs: readonly ShardWorkerOutput[], shardCount: number): ShardDispatchResult => {
  const findings: ReceiptFinding[] = []
  const directProved: ReceiptClaim[] = []
  const trustBoundary: TrustBoundaryItem[] = []
  const seenSurfaces = new Set<string>()
  const coveredRuleIds = new Set<string>()
  let jsxFilesScanned = 0
  let jsxOk = true

  const findingsByCode = new Set<string>()
  const aggProvedStats = new Map<string, { count: number; files: number; template: ReceiptClaim }>()
  const aggCoveredCount = new Map<string, number>()

  for (const out of outputs) {
    jsxFilesScanned += out.jsxFilesScanned
    if (!out.jsxOk) jsxOk = false
    for (const f of out.findings) {
      findings.push(f)
      findingsByCode.add(f.code)
    }
    for (const c of out.coveredRuleIds) {
      coveredRuleIds.add(c)
      if (out.kind === "shard" && AGGREGATE_FORMAL_SUBJECTS.has(c)) {
        aggCoveredCount.set(c, (aggCoveredCount.get(c) ?? 0) + 1)
      }
    }
    for (const tb of out.trustBoundary) {
      if (seenSurfaces.has(tb.surface)) continue
      seenSurfaces.add(tb.surface)
      trustBoundary.push(tb)
    }
    for (const p of out.proved) {
      if (out.kind === "shard" && AGGREGATE_FORMAL_SUBJECTS.has(p.subject)) {
        const prev = aggProvedStats.get(p.subject)
        const files = parseFileCountFromProperty(p.property)
        if (prev === undefined) aggProvedStats.set(p.subject, { count: 1, files, template: p })
        else aggProvedStats.set(p.subject, { count: prev.count + 1, files: prev.files + files, template: prev.template })
      } else {
        directProved.push(p)
      }
    }
  }

  const proved: ReceiptClaim[] = []
  for (const [subj, stat] of aggProvedStats) {
    const coveredShards = aggCoveredCount.get(subj) ?? 0
    if (findingsByCode.has(subj) || stat.count < coveredShards || shardCount === 0) continue
    proved.push({
      ...stat.template,
      property: stat.template.property.replace(/\(\d+\s+file\(s\)\)/, `(${stat.files} file(s))`),
    })
  }
  proved.push(...directProved)
  return { findings, proved, trustBoundary, coveredRuleIds, jsxFilesScanned, jsxOk }
}

/** Dispatch per-file checks plus dedicated `deep/react` and `deep/security` suites across worker threads. */
export const runShardedCheck = async (opts: ShardDispatchOptions): Promise<ShardDispatchResult | undefined> => {
  const workerUrl = resolveWorkerUrl()
  if (workerUrl === undefined || !isMainThread) return undefined

  const envShards = process.env.SCREENPROOF_SHARDS !== undefined ? Number(process.env.SCREENPROOF_SHARDS) : Number.NaN
  const totalWorkers = Number.isInteger(envShards) && envShards >= 1 ? Math.min(envShards, 12) : Math.min(Math.max(2, cpus().length - 1), 8)
  const singleShard = envShards === 1
  const codeFiles = opts.project.files.filter((rel) => isCodeRel(rel))
  const cssFiles = opts.project.files.filter((rel) => /\.css$/i.test(rel))
  const deepReactFiles = codeFiles.filter((rel) => {
    if (isTsxRel(rel)) return true
    if (/(?:^|\/)(?:hooks?|context|stores?|providers?)\//i.test(rel)) return true
    const src = opts.project.readFile(rel)
    return src !== undefined && DEEP_REACT_TS_CUE_RE.test(src)
  })
  const useDeepReact = !singleShard && !opts.skipSmt && opts.deepEnabledRuleIds.has("deep/react") && deepReactFiles.length > 0
  const useDeepSecurity = !singleShard && !opts.skipSmt && opts.deepEnabledRuleIds.has("deep/security") && codeFiles.length > 0
  const dedicatedCount = (useDeepReact ? 1 : 0) + (useDeepSecurity ? 1 : 0)
  const shardWorkerCount = singleShard ? 1 : Math.max(2, totalWorkers - dedicatedCount)
  const shardDeepRules = singleShard ? [...opts.deepEnabledRuleIds] : [...opts.deepEnabledRuleIds].filter((r) => r !== "deep/react" && r !== "deep/security")

  // Keep CSS files in shard 0 so deep/jank CSS checks run once across the project.
  const buckets = binPackFiles(codeFiles, shardWorkerCount)
  if (buckets.length === 0 && cssFiles.length > 0) buckets.push([])
  if (buckets.length > 0 && cssFiles.length > 0) buckets[0]!.push(...cssFiles)
  const features = {
    hasReact: opts.project.hasReact === true,
    hasExpo: opts.project.hasExpo === true,
    hasEffect: opts.project.hasEffect === true,
    hasExact: opts.project.hasExact === true,
    hasLintPreset: opts.project.hasLintPreset === true,
    ...(opts.project.hasI18nCatalog !== undefined ? { hasI18nCatalog: opts.project.hasI18nCatalog } : {}),
    ...(opts.project.hasSsr !== undefined ? { hasSsr: opts.project.hasSsr } : {}),
    ...(opts.project.hasAiBoundary !== undefined ? { hasAiBoundary: opts.project.hasAiBoundary } : {}),
  }
  const baseFields = {
    rootDir: opts.rootDir,
    features,
    enabledRuleIds: [...opts.enabledRuleIds],
    skipSmt: opts.skipSmt,
    ...(opts.onlyFiles !== undefined ? { onlyFiles: [...opts.onlyFiles] } : {}),
    ...(opts.cacheDir !== undefined ? { cacheDir: opts.cacheDir } : {}),
    ...(opts.timeoutMs !== undefined ? { timeoutMs: opts.timeoutMs } : {}),
  }

  const jobs: ShardWorkerInput[] = buckets.map((bucket) => ({
    kind: "shard" as const,
    files: bucket,
    deepEnabledRuleIds: shardDeepRules,
    ...baseFields,
  }))
  if (useDeepReact) {
    jobs.push({ kind: "deep-react", files: deepReactFiles, deepEnabledRuleIds: ["deep/react"], ...baseFields })
  }
  if (useDeepSecurity) {
    jobs.push({ kind: "deep-security", files: codeFiles, deepEnabledRuleIds: ["deep/security"], ...baseFields })
  }

  const activeWorkers = new Set<Worker>()
  try {
    const outputs = await Promise.all(jobs.map((job) => runWorker(workerUrl, job, opts.signal, activeWorkers)))
    return mergeOutputs(outputs, buckets.length)
  } catch {
    for (const w of activeWorkers) void w.terminate()
    return undefined
  }
}
