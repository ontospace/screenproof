// Whole-snapshot cross-run analysis cache for screenproof check with fast stat-based keys and atomic disk writes.
import { createHash, randomBytes } from "node:crypto"
import { existsSync, mkdirSync, readFileSync, renameSync, statSync, writeFileSync } from "node:fs"
import { join, resolve } from "node:path"
import { fileURLToPath } from "node:url"
import { threadId } from "node:worker_threads"
import type { ProjectCapabilities, ProjectMode, ScreenproofConfig } from "../kernel/types"
import type { ReceiptClaim, ReceiptFinding, TrustBoundaryItem } from "../receipt"
import type { Statechart } from "../statechart/types"
import { resolveDefaultVcCacheDir } from "./cache"

/** Monotonic schema version for serialized whole-snapshot analysis cache entries. */
export const ANALYSIS_CACHE_SCHEMA_VERSION = 2

const computeAnalysisBuildTag = (): string => {
  try {
    const st = statSync(fileURLToPath(import.meta.url))
    return `${st.size}:${Math.trunc(st.mtimeMs)}`
  } catch {
    return "dev"
  }
}

const ANALYSIS_BUILD_TAG = computeAnalysisBuildTag()

/** Cached snapshot payload produced by `screenproof check` before CLI filtering, baselines, and output. */
export interface AnalysisCacheEntry {
  readonly version: typeof ANALYSIS_CACHE_SCHEMA_VERSION
  readonly findings: readonly ReceiptFinding[]
  readonly proved: readonly ReceiptClaim[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
  readonly runnerInconclusive: boolean
  readonly cachedAtMs: number
}

/** Inputs that determine whether a cached `screenproof check` snapshot is valid for reuse. */
export interface AnalysisCacheKeyInput {
  readonly packageVersion: string
  readonly rootDir: string
  readonly config: ScreenproofConfig
  readonly profile: string
  readonly entry?: string
  readonly runs?: number
  readonly seed?: number
  readonly twice?: boolean
  readonly maxFiles?: number
  readonly maxDuration?: number
  readonly solverVersionTag?: string
  readonly features: {
    readonly frameworks: readonly string[]
    readonly capabilities: ProjectCapabilities
    readonly isLibrary?: boolean
    readonly mode?: ProjectMode
  }
  readonly onlyFiles?: ReadonlySet<string>
  readonly chart?: Statechart
  readonly machines: readonly string[]
  readonly files: readonly string[]
}

const stableStringify = (value: unknown): string => {
  if (value === null || typeof value !== "object") return JSON.stringify(value)
  if (Array.isArray(value)) return `[${value.map((item) => stableStringify(item)).join(",")}]`
  const entries = Object.entries(value as Record<string, unknown>)
    .filter(([, v]) => v !== undefined)
    .sort(([a], [b]) => (a < b ? -1 : a > b ? 1 : 0))
  return `{${entries.map(([k, v]) => `${JSON.stringify(k)}:${stableStringify(v)}`).join(",")}}`
}

const hashFileRef = (hash: ReturnType<typeof createHash>, label: string, absPath: string, nowMs: number): void => {
  hash.update(label).update("\0")
  try {
    const st = statSync(absPath, { throwIfNoEntry: false })
    if (!st || !st.isFile()) {
      hash.update("missing\0")
      return
    }
    hash
      .update(String(st.size))
      .update("\0")
      .update(String(Math.trunc(st.mtimeMs)))
      .update("\0")
      .update(String(Math.trunc(st.ctimeMs)))
      .update("\0")
      .update(String(st.ino))
      .update("\0")
    // Hash bytes for recently touched files to defeat coarse-mtime or same-ms edits without slowing warm runs.
    if (Math.abs(nowMs - st.mtimeMs) < 5000 || Math.abs(nowMs - st.ctimeMs) < 5000) {
      hash.update(readFileSync(absPath)).update("\0")
    }
  } catch {
    hash.update("err\0")
  }
}

/** Resolve the disk directory used to store whole-snapshot analysis cache entries. */
export const resolveAnalysisCacheDir = (rootDir: string, explicitCacheDir?: string): string => {
  const base = explicitCacheDir !== undefined ? resolve(explicitCacheDir) : resolveDefaultVcCacheDir(rootDir)
  return join(base, "analysis")
}

/** Compute a deterministic SHA-256 key covering version, config, profile, scope, specs, and file contents. */
export const computeAnalysisCacheKey = (input: AnalysisCacheKeyInput): string => {
  const hash = createHash("sha256")
  const nowMs = Date.now()
  hash.update(`analysis-v${ANALYSIS_CACHE_SCHEMA_VERSION}\0`)
  hash.update(ANALYSIS_BUILD_TAG).update("\0")
  hash.update(input.packageVersion).update("\0")
  hash.update(resolve(input.rootDir)).update("\0")
  hash.update(input.profile).update("\0")
  hash.update(input.entry ?? "").update("\0")
  if (input.entry !== undefined) hashFileRef(hash, input.entry, resolve(input.rootDir, input.entry), nowMs)
  hash.update(String(input.runs ?? "")).update("\0")
  hash.update(String(input.seed ?? "")).update("\0")
  hash.update(input.twice ? "1" : "0").update("\0")
  hash.update(String(input.maxFiles ?? "")).update("\0")
  hash.update(String(input.maxDuration ?? "")).update("\0")
  hash.update(input.solverVersionTag ?? "").update("\0")
  hash.update(stableStringify(input.config)).update("\0")
  hash.update(stableStringify(input.features)).update("\0")
  hash.update(input.onlyFiles === undefined ? "<all>" : [...input.onlyFiles].sort().join("\n")).update("\0")
  hash.update(input.chart === undefined ? "<none>" : stableStringify(input.chart)).update("\0")

  const sortedMachines = [...input.machines].sort()
  hash.update(`machines:${sortedMachines.length}\0`)
  for (const m of sortedMachines) {
    hashFileRef(hash, m, resolve(input.rootDir, m), nowMs)
  }

  const sortedFiles = [...input.files].sort()
  hash.update(`files:${sortedFiles.length}\0`)
  for (const rel of sortedFiles) {
    hashFileRef(hash, rel, resolve(input.rootDir, rel), nowMs)
  }

  return hash.digest("hex")
}

const isValidAnalysisEntry = (raw: unknown): raw is AnalysisCacheEntry => {
  if (typeof raw !== "object" || raw === null) return false
  const rec = raw as Record<string, unknown>
  return (
    rec.version === ANALYSIS_CACHE_SCHEMA_VERSION &&
    Array.isArray(rec.findings) &&
    Array.isArray(rec.proved) &&
    Array.isArray(rec.trustBoundary) &&
    typeof rec.runnerInconclusive === "boolean" &&
    typeof rec.cachedAtMs === "number" &&
    Number.isFinite(rec.cachedAtMs)
  )
}

/** Load a cached analysis snapshot if present and structurally valid. */
export const readAnalysisCache = (cacheDir: string, key: string): AnalysisCacheEntry | undefined => {
  const filePath = join(cacheDir, `${key}.json`)
  if (!existsSync(filePath)) return undefined
  try {
    const parsed: unknown = JSON.parse(readFileSync(filePath, "utf8"))
    return isValidAnalysisEntry(parsed) ? parsed : undefined
  } catch {
    return undefined
  }
}

/** Persist a completed analysis snapshot atomically to disk. */
export const writeAnalysisCache = (cacheDir: string, key: string, entry: Omit<AnalysisCacheEntry, "version" | "cachedAtMs">): void => {
  try {
    mkdirSync(cacheDir, { recursive: true })
    const target = join(cacheDir, `${key}.json`)
    const nonce = randomBytes(4).toString("hex")
    const tmp = join(cacheDir, `.${key}.${process.pid}.${threadId}.${Date.now()}.${nonce}.tmp`)
    const payload: AnalysisCacheEntry = { version: ANALYSIS_CACHE_SCHEMA_VERSION, ...entry, cachedAtMs: Date.now() }
    writeFileSync(tmp, JSON.stringify(payload), "utf8")
    renameSync(tmp, target)
  } catch {
    // Non-fatal cache write failure must not break verification output.
  }
}
