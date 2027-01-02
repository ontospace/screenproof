// Whole-snapshot cross-run analysis cache for screenproof check with content-addressed keys and atomic disk writes.
import { metadataPaths } from "./ts-dataflow/workspace-config"
import { configCandidates } from "./ts-dataflow/project-paths"
import { createHash, randomBytes } from "node:crypto"
import { existsSync, mkdirSync, readFileSync, renameSync, readdirSync, writeFileSync } from "node:fs"
import { dirname, join, resolve } from "node:path"
import { fileURLToPath } from "node:url"
import { threadId } from "node:worker_threads"
import type { ProjectCapabilities, ProjectMode, ScreenproofConfig } from "../kernel/types"
import type { ReceiptClaim, ReceiptFinding, TrustBoundaryItem } from "../receipt"
import type { Statechart } from "../statechart/types"
import { resolveDefaultVcCacheDir } from "./cache"

/** Monotonic schema version for serialized whole-snapshot analysis cache entries. */
export const ANALYSIS_CACHE_SCHEMA_VERSION = 3

// Development builds load separate files, while published entry points are
// bundled. Both include the verifier and shipped kernels in their identity.
const computeAnalysisBuildTag = (): string => {
  const here = fileURLToPath(import.meta.url)
  const root = resolve(dirname(here), "../..")
  const dir = here.endsWith(".ts") ? "src" : "dist"
  try {
    const hash = createHash("sha256")
    for (const sub of [dir, "specs"]) {
      const files = readdirSync(join(root, sub), { recursive: true, encoding: "utf8" })
        .filter((f) => (sub === "specs" ? f.endsWith(".dfy") : f.endsWith(dir === "src" ? ".ts" : ".mjs")))
        .sort()
      if (!files.length) throw new Error("Unknown build layout")
      for (const rel of files)
        hash
          .update(sub + "/" + rel)
          .update("\0")
          .update(readFileSync(join(root, sub, rel)))
          .update("\0")
    }
    return hash.digest("hex")
  } catch {
    // Unknown bundler layout cannot be reused by another process.
    return randomBytes(32).toString("hex")
  }
}
let buildTag: string | undefined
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
  readonly timeoutMs?: number
  readonly seeds?: number
  readonly checkMutations?: boolean
  readonly readFile?: (path: string) => string | undefined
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

const hashFileRef = (hash: ReturnType<typeof createHash>, label: string, absPath: string, read?: AnalysisCacheKeyInput["readFile"]): void => {
  hash.update(label).update("\0")
  try {
    const content = read ? read(label) : readFileSync(absPath)
    if (content !== undefined) {
      hash.update(createHash("sha256").update(content).digest("hex")).update("\0")
      return
    }
  } catch {
    // An absent or unreadable input must not share a successful cache key.
  }
  hash.update(randomBytes(32))
}

/** Resolve the disk directory used to store whole-snapshot analysis cache entries. */
export const resolveAnalysisCacheDir = (rootDir: string, explicitCacheDir?: string): string => {
  const base = explicitCacheDir !== undefined ? resolve(explicitCacheDir) : resolveDefaultVcCacheDir(rootDir)
  return join(base, "analysis")
}

/** Compute a deterministic SHA-256 key covering version, config, profile, scope, specs, and file contents. */
export const computeAnalysisCacheKey = (input: AnalysisCacheKeyInput): string => {
  const hash = createHash("sha256")
  hash.update(`analysis-v${ANALYSIS_CACHE_SCHEMA_VERSION}\0`)
  hash.update((buildTag ??= computeAnalysisBuildTag())).update("\0")
  hash.update(input.packageVersion).update("\0")
  hash.update(resolve(input.rootDir)).update("\0")
  hash.update(input.profile).update("\0")
  hash.update(input.entry ?? "").update("\0")
  if (input.entry !== undefined) hashFileRef(hash, input.entry, resolve(input.rootDir, input.entry))
  hash.update(String(input.runs ?? "")).update("\0")
  hash.update(String(input.seed ?? "")).update("\0")
  hash.update(input.twice ? "1" : "0").update("\0")
  hash.update(String(input.maxFiles ?? "")).update("\0")
  hash.update(String(input.maxDuration ?? "")).update("\0")
  hash.update(input.solverVersionTag ?? "").update("\0")
  hash.update(stableStringify([input.timeoutMs ?? null, input.seeds ?? null, input.checkMutations ?? false])).update("\0")
  hash.update(stableStringify(input.config)).update("\0")
  hash.update(stableStringify(input.features)).update("\0")
  hash.update(input.onlyFiles === undefined ? "<all>" : [...input.onlyFiles].sort().join("\n")).update("\0")
  hash.update(input.chart === undefined ? "<none>" : stableStringify(input.chart)).update("\0")

  const sortedMachines = [...input.machines].sort()
  hash.update(`machines:${sortedMachines.length}\0`)
  for (const m of sortedMachines) {
    hashFileRef(hash, m, resolve(input.rootDir, m))
  }

  const sortedFiles = [...input.files].sort()
  hash.update(`files:${sortedFiles.length}\0`)
  for (const rel of sortedFiles) {
    hashFileRef(hash, rel, resolve(input.rootDir, rel), input.readFile)
  }

  // Resolving a local import depends on the closest tsconfig. Include
  // absent nearer configurations so creating one invalidates old receipts.
  const searched = new Map<string, boolean>()
  for (const rel of sortedFiles) {
    for (const path of configCandidates(rel)) {
      if (!searched.has(path)) {
        const absolute = resolve(input.rootDir, path)
        const text = input.readFile ? input.readFile(path) : existsSync(absolute) ? readFileSync(absolute, "utf8") : undefined
        searched.set(path, text !== undefined)
        hash.update(JSON.stringify([path, text ?? null])).update("\0")
      }
      if (searched.get(path)) break
    }
  }
  // A package boundary can appear nearer to an importer without changing
  // any code file. The key covers metadata even when the scan lists only TS.
  for (const key of metadataPaths(sortedFiles)) {
    const absolute = resolve(input.rootDir, key)
    const text = input.readFile ? input.readFile(key) : existsSync(absolute) ? readFileSync(absolute, "utf8") : undefined
    hash.update(JSON.stringify([key, text ?? null])).update("\0")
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

const contentHash = (key: string, payload: unknown) => createHash("sha256").update(key).update("\0").update(JSON.stringify(payload)).digest("hex")
const complete = (entry: Pick<AnalysisCacheEntry, "findings" | "proved" | "runnerInconclusive" | "trustBoundary">): boolean =>
  !entry.runnerInconclusive &&
  !entry.findings.some((f) => f.severity === "inconclusive" || f.code.startsWith("cap/")) &&
  !entry.proved.some((p) => p.level === "unverified" || p.level === "oracle-checked") &&
  !entry.trustBoundary.some((t) => /timed out|cancelled|unavailable|^fuzz:/i.test(t.surface + " " + t.reason))

/** Load a cached analysis snapshot if present and structurally valid. */
export const readAnalysisCache = (cacheDir: string, key: string): AnalysisCacheEntry | undefined => {
  const filePath = join(cacheDir, `${key}.json`)
  if (!existsSync(filePath)) return undefined
  try {
    const parsed: unknown = JSON.parse(readFileSync(filePath, "utf8"))
    if (typeof parsed !== "object" || !parsed || !("payload" in parsed) || !("digest" in parsed)) return undefined
    if (!isValidAnalysisEntry(parsed.payload) || !complete(parsed.payload)) return undefined
    return contentHash(key, parsed.payload) === parsed.digest ? parsed.payload : undefined
  } catch {
    return undefined
  }
}

/** Persist a completed analysis snapshot atomically to disk. */
export const writeAnalysisCache = (cacheDir: string, key: string, entry: Omit<AnalysisCacheEntry, "version" | "cachedAtMs">): void => {
  try {
    if (!complete(entry)) return
    mkdirSync(cacheDir, { recursive: true })
    const target = join(cacheDir, `${key}.json`)
    const nonce = randomBytes(4).toString("hex")
    const tmp = join(cacheDir, `.${key}.${process.pid}.${threadId}.${Date.now()}.${nonce}.tmp`)
    const payload: AnalysisCacheEntry = { version: ANALYSIS_CACHE_SCHEMA_VERSION, ...entry, cachedAtMs: Date.now() }
    writeFileSync(tmp, JSON.stringify({ payload, digest: contentHash(key, payload) }), { mode: 0o600, encoding: "utf8" })
    renameSync(tmp, target)
  } catch {
    // Non-fatal cache write failure must not break verification output.
  }
}
