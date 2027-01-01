// Content-addressed VC cache with optional disk persistence using Node fs/crypto.
import { createHash, randomBytes } from "node:crypto"
import { existsSync, mkdirSync, readFileSync, renameSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join, resolve } from "node:path"
import { threadId } from "node:worker_threads"

/** Cache key fields uniquely identifying a solver verification query. */
export interface VcCacheKey {
  readonly solverVersionTag: string
  readonly logic: string
  readonly timeoutMs: number
  readonly seed: number
  readonly queryDigest: string
  readonly rlimit?: number
  readonly skipVacuityCheck?: boolean
}

/** Valid Bayleaf member outcome strings persisted in the VC cache. */
export type VcCacheMemberOutcomeValue = "Correct" | "Errors" | "TimedOut" | "OutOfResource" | "Inconclusive"

/** Cached per-member outcome returned by Bayleaf verification. */
export interface VcCacheMember {
  readonly name: string
  readonly kind: string
  readonly outcome: VcCacheMemberOutcomeValue
  readonly counterexample?: string
}

/** Stored outcome for a single cached verification condition. */
export interface VcCacheEntry {
  readonly status: "unsat" | "sat" | "verified" | "proved" | "unknown" | "timeout"
  readonly model?: string
  readonly counterexample?: string
  readonly reason?: string
  readonly assertionCount?: number
  readonly backend?: string
  readonly members?: readonly VcCacheMember[]
  readonly cachedAtMs: number
}

/** Options controlling `createVcCache`. */
export interface VcCacheOptions {
  readonly diskDir?: string
  /** Target repo root used to derive an out-of-repo default disk cache directory when `diskDir` is omitted. */
  readonly repoRoot?: string
  readonly maxMemoryEntries?: number
  readonly cacheTimeoutResults?: boolean
}

/** Resolve the default out-of-repo VC cache directory under `$XDG_CACHE_HOME/screenproof/<hash>` or `os.tmpdir()/screenproof-cache/<hash>`. */
export const resolveDefaultVcCacheDir = (repoRoot: string): string => {
  const hash = createHash("sha256").update(resolve(repoRoot)).digest("hex").slice(0, 16)
  const xdg = process.env.XDG_CACHE_HOME
  if (xdg !== undefined && xdg.trim().length > 0) return join(xdg, "screenproof", hash)
  return join(tmpdir(), "screenproof-cache", hash)
}

/** Content-addressed VC cache interface. */
export interface VcCache {
  readonly get: (key: VcCacheKey) => VcCacheEntry | undefined
  readonly set: (key: VcCacheKey, entry: Omit<VcCacheEntry, "cachedAtMs">) => VcCacheEntry
  readonly has: (key: VcCacheKey) => boolean
  readonly clearMemory: () => void
  readonly size: () => number
  readonly keyHash: (key: VcCacheKey) => string
}

const isValidCacheStatus = (status: string): boolean => {
  //@ ensures \result == (status == "unsat" || status == "sat" || status == "verified" || status == "proved" || status == "unknown" || status == "timeout")
  return status === "unsat" || status === "sat" || status === "verified" || status === "proved" || status === "unknown" || status === "timeout"
}

const isValidMemberOutcome = (outcome: string): boolean => {
  //@ ensures \result == (outcome == "Correct" || outcome == "Errors" || outcome == "TimedOut" || outcome == "OutOfResource" || outcome == "Inconclusive")
  return outcome === "Correct" || outcome === "Errors" || outcome === "TimedOut" || outcome === "OutOfResource" || outcome === "Inconclusive"
}

const shouldCacheEntry = (status: string, cacheTimeouts: boolean): boolean => {
  //@ ensures \result == (status != "unknown" && (status != "timeout" || cacheTimeouts))
  return status !== "unknown" && (status !== "timeout" || cacheTimeouts)
}

const shouldEvictOldest = (size: number, maxMemory: number): boolean => {
  //@ ensures \result == (size > maxMemory)
  return size > maxMemory
}

const normalizeMaxMemoryEntries = (raw: number): number => {
  //@ ensures \result >= 1
  //@ ensures raw >= 1 ==> \result == raw
  //@ ensures !(raw >= 1) ==> \result == 1
  return raw >= 1 ? raw : 1
}

const skipVacuityTag = (skip: boolean): string => {
  //@ ensures skip ==> \result == "1"
  //@ ensures !skip ==> \result == "0"
  return skip ? "1" : "0"
}

const isValidCacheMember = (raw: unknown): raw is VcCacheMember => {
  if (typeof raw !== "object" || raw === null) return false
  const rec = raw as Record<string, unknown>
  if (typeof rec.name !== "string") return false
  if (typeof rec.kind !== "string") return false
  if (typeof rec.outcome !== "string" || !isValidMemberOutcome(rec.outcome)) return false
  if (rec.counterexample !== undefined && typeof rec.counterexample !== "string") return false
  return true
}

/** Monotonic schema version included in every VC cache key to invalidate stale serialized entries. */
// Retire earlier results obtained with unrestricted cross-sort boxing.
export const VC_CACHE_SCHEMA_VERSION = 4

/** Compute a deterministic SHA-256 hex digest over all VC cache key fields. */
export const computeVcCacheKey = (key: VcCacheKey): string => {
  const hash = createHash("sha256")
  hash.update(`vc-v${VC_CACHE_SCHEMA_VERSION}`).update("\0")
  hash.update(key.solverVersionTag).update("\0")
  hash.update(key.logic).update("\0")
  hash.update(String(key.timeoutMs)).update("\0")
  hash.update(String(key.seed)).update("\0")
  hash.update(String(key.rlimit ?? 0)).update("\0")
  hash.update(skipVacuityTag(key.skipVacuityCheck === true)).update("\0")
  hash.update(key.queryDigest)
  return hash.digest("hex")
}

const isValidCacheEntry = (raw: unknown): raw is VcCacheEntry => {
  if (typeof raw !== "object" || raw === null) return false
  const rec = raw as Record<string, unknown>
  if (typeof rec.status !== "string" || !isValidCacheStatus(rec.status)) return false
  if (typeof rec.cachedAtMs !== "number" || !Number.isFinite(rec.cachedAtMs)) return false
  if (rec.model !== undefined && typeof rec.model !== "string") return false
  if (rec.counterexample !== undefined && typeof rec.counterexample !== "string") return false
  if (rec.reason !== undefined && typeof rec.reason !== "string") return false
  if (rec.assertionCount !== undefined && (typeof rec.assertionCount !== "number" || !Number.isSafeInteger(rec.assertionCount) || rec.assertionCount < 0)) return false
  if (rec.backend !== undefined && typeof rec.backend !== "string") return false
  if (rec.members !== undefined && (!Array.isArray(rec.members) || !rec.members.every(isValidCacheMember))) return false
  return true
}

const freezeEntry = (entry: VcCacheEntry): VcCacheEntry =>
  Object.freeze({ ...entry, ...(entry.members ? { members: Object.freeze(entry.members.map((member) => Object.freeze({ ...member }))) } : {}) })

const readDiskEntry = (diskDir: string, id: string): VcCacheEntry | undefined => {
  const filePath = join(diskDir, `${id}.json`)
  if (!existsSync(filePath)) return undefined
  try {
    const parsed: unknown = JSON.parse(readFileSync(filePath, "utf8"))
    if (typeof parsed !== "object" || parsed === null || !("id" in parsed) || parsed.id !== id || !("entry" in parsed) || !isValidCacheEntry(parsed.entry)) return undefined
    return freezeEntry(parsed.entry)
  } catch {
    return undefined
  }
}

const writeDiskEntry = (diskDir: string, id: string, entry: VcCacheEntry): void => {
  mkdirSync(diskDir, { recursive: true })
  const target = join(diskDir, `${id}.json`)
  const nonce = randomBytes(4).toString("hex")
  const tmp = join(diskDir, `.${id}.${process.pid}.${threadId}.${Date.now()}.${nonce}.tmp`)
  writeFileSync(tmp, JSON.stringify({ id, entry }), "utf8")
  renameSync(tmp, target)
}

/**
 * Create a content-addressed VC cache backed by an in-memory LRU map and optional disk directory.
 * Keys strictly include `(solverVersionTag, logic, timeoutMs, seed, rlimit, skipVacuityCheck, queryDigest)`.
 */
export const createVcCache = (opts: VcCacheOptions = {}): VcCache => {
  const diskDir = opts.diskDir ?? (opts.repoRoot !== undefined ? resolveDefaultVcCacheDir(opts.repoRoot) : undefined)
  const maxMemory = normalizeMaxMemoryEntries(opts.maxMemoryEntries ?? 2048)
  const cacheTimeouts = opts.cacheTimeoutResults ?? false
  const memory = new Map<string, VcCacheEntry>()

  const remember = (id: string, entry: VcCacheEntry): void => {
    if (memory.has(id)) memory.delete(id)
    memory.set(id, entry)
    if (shouldEvictOldest(memory.size, maxMemory)) {
      const oldest = memory.keys().next()
      if (!oldest.done) memory.delete(oldest.value)
    }
  }

  const get = (key: VcCacheKey): VcCacheEntry | undefined => {
    const id = computeVcCacheKey(key)
    const mem = memory.get(id)
    if (mem !== undefined) {
      remember(id, mem)
      return mem
    }
    if (diskDir === undefined) return undefined
    const disk = readDiskEntry(diskDir, id)
    if (disk !== undefined) remember(id, disk)
    return disk
  }

  const set = (key: VcCacheKey, raw: Omit<VcCacheEntry, "cachedAtMs">): VcCacheEntry => {
    const entry = freezeEntry({ ...raw, cachedAtMs: Date.now() })
    if (!shouldCacheEntry(entry.status, cacheTimeouts)) return entry
    const id = computeVcCacheKey(key)
    remember(id, entry)
    if (diskDir !== undefined) {
      try {
        writeDiskEntry(diskDir, id, entry)
      } catch {
        // Disk cache write failures are non-fatal; keep the in-memory entry.
      }
    }
    return entry
  }

  return {
    get,
    set,
    has: (key) => get(key) !== undefined,
    clearMemory: () => {
      memory.clear()
    },
    size: () => memory.size,
    keyHash: computeVcCacheKey,
  }
}
