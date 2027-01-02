// Concrete witness replay validators for SSRF URL and path traversal SMT counterexamples.
import path from "node:path"
import { URL } from "node:url"
import type { WeakStringGuard } from "./guards-smt"

const hasCtrlOrSpace = (s: string): boolean => {
  for (let i = 0; i < s.length; i++) {
    const code = s.charCodeAt(i)
    if (code <= 0x20 || code === 0x7f) return true
  }
  return false
}
const URL_HOST_IN_LIT_RE = /^https?:\/\/([^/?#@:\s]+)(?:[/?#:]|$)/i
const BARE_HOST_RE = /^[a-z0-9](?:[a-z0-9-]{0,61}[a-z0-9])?(?:\.[a-z0-9](?:[a-z0-9-]{0,61}[a-z0-9])?)+$/i

/** Test whether a concrete candidate string satisfies every weak string guard. */
export const satisfiesWeakGuards = (candidate: string, guards: readonly WeakStringGuard[]): boolean => {
  for (const g of guards) {
    if (g.kind === "startsWith" && !candidate.startsWith(g.value)) return false
    if (g.kind === "endsWith" && !candidate.endsWith(g.value)) return false
    if (g.kind === "includes" && !candidate.includes(g.value)) return false
    if (g.kind === "notIncludes" && candidate.includes(g.value)) return false
  }
  return true
}

const hostFromLiteral = (lit: string): string | undefined => {
  const urlMatch = URL_HOST_IN_LIT_RE.exec(lit)
  if (urlMatch?.[1] !== undefined && urlMatch[1].length > 0) return urlMatch[1].toLowerCase()
  const trimmed = lit.replace(/^\.+/, "")
  return BARE_HOST_RE.test(trimmed) ? trimmed.toLowerCase() : undefined
}

/** Extract all lowercase trusted hostnames referenced by SSRF weak string guards. */
export const extractTrustedHosts = (guards: readonly WeakStringGuard[]): readonly string[] => {
  const hosts = new Set<string>()
  for (const g of guards) {
    if (g.kind === "notIncludes") continue
    const host = hostFromLiteral(g.value)
    if (host !== undefined) hosts.add(host)
  }
  return [...hosts]
}

/** Extract the intended trusted origin for a leading `startsWith("http(s)://host...")` guard. */
export const extractTrustedOrigins = (guards: readonly WeakStringGuard[]): readonly string[] => {
  const origins = new Set<string>()
  for (const g of guards) {
    if (g.kind !== "startsWith") continue
    const m = /^(https?:)\/\/([^/?#@:\s]+)(?::(\d{1,5}))?(?:[/?#]|$)/i.exec(g.value)
    if (m?.[1] === undefined || m[2] === undefined) continue
    try {
      origins.add(new URL(`${m[1]}//${m[2]}${m[3] !== undefined ? `:${m[3]}` : ""}`).origin)
    } catch {
      // Ignore malformed literal prefixes; host check still applies.
    }
  }
  return [...origins]
}

const isNonDegenerateHost = (hostname: string): boolean => {
  if (hostname === "localhost") return true
  if (hostname.startsWith("[") && hostname.endsWith("]")) return hostname.length > 2 && /^[0-9a-f:.]+$/i.test(hostname.slice(1, -1))
  if (hostname.includes(":")) return true
  if (!hostname.includes(".") || hostname.startsWith(".") || hostname.endsWith(".") || hostname.includes("..")) return false
  return hostname.split(".").every((label) => label.length > 0 && /^[a-z0-9](?:[a-z0-9-]{0,61}[a-z0-9])?$/i.test(label))
}

/** Replay a candidate SSRF URL witness against weak guards and RFC 3986 / WHATWG URL parsing. */
export const validateSsrfWitness = (witness: string, guards: readonly WeakStringGuard[]): boolean => {
  if (witness.length === 0 || hasCtrlOrSpace(witness)) return false
  if (!satisfiesWeakGuards(witness, guards)) return false
  let parsed: URL
  try {
    parsed = new URL(witness)
  } catch {
    return false
  }
  if (parsed.protocol !== "http:" && parsed.protocol !== "https:") return false
  const hostname = parsed.hostname.toLowerCase()
  if (hostname.length === 0 || !isNonDegenerateHost(hostname)) return false
  for (const trusted of extractTrustedHosts(guards)) {
    if (hostname === trusted) return false
  }
  for (const origin of extractTrustedOrigins(guards)) {
    if (parsed.origin === origin) return false
  }
  return true
}

const normalizeBase = (baseDir: string): string => {
  const norm = path.posix.normalize(baseDir)
  return norm.length > 1 && norm.endsWith("/") ? norm.slice(0, -1) : norm
}

/** Replay a candidate path traversal witness against guards, normalization, and base-dir escape invariants. */
export const validatePathWitness = (witness: string, baseDir: string, guards: readonly WeakStringGuard[], isNormalized: boolean): boolean => {
  if (witness.length === 0 || hasCtrlOrSpace(witness)) return false
  if (!satisfiesWeakGuards(witness, guards)) return false
  const normBase = normalizeBase(baseDir)
  if (normBase.startsWith("/") && !witness.startsWith("/")) return false
  if (isNormalized) {
    if (path.posix.normalize(witness) !== witness) return false
    if (witness.length > 1 && witness.endsWith("/")) return false
    if (witness === normBase || witness.startsWith(`${normBase}/`)) return false
    if (normBase.startsWith("/")) {
      const rel = path.posix.relative(normBase, witness)
      if (path.posix.resolve(normBase, rel) !== witness) return false
      if (path.posix.join(normBase, rel) !== witness) return false
    }
    return true
  }
  const resolved = path.posix.resolve(normBase, witness)
  return resolved !== normBase && !resolved.startsWith(`${normBase}/`)
}

/** Replay a dynamic-base path witness: `targetPath = base + "/" + name` passes `startsWith(base + "/")` yet escapes `intendedBase`. */
export const validateDynamicBaseWitness = (base: string, name: string, intendedBase: string | undefined): boolean => {
  if (base.length === 0 || name.length === 0 || hasCtrlOrSpace(base) || hasCtrlOrSpace(name)) return false
  if (!base.startsWith("/") || name.includes("/")) return false
  const target = `${base}/${name}`
  if (!target.startsWith(`${base}/`)) return false
  if (path.posix.normalize(target) !== target) return false
  if (intendedBase === undefined) return true
  const normDef = normalizeBase(intendedBase)
  const resolved = path.posix.resolve(normDef, target)
  return resolved !== normDef && !resolved.startsWith(`${normDef}/`)
}
