// P21 postMessage origin guard refuter, outbound targetOrigin check, iframe sandbox check, and OAuth/WebAuthn trace verifiers.
import { originLanguage } from "./language"
import type { ProofLevel } from "../../receipt"
import { compileSharedDfas, dfaAccepts, findProductWitness, type LangExpr } from "./dfa"

export { compileSharedDfas, dfaAccepts, findProductWitness, type Dfa, type LangExpr } from "./dfa"

export type OriginGuardSpec =
  | { readonly kind: "exact"; readonly value: string }
  | { readonly kind: "allowlist"; readonly values: readonly string[] }
  | { readonly kind: "includes"; readonly substring: string }
  | { readonly kind: "startsWith"; readonly prefix: string }
  | { readonly kind: "endsWith"; readonly suffix: string }
  | { readonly kind: "regex"; readonly pattern: string }

export interface OriginGuardCheckResult {
  readonly ok: boolean
  readonly status: "proved" | "refuted" | "inconclusive"
  readonly proofLevel: ProofLevel
  readonly witness?: string
  readonly reason?: string
  readonly dfaStates: number
}

const guardToExpr = (guard: OriginGuardSpec): LangExpr => {
  if (guard.kind === "exact") return { kind: "exact", value: guard.value }
  if (guard.kind === "allowlist") return { kind: "union", items: guard.values.map((v) => ({ kind: "exact", value: v })) }
  if (guard.kind === "includes") return { kind: "includes", value: guard.substring }
  if (guard.kind === "startsWith") return { kind: "startsWith", value: guard.prefix }
  if (guard.kind === "endsWith") return { kind: "endsWith", value: guard.suffix }
  return { kind: "regex", pattern: guard.pattern }
}

/** Generate human-readable spoofed origin candidates around common guard mistakes. */
const candidateSpoofOrigins = (guard: OriginGuardSpec): string[] => {
  const candidates: string[] = []
  if (guard.kind === "includes") {
    const clean = guard.substring.replace(/^https?:\/\//, "").replace(/\/.*$/, "")
    candidates.push(`https://${clean}.attacker.test`, `https://attacker.${clean}`, `http://${clean}.attacker.test`)
  } else if (guard.kind === "startsWith") {
    const base = guard.prefix.replace(/\/$/, "")
    candidates.push(`${base}.attacker.test`, `${base}-evil.test`)
  } else if (guard.kind === "endsWith") {
    const clean = guard.suffix.replace(/^https?:\/\//, "")
    candidates.push(`https://attacker-${clean}`, `https://evil${clean}`)
  } else if (guard.kind === "regex") {
    const unescaped = guard.pattern.replace(/^\^/, "").replace(/\$$/, "")
    if (unescaped.includes(".")) {
      const dotReplaced = unescaped.replace(/\./g, "x").replace(/\\/g, "")
      candidates.push(dotReplaced, `https://${dotReplaced}`)
    }
    candidates.push(`https://evil.example.attacker.test`, `https://app.example.attacker.test`)
  }
  return candidates
}

/**
 * Decide whether a `postMessage` origin guard strictly enforces `allowedOrigins`
 * using exact DFA product intersection/complement. Emits a concrete spoofed origin
 * witness whenever an unauthorized origin can pass the guard.
 */
export const checkOriginGuard = (guard: OriginGuardSpec, allowedOrigins: readonly string[] | undefined, opts?: { readonly maxStates?: number }): OriginGuardCheckResult => {
  const maxStates = opts?.maxStates ?? 4096
  const guardExpr = guardToExpr(guard)
  const allowedExpr: LangExpr = { kind: "union", items: (allowedOrigins ?? []).map((value) => ({ kind: "exact", value })) }
  const domainExpr: LangExpr = { kind: "origin" }

  const compiled = compileSharedDfas([guardExpr, domainExpr, allowedExpr], maxStates)
  if (!compiled.ok) {
    return { ok: false, status: "inconclusive", proofLevel: "unverified", reason: compiled.reason, dfaStates: 0 }
  }
  const guardDfa = compiled.dfas[0]
  const domainDfa = compiled.dfas[1]
  const allowedDfa = compiled.dfas[2]
  if (guardDfa === undefined || domainDfa === undefined || allowedDfa === undefined) {
    return { ok: false, status: "inconclusive", proofLevel: "unverified", reason: "internal DFA compilation error", dfaStates: 0 }
  }
  const totalStates = guardDfa.stateCount + domainDfa.stateCount + allowedDfa.stateCount

  const language = originLanguage(guardDfa, domainDfa)
  const unresolved = (reason: string): OriginGuardCheckResult => ({ ok: false, status: "inconclusive", proofLevel: "unverified", reason, dfaStates: totalStates })
  if (language.kind === "inconclusive") return unresolved("The origin product exceeded the state budget.")
  if (language.kind === "empty") return unresolved("The guard accepts no origin in the modeled domain. Check its reachability.")
  if (allowedOrigins === undefined) {
    if (language.kind === "unbounded") return unresolved("The guard admits an unbounded origin language. Configure allowedOrigins to check the application's trust policy.")
    return {
      ok: true,
      status: "proved",
      proofLevel: "static-ir-proved",
      reason: "The guard admits a nonempty finite language of modeled origins. Authorization requires a separate allowlist.",
      dfaStates: totalStates,
    }
  }
  const result = findProductWitness(guardDfa, domainDfa, allowedDfa)
  if (result.empty === "inconclusive") {
    return { ok: false, status: "inconclusive", proofLevel: "unverified", reason: result.reason, dfaStates: totalStates }
  }
  if (result.empty) {
    return { ok: true, status: "proved", proofLevel: "static-ir-proved", dfaStates: totalStates }
  }

  const canonical = (value: string) => value === "null" || (URL.canParse(value) && new URL(value).origin === value)
  let readableWitness = result.witness
  for (const cand of candidateSpoofOrigins(guard)) {
    if (canonical(cand) && dfaAccepts(guardDfa, cand) && dfaAccepts(domainDfa, cand) && !dfaAccepts(allowedDfa, cand)) {
      readableWitness = cand
      break
    }
  }
  if (!canonical(readableWitness)) return unresolved("The product yielded a noncanonical serialization. No concrete origin was confirmed.")
  return {
    ok: false,
    status: "refuted",
    proofLevel: "static-ir-proved",
    witness: readableWitness,
    reason: `Origin guard accepts unauthorized origin "${readableWitness}".`,
    dfaStates: totalStates,
  }
}

export interface OutboundPostMessageCall {
  readonly location: string
  readonly targetOrigin: string
  readonly payloadClassification?: "public" | "internal" | "secret"
  readonly validatedOrigin?: boolean
  readonly isWorker?: boolean
  readonly argCount?: number
}

export interface PostMessageFinding {
  readonly code:
    | "wildcard-target-origin"
    | "unvalidated-target-origin"
    | "iframe-sandbox-escape"
    | "iframe-missing-sandbox"
    | "iframe-top-nav"
    | "oauth-violation"
    | "webauthn-violation"
  readonly severity: "error" | "warn"
  readonly location: string
  readonly message: string
}

export interface PostMessageReport {
  readonly ok: boolean
  readonly proofLevel: ProofLevel
  readonly findings: readonly PostMessageFinding[]
}

const isWorkerTransferArg = (trimmed: string): boolean =>
  (trimmed.startsWith("[") && trimmed.endsWith("]")) || (trimmed.startsWith("{") && trimmed.endsWith("}") && /\btransfer\s*:/.test(trimmed))

/** Verify outbound `window.postMessage` calls never use wildcard `"*"` targetOrigin. */
export const checkOutboundPostMessage = (calls: readonly OutboundPostMessageCall[]): PostMessageReport => {
  const findings: PostMessageFinding[] = []
  for (const call of calls) {
    if (call.isWorker === true) continue
    const trimmed = call.targetOrigin.trim()
    if (isWorkerTransferArg(trimmed)) continue
    if (trimmed.length === 0 && call.argCount === 1 && call.isWorker !== false) continue
    if (trimmed === "*") {
      findings.push({
        code: "wildcard-target-origin",
        severity: "error",
        location: call.location,
        message: `postMessage uses wildcard targetOrigin "*" (${call.payloadClassification ?? "unspecified"} payload).`,
      })
    } else if (call.validatedOrigin === false || trimmed.length === 0) {
      findings.push({
        code: "unvalidated-target-origin",
        severity: "error",
        location: call.location,
        message: `postMessage targetOrigin "${trimmed}" is empty or unvalidated.`,
      })
    }
  }
  return { ok: findings.every((f) => f.severity !== "error"), proofLevel: "static-ir-proved", findings }
}

export interface IframeSpec {
  readonly id: string
  readonly trustedOrigin: boolean
  readonly sandbox?: readonly string[]
}

/** Symbolically verify `iframe` sandbox tokens against sandbox-escape combinations. */
export const checkIframeSandbox = (iframes: readonly IframeSpec[]): PostMessageReport => {
  const findings: PostMessageFinding[] = []
  for (const frame of iframes) {
    if (frame.sandbox === undefined) {
      if (!frame.trustedOrigin) {
        findings.push({
          code: "iframe-missing-sandbox",
          severity: "error",
          location: frame.id,
          message: `Untrusted iframe "${frame.id}" omits the sandbox attribute.`,
        })
      }
      continue
    }
    const tokens = new Set(frame.sandbox.map((t) => t.trim().toLowerCase()))
    if (!frame.trustedOrigin && tokens.has("allow-scripts") && tokens.has("allow-same-origin")) {
      findings.push({
        code: "iframe-sandbox-escape",
        severity: "error",
        location: frame.id,
        message: `Untrusted iframe "${frame.id}" combines allow-scripts and allow-same-origin, enabling sandbox escape.`,
      })
    }
    if (!frame.trustedOrigin && tokens.has("allow-scripts") && tokens.has("allow-top-navigation")) {
      findings.push({
        code: "iframe-top-nav",
        severity: "warn",
        location: frame.id,
        message: `Untrusted iframe "${frame.id}" combines allow-scripts and allow-top-navigation without user activation.`,
      })
    }
  }
  return { ok: findings.every((f) => f.severity !== "error"), proofLevel: "static-ir-proved", findings }
}

export type OAuthTraceEvent =
  | { readonly kind: "authorize"; readonly state: string; readonly codeChallenge?: string; readonly codeChallengeMethod?: "S256" | "plain"; readonly location?: string }
  | { readonly kind: "callback"; readonly state?: string; readonly codeVerifier?: string; readonly location?: string }
  | { readonly kind: "tokenExchange"; readonly codeVerifier?: string; readonly location?: string }

/** Verify client OAuth 2.0 `state` CSRF binding and PKCE `S256` trace invariants. */
export const checkOAuthTrace = (events: readonly OAuthTraceEvent[]): PostMessageReport => {
  const findings: PostMessageFinding[] = []
  const pendingStates = new Map<string, { readonly pkce: boolean; consumed: boolean }>()
  let lastChallenge: string | undefined

  for (let i = 0; i < events.length; i += 1) {
    const ev = events[i]
    if (ev === undefined) continue
    const loc = ev.location ?? `oauth-step-${i}`
    if (ev.kind === "authorize") {
      if (ev.state.trim().length < 16) {
        findings.push({ code: "oauth-violation", severity: "error", location: loc, message: `OAuth state "${ev.state}" is missing or too short (< 16 chars).` })
      }
      if (ev.codeChallenge === undefined || ev.codeChallenge.length === 0) {
        findings.push({ code: "oauth-violation", severity: "error", location: loc, message: "OAuth authorize request omits PKCE code_challenge." })
      } else if (ev.codeChallengeMethod !== "S256") {
        findings.push({ code: "oauth-violation", severity: "error", location: loc, message: `OAuth PKCE method must be "S256", got "${ev.codeChallengeMethod ?? "missing"}".` })
      } else {
        lastChallenge = ev.codeChallenge
      }
      pendingStates.set(ev.state, { pkce: ev.codeChallengeMethod === "S256" && ev.codeChallenge !== undefined, consumed: false })
    } else if (ev.kind === "callback") {
      if (ev.state === undefined || ev.state.length === 0) {
        findings.push({ code: "oauth-violation", severity: "error", location: loc, message: "OAuth callback is missing state parameter." })
        continue
      }
      const entry = pendingStates.get(ev.state)
      if (entry === undefined) {
        findings.push({ code: "oauth-violation", severity: "error", location: loc, message: `OAuth callback state "${ev.state}" does not match any pending authorize request.` })
      } else if (entry.consumed) {
        findings.push({ code: "oauth-violation", severity: "error", location: loc, message: `OAuth state "${ev.state}" was replayed.` })
      } else {
        entry.consumed = true
      }
    } else {
      if (lastChallenge !== undefined && (ev.codeVerifier === undefined || ev.codeVerifier.length < 43)) {
        findings.push({ code: "oauth-violation", severity: "error", location: loc, message: "OAuth token exchange missing valid PKCE code_verifier (>= 43 chars)." })
      }
    }
  }

  return { ok: findings.every((f) => f.severity !== "error"), proofLevel: "model-checked", findings }
}

export interface WebAuthnEvent {
  readonly kind: "challenge" | "assertion"
  readonly challenge: string
  readonly rpId: string
  readonly origin?: string
  readonly userVerified?: boolean
}

export interface WebAuthnPolicy {
  readonly expectedRpId: string
  readonly expectedOrigins: readonly string[]
  readonly requireUserVerification?: boolean
}

/** Verify WebAuthn `rpId`, origin, and single-use challenge trace invariants. */
export const checkWebAuthnTrace = (events: readonly WebAuthnEvent[], policy: WebAuthnPolicy): PostMessageReport => {
  const findings: PostMessageFinding[] = []
  const issued = new Map<string, boolean>()

  for (let i = 0; i < events.length; i += 1) {
    const ev = events[i]
    if (ev === undefined) continue
    const loc = `webauthn-step-${i}`
    if (ev.rpId !== policy.expectedRpId) {
      findings.push({ code: "webauthn-violation", severity: "error", location: loc, message: `WebAuthn rpId "${ev.rpId}" does not match expected "${policy.expectedRpId}".` })
    }
    if (ev.kind === "challenge") {
      if (ev.challenge.length < 16) {
        findings.push({ code: "webauthn-violation", severity: "error", location: loc, message: "WebAuthn challenge is too short (< 16 chars)." })
      }
      if (issued.has(ev.challenge)) {
        findings.push({ code: "webauthn-violation", severity: "error", location: loc, message: `WebAuthn challenge "${ev.challenge}" was reused.` })
      }
      issued.set(ev.challenge, false)
    } else {
      const used = issued.get(ev.challenge)
      if (used === undefined) {
        findings.push({ code: "webauthn-violation", severity: "error", location: loc, message: `WebAuthn assertion uses unknown challenge "${ev.challenge}".` })
      } else if (used) {
        findings.push({ code: "webauthn-violation", severity: "error", location: loc, message: `WebAuthn challenge "${ev.challenge}" replayed.` })
      } else {
        issued.set(ev.challenge, true)
      }
      if (ev.origin === undefined || !policy.expectedOrigins.includes(ev.origin)) {
        findings.push({ code: "webauthn-violation", severity: "error", location: loc, message: `WebAuthn origin "${ev.origin ?? "missing"}" is not in expected origins.` })
      }
      if (policy.requireUserVerification === true && ev.userVerified !== true) {
        findings.push({ code: "webauthn-violation", severity: "error", location: loc, message: "WebAuthn assertion lacks required user verification (UV)." })
      }
    }
  }

  return { ok: findings.every((f) => f.severity !== "error"), proofLevel: "model-checked", findings }
}
