// P21 cross-origin verifier connecting TS AST extraction to postMessage/iframe/OAuth/WebAuthn Wave 2 checkers.
import {
  checkIframeSandbox,
  checkOAuthTrace,
  checkOriginGuard,
  checkOutboundPostMessage,
  checkWebAuthnTrace,
  type IframeSpec,
  type OAuthTraceEvent,
  type OriginGuardCheckResult,
  type OutboundPostMessageCall,
  type PostMessageFinding,
  type WebAuthnEvent,
  type WebAuthnPolicy,
} from "../../check/postmessage/index"
import type { ProofLevel } from "../../receipt"
import type * as ts from "../../lang/ts"
import { getCachedAst, type SharedAstCache } from "../ast-utils"
import { extractCrossOriginFromSource } from "./extract"

export interface CrossOriginSourceInput {
  readonly path: string
  readonly code: string
  readonly sourceFile?: ts.SourceFile
}

export interface CrossOriginOptions {
  readonly allowedOrigins?: readonly string[]
  readonly webAuthnPolicy?: WebAuthnPolicy
  readonly extraOAuthEvents?: readonly OAuthTraceEvent[]
  readonly extraWebAuthnEvents?: readonly WebAuthnEvent[]
  readonly astCache?: SharedAstCache
}

export interface CrossOriginFinding {
  readonly code: PostMessageFinding["code"] | "origin-guard-spoofable" | "origin-guard-inconclusive" | "iframe-sandbox-inconclusive"
  readonly severity: "error" | "inconclusive" | "warn"
  readonly location: string
  readonly message: string
  readonly witness?: string
}

export interface CrossOriginReport {
  readonly obligations: number
  readonly ok: boolean
  readonly inconclusive: boolean
  readonly proofLevel: ProofLevel
  readonly guardChecks: readonly { readonly location: string; readonly result: OriginGuardCheckResult }[]
  readonly ignoredNonWindowCalls: readonly string[]
  readonly findings: readonly CrossOriginFinding[]
}

/**
 * Verify P21 cross-origin security across TS/TSX sources by extracting `Window.postMessage`
 * guards/calls (distinguishing Worker/MessagePort/BroadcastChannel), JSX `<iframe>` sandboxes,
 * OAuth `response_type=code` PKCE traces, and WebAuthn assertion traces.
 */
export const verifyCrossOrigin = async (sources: readonly CrossOriginSourceInput[], options: CrossOriginOptions): Promise<CrossOriginReport> => {
  const [ast, compiler] = await Promise.all([import("tsrs/ast"), import("../../lang/ts")])
  const ts = { ...ast, ...compiler }
  const findings: CrossOriginFinding[] = []
  const guardChecks: { location: string; result: OriginGuardCheckResult }[] = []
  const ignoredNonWindowCalls: string[] = []
  const allOutbound: OutboundPostMessageCall[] = []
  const allIframes: IframeSpec[] = []
  const allOAuth: OAuthTraceEvent[] = [...(options.extraOAuthEvents ?? [])]
  const allWebAuthn: WebAuthnEvent[] = [...(options.extraWebAuthnEvents ?? [])]

  let checks = 0
  for (const src of sources) {
    const sf = src.sourceFile ?? (await getCachedAst(ts, options.astCache, src.path, src.code))
    const ext = await extractCrossOriginFromSource(ts, src.path, src.code, sf, options.astCache)
    checks += ext.guards.length + ext.iframes.length
    ignoredNonWindowCalls.push(...ext.ignoredNonWindowCalls)
    allOutbound.push(...ext.outboundWindowCalls)
    allOAuth.push(...ext.oauthEvents)
    allWebAuthn.push(...ext.webauthnEvents)

    for (const guard of ext.guards) {
      if (guard.spec === undefined) {
        findings.push({
          code: "origin-guard-inconclusive",
          severity: "inconclusive",
          location: guard.location,
          message: guard.inconclusiveReason ?? "Origin guard could not be extracted.",
        })
        continue
      }
      const res = checkOriginGuard(guard.spec, options.allowedOrigins)
      guardChecks.push({ location: guard.location, result: res })
      if (res.status === "refuted") {
        findings.push({
          code: "origin-guard-spoofable",
          severity: "error",
          location: guard.location,
          message: res.reason ?? "Origin guard accepts unauthorized origins.",
          ...(res.witness !== undefined ? { witness: res.witness } : {}),
        })
      } else if (res.status === "inconclusive") {
        findings.push({
          code: "origin-guard-inconclusive",
          severity: "inconclusive",
          location: guard.location,
          message: res.reason ?? "Origin guard check was inconclusive.",
        })
      }
    }

    for (const frame of ext.iframes) {
      if (frame.spec === undefined) {
        findings.push({
          code: "iframe-sandbox-inconclusive",
          severity: "inconclusive",
          location: frame.location,
          message: frame.inconclusiveReason ?? "iframe sandbox could not be resolved statically.",
        })
      } else {
        allIframes.push(frame.spec)
      }
    }
  }

  for (const f of checkOutboundPostMessage(allOutbound).findings) {
    findings.push({ code: f.code, severity: f.severity === "error" ? "error" : "warn", location: f.location, message: f.message })
  }
  for (const f of checkIframeSandbox(allIframes).findings) {
    findings.push({ code: f.code, severity: f.severity === "error" ? "error" : "warn", location: f.location, message: f.message })
  }
  if (allOAuth.length > 0) {
    for (const f of checkOAuthTrace(allOAuth).findings) {
      findings.push({ code: f.code, severity: f.severity === "error" ? "error" : "warn", location: f.location, message: f.message })
    }
  }
  if (allWebAuthn.length > 0 && options.webAuthnPolicy !== undefined) {
    for (const f of checkWebAuthnTrace(allWebAuthn, options.webAuthnPolicy).findings) {
      findings.push({ code: f.code, severity: f.severity === "error" ? "error" : "warn", location: f.location, message: f.message })
    }
  }

  const obligations = checks + allOutbound.length + Number(allOAuth.length > 0) + Number(allWebAuthn.length > 0 && options.webAuthnPolicy !== undefined)
  const hasError = findings.some((f) => f.severity === "error")
  const inconclusive = findings.some((f) => f.severity === "inconclusive")
  return {
    obligations,
    ok: !hasError && !inconclusive,
    inconclusive,
    proofLevel: obligations === 0 || inconclusive ? "unverified" : "static-ir-proved",
    guardChecks,
    ignoredNonWindowCalls,
    findings,
  }
}
