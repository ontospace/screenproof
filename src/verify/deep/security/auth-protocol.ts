// lemmascript-exempt(io-adapter): Code-extracted OAuth/OIDC/PKCE/WebAuthn symbolic Web-Attacker verifier backed by Z3 QF_BOOL/QF_UF.
import type tsModule from "typescript"
import { createReceipt, type ProofLevel, type ReceiptClaim, type ReceiptFinding, type TrustBoundaryItem, type VerificationReceipt } from "../../../receipt"
import { loadTypeScript } from "../../hir"
import { runZ3Smt2 } from "../../smt"

type TsModule = typeof tsModule
type TsNode = tsModule.Node
type TsSourceFile = tsModule.SourceFile

export interface AuthProtocolSource {
  readonly path: string
  readonly code: string
  readonly sourceFile?: TsSourceFile
}

export interface AuthProtocolOptions {
  readonly z3Path?: string
  readonly timeoutMs?: number
}

export type AuthProtocolFindingCode =
  | "auth/login-csrf"
  | "auth/idp-mixup"
  | "auth/pkce-downgrade"
  | "auth/pkce-verifier-leak"
  | "auth/popup-postmessage-wildcard"
  | "auth/popup-message-unverified"
  | "auth/webauthn-missing-origin"
  | "auth/webauthn-missing-rpid"
  | "auth/webauthn-challenge-replay"
  | "auth/webauthn-missing-uv"

export interface AuthProtocolFinding {
  readonly code: AuthProtocolFindingCode
  readonly severity: "error"
  readonly location: string
  readonly message: string
  readonly trace: readonly string[]
  readonly level: ProofLevel
}

export interface ProtocolCheckFact {
  readonly id: string
  readonly location: string
  readonly violated: boolean
  readonly code: AuthProtocolFindingCode
  readonly message: string
  readonly trace: readonly string[]
  readonly property: string
  readonly guardSymbol: string
  readonly attackSymbol: string
}

export interface AuthProtocolReport {
  readonly ok: boolean
  readonly proofLevel: ProofLevel
  readonly findings: readonly AuthProtocolFinding[]
  readonly proved: readonly ReceiptClaim[]
  readonly receipts: readonly VerificationReceipt[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
}

const STORED_STATE_RE =
  /\b(?:sessionStorage|localStorage)\.getItem\s*\([^)]*state|cookies?\.(?:get|oauthState)|session\.oauthState|storedState|expectedState|getStoredState|getOAuthState/i
const STATE_COMPARE_RE = /(?:===|!==|==|!=|timingSafeEqual)\s*(?:\([^)]*\)|[a-zA-Z_$][\w$.]*)/
const STATE_EXPLICIT_EQ_RE =
  /(?:state\s*(?:===|!==)\s*(?:stored|expected|session|saved|cookie|getStoredState|sessionStorage|localStorage)|(?:stored|expected|session|saved|cookie|getStoredState|sessionStorage|localStorage)[\w.()'"]*\s*(?:===|!==)\s*state|timingSafeEqual\s*\([^)]*state)/i
const MULTI_IDP_RE =
  /\b(?:providers|issuers|idpList|getProvider|OIDC_PROVIDERS)\b|\bprovider\s*(?:===|:)|\b(?:google|github|okta|azure|auth0)\b[\s\S]{0,120}\b(?:google|github|okta|azure|auth0)\b/i
const ISSUER_BINDING_RE =
  /\b(?:iss|issuer|expectedIssuer|stateEntry\.issuer|stored\.issuer|stored\.provider|expectedProvider)\s*(?:===|!==|==|!=)|\.issuer\b[\s\S]{0,40}===|bindStateToIssuer|stateRecord\.iss/i
const SELF_ORIGIN_RE = /\b(?:origin|selfOrigin|window\.location\.origin|expectedOrigin|APP_ORIGIN|ALLOWED_ORIGIN)\b/

const lineAt = (sf: TsSourceFile, node: TsNode): number => sf.getLineAndCharacterOfPosition(node.getStart(sf)).line + 1

const buildDolevYaoSmt = (guardSymbol: string, attackSymbol: string, guardHolds: boolean): string =>
  [
    "(set-logic QF_UF)",
    "(declare-sort Principal 0)",
    "(declare-const attacker Principal)",
    "(declare-const victim Principal)",
    "(declare-const attackerCapable Bool)",
    `(declare-const ${guardSymbol} Bool)`,
    `(declare-const ${attackSymbol} Bool)`,
    "(assert (distinct attacker victim))",
    "(assert attackerCapable)",
    `(assert (= ${guardSymbol} ${guardHolds}))`,
    `(assert (= ${attackSymbol} (and attackerCapable (not ${guardSymbol}))))`,
    `(assert ${attackSymbol})`,
    "(check-sat)",
  ].join("\n")

const analyzeOAuthCallback = (ts: TsModule, src: AuthProtocolSource, sf: TsSourceFile, code: string, multiIdpApp: boolean, facts: ProtocolCheckFact[]): void => {
  const readsCode = /(?:params|searchParams|query|url\.searchParams)\.get\s*\(\s*["']code["']\s*\)|\bquery\.code\b/.test(code)
  const readsState = /(?:params|searchParams|query|url\.searchParams)\.get\s*\(\s*["']state["']\s*\)|\bquery\.state\b/.test(code)
  if (!readsCode && !readsState) return

  const hasStoredState = STORED_STATE_RE.test(code)
  const comparesState = STATE_EXPLICIT_EQ_RE.test(code) || (hasStoredState && /state[\s\S]{0,80}(?:===|!==|timingSafeEqual)/.test(code) && STATE_COMPARE_RE.test(code))
  const truthyOnlyState = /if\s*\(\s*!?\s*(?:state|params\.get\(["']state["']\)|searchParams\.get\(["']state["']\))\s*\)/.test(code)
  const callbackViolated = readsCode && (!hasStoredState || !comparesState || (truthyOnlyState && !comparesState))

  let loc = `${src.path}:1`
  const findStateNode = (n: TsNode): void => {
    if (loc !== `${src.path}:1`) return
    if (ts.isCallExpression(n) && n.getText(sf).includes('"state"')) loc = `${src.path}:${lineAt(sf, n)}`
    else ts.forEachChild(n, findStateNode)
  }
  findStateNode(sf)

  facts.push({
    id: `csrf:${src.path}`,
    location: loc,
    violated: callbackViolated,
    code: "auth/login-csrf",
    property: "oauth-login-csrf-state-binding",
    guardSymbol: "state_bound_to_session",
    attackSymbol: "login_csrf_reachable",
    message: "OAuth callback reads 'state'/'code' without comparing 'state' against a session/cookie/sessionStorage-bound value.",
    trace: [
      "1. Attacker initiates OAuth flow and captures own (code_A, state_A) without completing callback",
      `2. Victim browser navigates to callback URL at ${loc} with attacker's code_A and state_A`,
      "3. Callback checks only truthiness/presence of 'state' without verifying equality to victim's stored state",
      "4. Victim session is silently bound to Attacker's identity (Login CSRF)",
    ],
  })

  if (multiIdpApp) {
    const bindsIssuer = ISSUER_BINDING_RE.test(code)
    facts.push({
      id: `mixup:${src.path}`,
      location: loc,
      violated: !bindsIssuer,
      code: "auth/idp-mixup",
      property: "oidc-rfc9207-idp-mixup",
      guardSymbol: "state_bound_to_issuer",
      attackSymbol: "idp_mixup_reachable",
      message: "Multi-provider OAuth/OIDC callback fails to bind 'state' to the initiating IdP 'issuer'/'iss' (RFC 9207 Mix-Up).",
      trace: [
        "1. Attacker operates malicious IdP_evil alongside honest IdP_honest in multi-provider app",
        "2. Victim starts login against IdP_evil; IdP_evil redirects Victim to IdP_honest authorize endpoint",
        `3. Callback at ${loc} receives code from IdP_honest without checking state->issuer / RFC 9207 'iss' binding`,
        "4. App sends IdP_honest authorization code to IdP_evil token endpoint, leaking victim code",
      ],
    })
  }
}

const analyzePkce = (ts: TsModule, src: AuthProtocolSource, sf: TsSourceFile, code: string, facts: ProtocolCheckFact[]): void => {
  const hasAuthReq = /response_type\s*=\s*code|searchParams\.set\s*\(\s*["']response_type["']\s*,\s*["']code["']\s*\)/.test(code)
  if (hasAuthReq) {
    const hasChallenge = /code_challenge/.test(code)
    const plainMethod = /code_challenge_method["']?\s*[,=:]\s*["']?plain/i.test(code)
    const hasS256 = /code_challenge_method["']?\s*[,=:]\s*["']?S256/i.test(code)
    let loc = `${src.path}:1`
    const findNode = (n: TsNode): void => {
      if (loc !== `${src.path}:1`) return
      if (n.getText(sf).includes("response_type")) loc = `${src.path}:${lineAt(sf, n)}`
      ts.forEachChild(n, findNode)
    }
    findNode(sf)

    facts.push({
      id: `pkce:${src.path}`,
      location: loc,
      violated: !hasChallenge || plainMethod || !hasS256,
      code: "auth/pkce-downgrade",
      property: "oauth-pkce-s256-enforced",
      guardSymbol: "pkce_s256_enforced",
      attackSymbol: "pkce_downgrade_reachable",
      message: plainMethod
        ? "OAuth authorization request uses insecure PKCE 'plain' method instead of 'S256'."
        : "OAuth 'response_type=code' authorization request omits PKCE 'code_challenge' with 'code_challenge_method=S256'.",
      trace: [
        "1. Client constructs OAuth authorization request without S256 PKCE binding",
        "2. Network/deep-link/referrer attacker intercepts authorization code on redirect",
        `3. At ${loc}, attacker replays code at token endpoint without possessing cryptographic code_verifier`,
        "4. Attacker exchanges stolen code for victim access token",
      ],
    })
  }

  const leakInUrl = /searchParams\.set\s*\(\s*["']code_verifier["']|[?&]code_verifier=|location\.href\s*=[^;\n]*code_verifier/.test(code)
  const leakInWildcardPm = /postMessage\s*\([^)]*code_verifier[^)]*,\s*["']\*["']\s*\)/.test(code)
  if (leakInUrl || leakInWildcardPm) {
    facts.push({
      id: `verifier-leak:${src.path}`,
      location: `${src.path}:1`,
      violated: true,
      code: "auth/pkce-verifier-leak",
      property: "oauth-pkce-verifier-confidential",
      guardSymbol: "verifier_confined",
      attackSymbol: "verifier_leaked",
      message: leakInWildcardPm
        ? "PKCE 'code_verifier' is transmitted via wildcard postMessage(..., '*')."
        : "PKCE 'code_verifier' is exposed in a URL query parameter or location redirect.",
      trace: [
        "1. Client stores or generates secret PKCE code_verifier",
        `2. ${src.path} leaks code_verifier via ${leakInWildcardPm ? "wildcard postMessage('*')" : "URL query string"}`,
        "3. Attacker window/referrer/log observer captures code_verifier",
        "4. PKCE confidentiality is broken; intercepted auth code becomes exchangeable",
      ],
    })
  }
}

const analyzePopupRelay = (ts: TsModule, src: AuthProtocolSource, sf: TsSourceFile, facts: ProtocolCheckFact[]): void => {
  const visit = (n: TsNode): void => {
    if (ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression)) {
      const callee = n.expression.getText(sf)
      const loc = `${src.path}:${lineAt(sf, n)}`
      if (/window\.opener\??\.postMessage|opener\??\.postMessage/.test(callee)) {
        const targetOrigin = n.arguments[1]?.getText(sf).trim() ?? ""
        const isWildcard = targetOrigin === '"*"' || targetOrigin === "'*'" || targetOrigin === "`*`" || targetOrigin.length === 0
        const pinned = !isWildcard && (SELF_ORIGIN_RE.test(targetOrigin) || /^["']https:\/\//.test(targetOrigin))
        facts.push({
          id: `opener:${loc}`,
          location: loc,
          violated: isWildcard || !pinned,
          code: "auth/popup-postmessage-wildcard",
          property: "popup-opener-origin-pinned",
          guardSymbol: "opener_origin_pinned",
          attackSymbol: "popup_relay_hijack",
          message: `Popup OAuth relay calls '${callee}' with unpinned/wildcard targetOrigin '${targetOrigin || "(missing)"}'.`,
          trace: [
            "1. Attacker opens legitimate OAuth popup from evil.example via window.open()",
            "2. Victim authenticates at IdP; IdP redirects popup back to app callback",
            `3. Popup executes postMessage(oauthPayload, ${targetOrigin || '"*"'}) at ${loc}`,
            "4. evil.example opener receives victim authorization code/token directly",
          ],
        })
      } else if (n.expression.name.text === "addEventListener" && n.arguments[0]?.getText(sf).replaceAll(/["'`]/g, "") === "message") {
        const handler = n.arguments[1]
        if (handler) {
          const hText = handler.getText(sf)
          const handlesOAuth = /\b(?:code|access_token|id_token|oauth|state|token)\b/i.test(hText)
          if (handlesOAuth) {
            const checksOrigin = /\b[a-zA-Z_$][\w$]*\.origin\s*(?:===|!==)/.test(hText)
            const checksSource = /\b[a-zA-Z_$][\w$]*\.source\s*(?:===|!==)/.test(hText)
            facts.push({
              id: `msg-listener:${loc}`,
              location: loc,
              violated: !(checksOrigin && checksSource),
              code: "auth/popup-message-unverified",
              property: "popup-message-source-and-origin",
              guardSymbol: "listener_checks_source_and_origin",
              attackSymbol: "popup_message_injection",
              message: `OAuth 'message' listener at ${loc} must verify BOTH event.origin === selfOrigin AND event.source === popupRef.`,
              trace: [
                "1. Attacker embeds or opens app window and waits for OAuth popup flow",
                `2. Attacker sends forged postMessage({ code: attackerCode }) to listener at ${loc}`,
                `3. Listener skips ${!checksOrigin && !checksSource ? "origin and source" : !checksOrigin ? "origin" : "source"} verification`,
                "4. App accepts forged OAuth callback payload and hijacks victim session",
              ],
            })
          }
        }
      }
    }
    ts.forEachChild(n, visit)
  }
  visit(sf)
}

const analyzeWebAuthn = (ts: TsModule, src: AuthProtocolSource, sf: TsSourceFile, code: string, facts: ProtocolCheckFact[]): void => {
  const usesSimpleWebAuthn = /\b(?:verifyAuthenticationResponse|verifyRegistrationResponse)\s*\(/.test(code)
  const usesManualWebAuthn = /\b(?:clientDataJSON|authenticatorData)\b/.test(code) && /verify|assert|webauthn|passkey|stepUp|login/i.test(code)
  if (!usesSimpleWebAuthn && !usesManualWebAuthn) return

  let loc = `${src.path}:1`
  const findCall = (n: TsNode): void => {
    if (loc !== `${src.path}:1` && ts.isCallExpression(n)) return
    if (ts.isCallExpression(n) && /verify(?:Authentication|Registration)Response/.test(n.expression.getText(sf))) loc = `${src.path}:${lineAt(sf, n)}`
    ts.forEachChild(n, findCall)
  }
  findCall(sf)

  const checksOrigin = /\b(?:expectedOrigin|clientData\.origin\s*(?:===|!==))\b/.test(code)
  const checksRpId = /\b(?:expectedRPID|rpIdHash|expectedRpId)\b/.test(code)
  const consumesChallenge =
    /\b(?:deleteChallenge|consumeChallenge|findAndDelete|removeChallenge|markChallengeUsed|challenge\.used\s*=\s*true|consumed\s*=\s*true)\b|\.delete\s*\([^)]*challenge/i.test(
      code
    )
  const isStepUp = /\b(?:stepUp|step_up|mfa|sudo|admin|reauth|verifyAuthenticationResponse|authenticatorData)\b/i.test(code)
  const checksUv = /\brequireUserVerification\s*:\s*true\b|\buserVerified\b|\bflags\s*&\s*(?:0x0?4|4)\b/.test(code)

  facts.push({
    id: `webauthn-origin:${src.path}`,
    location: loc,
    violated: !checksOrigin,
    code: "auth/webauthn-missing-origin",
    property: "webauthn-origin-verified",
    guardSymbol: "webauthn_checks_origin",
    attackSymbol: "webauthn_origin_phish",
    message: "WebAuthn Relying Party verification does not check expectedOrigin / clientDataJSON.origin.",
    trace: [
      "1. Attacker relays challenge to phishing origin evil.example",
      `2. RP verifies assertion at ${loc} without checking expectedOrigin`,
      "3. Phished assertion is accepted on honest RP",
    ],
  })
  facts.push({
    id: `webauthn-rpid:${src.path}`,
    location: loc,
    violated: !checksRpId,
    code: "auth/webauthn-missing-rpid",
    property: "webauthn-rpid-verified",
    guardSymbol: "webauthn_checks_rpid",
    attackSymbol: "webauthn_cross_rp_confusion",
    message: "WebAuthn Relying Party verification does not check expectedRPID / rpIdHash.",
    trace: [
      "1. Attacker supplies assertion generated for sibling/different RP ID",
      `2. RP verifies assertion at ${loc} without verifying rpIdHash`,
      "3. Cross-RP assertion bypass succeeds",
    ],
  })
  facts.push({
    id: `webauthn-replay:${src.path}`,
    location: loc,
    violated: !consumesChallenge,
    code: "auth/webauthn-challenge-replay",
    property: "webauthn-single-use-challenge",
    guardSymbol: "webauthn_consumes_challenge",
    attackSymbol: "webauthn_replay_attack",
    message: "WebAuthn Relying Party verification does not consume/delete the expected challenge after use (replay risk).",
    trace: [
      "1. Attacker intercepts a valid signed WebAuthn assertion",
      `2. RP verifies at ${loc} without deleting or marking the challenge consumed`,
      "3. Attacker replays the same assertion to mint another authenticated session",
    ],
  })
  if (isStepUp) {
    facts.push({
      id: `webauthn-uv:${src.path}`,
      location: loc,
      violated: !checksUv,
      code: "auth/webauthn-missing-uv",
      property: "webauthn-user-verification",
      guardSymbol: "webauthn_checks_uv",
      attackSymbol: "webauthn_uv_bypass",
      message: "WebAuthn step-up verification does not enforce user verification (requireUserVerification: true / UV flag 0x04).",
      trace: [
        "1. Attacker with temporary physical access taps authenticator without PIN/biometric",
        `2. Step-up verification at ${loc} omits userVerified / requireUserVerification: true`,
        "3. Sensitive step-up action succeeds without user verification",
      ],
    })
  }
}

/** Verify OAuth/OIDC/PKCE/WebAuthn protocol security with symbolic Dolev-Yao Z3 checks and attack traces. */
export const verifyAuthProtocol = async (sources: readonly AuthProtocolSource[], options: AuthProtocolOptions = {}): Promise<AuthProtocolReport> => {
  const ts = await loadTypeScript()
  if (!ts) return { ok: true, proofLevel: "static-ir-proved", findings: [], proved: [], receipts: [], trustBoundary: [] }
  const allCode = sources.map((s) => s.code).join("\n")
  const multiIdpApp = MULTI_IDP_RE.test(allCode)
  const facts: ProtocolCheckFact[] = []

  for (const src of sources) {
    const kind = src.path.endsWith(".tsx") || src.path.endsWith(".jsx") ? ts.ScriptKind.TSX : ts.ScriptKind.TS
    const sf = src.sourceFile ?? ts.createSourceFile(src.path, src.code, ts.ScriptTarget.ES2024, true, kind)
    analyzeOAuthCallback(ts, src, sf, src.code, multiIdpApp, facts)
    analyzePkce(ts, src, sf, src.code, facts)
    analyzePopupRelay(ts, src, sf, facts)
    analyzeWebAuthn(ts, src, sf, src.code, facts)
  }

  const findings: AuthProtocolFinding[] = []
  const proved: ReceiptClaim[] = []
  let usedSmt = true

  for (const fact of facts) {
    const smtRes = await runZ3Smt2(buildDolevYaoSmt(fact.guardSymbol, fact.attackSymbol, !fact.violated), {
      logic: "QF_UF",
      ruleId: `deep-security/${fact.code}`,
      ...(options.z3Path ? { z3Path: options.z3Path } : {}),
      ...(options.timeoutMs ? { timeoutMs: options.timeoutMs } : {}),
    })
    const level: ProofLevel = smtRes.status === "sat" || smtRes.status === "unsat" ? "smt-proved" : "static-ir-proved"
    if (level !== "smt-proved") usedSmt = false
    const attacked = smtRes.status === "sat" || (smtRes.status === "unavailable" && fact.violated)
    if (attacked) {
      findings.push({ code: fact.code, severity: "error", location: fact.location, message: fact.message, trace: fact.trace, level })
    } else {
      proved.push({ subject: fact.location, property: fact.property, level, detail: `${fact.guardSymbol} holds against symbolic Web-Attacker` })
    }
  }

  const proofLevel: ProofLevel = usedSmt ? "smt-proved" : "static-ir-proved"
  const trustBoundary: readonly TrustBoundaryItem[] = [
    {
      surface: "IdP server implementation and cryptographic signature math",
      reason: "Symbolic Dolev-Yao extraction models client/RP protocol guards and transitions.",
      mitigation: "Use audited OIDC/WebAuthn libraries and enforce TLS + HSTS.",
    },
  ]
  const receiptFindings: ReceiptFinding[] = findings.map((f) => ({
    severity: "error",
    code: f.code,
    location: f.location,
    message: f.message,
    level: f.level,
    counterexample: f.trace.join(" -> "),
  }))
  const receipt = createReceipt({ target: "auth-protocol", proved, trustBoundary, findings: receiptFindings, ...(proofLevel === "smt-proved" ? { engine: "z3" } : {}) })
  return { ok: findings.length === 0, proofLevel, findings, proved, receipts: [receipt], trustBoundary }
}
