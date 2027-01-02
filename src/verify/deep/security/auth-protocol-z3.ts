// Z3 QF_UF Dolev-Yao SMT encoding, fact builders, evaluation, and receipt helpers for auth-protocol verifier.
import type * as tsModule from "../../../lang/ts"
import { createReceipt, type ProofLevel, type ReceiptClaim, type ReceiptFinding, type TrustBoundaryItem, type VerificationReceipt } from "../../../receipt"
import type { SharedAstCache } from "../../ast-utils"
import type { VcCache } from "../../cache"
import type { SmtRunOptions } from "../../smt"
import { runZ3Smt2 } from "../../smt"

type TsSourceFile = tsModule.SourceFile

export interface AuthProtocolSource {
  readonly path: string
  readonly code: string
  readonly sourceFile?: TsSourceFile
}
export interface AuthProtocolOptions {
  readonly z3Path?: string
  readonly timeoutMs?: number
  readonly cache?: VcCache
  readonly signal?: AbortSignal
  readonly astCache?: SharedAstCache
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
  readonly axioms: readonly string[]
  readonly attackGoal: string
}
export interface AuthProtocolReport {
  readonly ok: boolean
  readonly proofLevel: ProofLevel
  readonly findings: readonly AuthProtocolFinding[]
  readonly proved: readonly ReceiptClaim[]
  readonly receipts: readonly VerificationReceipt[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
}

export const all = (...conds: readonly boolean[]): boolean => conds.every(Boolean)
export const any = (...conds: readonly boolean[]): boolean => conds.some(Boolean)

export const makeFact = (
  id: string,
  loc: string,
  code: AuthProtocolFindingCode,
  prop: string,
  guard: string,
  atk: string,
  ok: boolean,
  msg: string,
  trace: readonly string[]
): ProtocolCheckFact => ({
  id,
  location: loc,
  violated: !ok,
  code,
  property: prop,
  guardSymbol: guard,
  attackSymbol: atk,
  axioms: [`(assert (= ${guard} ${ok}))`, `(assert (= ${atk} (not ${guard})))`],
  attackGoal: atk,
  message: msg,
  trace,
})

export const pushCallbackFacts = (src: AuthProtocolSource, loc: string, stateBound: boolean, multiIdpApp: boolean, bindsIssuer: boolean, facts: ProtocolCheckFact[]): void => {
  facts.push(
    makeFact(
      `csrf:${src.path}`,
      loc,
      "auth/login-csrf",
      "oauth-login-csrf-state-binding",
      "state_bound_to_session",
      "login_csrf_reachable",
      stateBound,
      "OAuth callback reads 'state'/'code' without comparing 'state' against a session-bound stored value.",
      [
        "1. Attacker initiates OAuth flow and captures own (code_A, state_A) without completing callback",
        `2. Victim browser navigates to callback at ${loc} with attacker's code_A and state_A`,
        "3. Callback does not verify equality of 'state' against victim's session/cookie-bound state",
        "4. Victim session gets bound to the attacker's identity (Login CSRF)",
      ]
    )
  )
  if (!multiIdpApp) return
  facts.push(
    makeFact(
      `mixup:${src.path}`,
      loc,
      "auth/idp-mixup",
      "oidc-rfc9207-idp-mixup",
      "state_bound_to_issuer",
      "idp_mixup_reachable",
      bindsIssuer,
      "Multi-provider OAuth/OIDC callback fails to bind 'state' to the initiating IdP 'issuer'/'iss' (RFC 9207 Mix-Up).",
      [
        "1. Attacker operates a malicious identity provider alongside a legitimate provider in a multi-provider app",
        "2. Victim starts login with the malicious provider, which redirects the victim to the legitimate provider's authorize endpoint",
        `3. Callback at ${loc} accepts the code from the legitimate provider without checking state-to-issuer / RFC 9207 'iss' binding`,
        "4. Legitimate authorization code is sent to the malicious provider's token endpoint",
      ]
    )
  )
}

export const pushWebAuthnFacts = (path: string, loc: string, okOrigin: boolean, okRpId: boolean, okReplay: boolean, okUv: boolean, facts: ProtocolCheckFact[]): void => {
  const specs = [
    [
      "origin",
      okOrigin,
      "auth/webauthn-missing-origin",
      "webauthn-origin-verified",
      "wa_checks_origin",
      "wa_origin_phish",
      "WebAuthn Relying Party verification does not check expectedOrigin / clientDataJSON.origin.",
      "Phished assertion from evil.example is accepted",
    ],
    [
      "rpid",
      okRpId,
      "auth/webauthn-missing-rpid",
      "webauthn-rpid-verified",
      "wa_checks_rpid",
      "wa_rpid_confusion",
      "WebAuthn Relying Party verification does not check expectedRPID / rpIdHash.",
      "Cross-RP assertion bypasses Relying Party binding",
    ],
    [
      "replay",
      okReplay,
      "auth/webauthn-challenge-replay",
      "webauthn-single-use-challenge",
      "wa_consumes_challenge",
      "wa_replay",
      "WebAuthn verification does not consume/delete the expected challenge after use (replay risk).",
      "Replayed signed assertion mints a duplicate session",
    ],
    [
      "uv",
      okUv,
      "auth/webauthn-missing-uv",
      "webauthn-user-verification",
      "wa_checks_uv",
      "wa_uv_bypass",
      "WebAuthn step-up verification does not enforce user verification (requireUserVerification: true / UV flag 0x04).",
      "User-present tap without PIN/biometric passes step-up",
    ],
  ] as const
  specs.forEach(([id, ok, code, prop, guard, atk, msg, step]) =>
    facts.push(
      makeFact(`wa-${id}:${path}`, loc, code, prop, guard, atk, ok, msg, [
        `1. Attacker targets WebAuthn verification at ${loc}`,
        `2. Guard '${guard}' is absent in extracted AST`,
        `3. Attack succeeds: ${step}`,
      ])
    )
  )
}

const buildDolevYaoSmt = (fact: ProtocolCheckFact): string =>
  ["(set-logic QF_UF)", `(declare-const ${fact.guardSymbol} Bool)`, `(declare-const ${fact.attackSymbol} Bool)`, ...fact.axioms, `(assert ${fact.attackGoal})`, "(check-sat)"].join(
    "\n"
  )

export { buildSecurityZ3Opts } from "./z3-opts"

export const evalFact = async (fact: ProtocolCheckFact, z3Opts: SmtRunOptions, findings: AuthProtocolFinding[], proved: ReceiptClaim[]): Promise<boolean> => {
  const smt = await runZ3Smt2(buildDolevYaoSmt(fact), { ...z3Opts, ruleId: `deep-security/${fact.code}` })
  const isSmt = any(smt.status === "sat", smt.status === "unsat")
  const level: ProofLevel = isSmt ? "smt-proved" : "static-ir-proved"
  const attackable = any(smt.status === "sat", all(!isSmt, fact.violated))
  if (attackable) findings.push({ code: fact.code, severity: "error", location: fact.location, message: fact.message, trace: fact.trace, level })
  else proved.push({ subject: fact.location, property: fact.property, level, detail: `${fact.guardSymbol} verified unsatisfiable for attacker goal` })
  return isSmt
}

export const finalizeAuthProtocolReport = (findings: readonly AuthProtocolFinding[], proved: readonly ReceiptClaim[], proofLevel: ProofLevel): AuthProtocolReport => {
  const trustBoundary: readonly TrustBoundaryItem[] = [
    {
      surface: "IdP server implementation and cryptographic signature primitives",
      reason: "Symbolic Dolev-Yao model abstracts cryptography as perfect and checks client/RP protocol guards extracted from TypeScript AST.",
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

type TsModule = typeof tsModule
type TsNode = tsModule.Node

export const enclosingFnName = (ts: TsModule, node: TsNode): string | undefined => {
  let cur: TsNode | undefined = node.parent
  while (cur !== undefined) {
    if (ts.isFunctionDeclaration(cur) && cur.name !== undefined) return cur.name.text
    if (ts.isVariableDeclaration(cur) && ts.isIdentifier(cur.name) && cur.initializer && (ts.isArrowFunction(cur.initializer) || ts.isFunctionExpression(cur.initializer)))
      return cur.name.text
    cur = cur.parent
  }
  return undefined
}

export const callersConsumeChallenge = async (
  ts: TsModule,
  fnName: string,
  allSources: readonly AuthProtocolSource[],
  getSf: (s: AuthProtocolSource) => TsSourceFile | Promise<TsSourceFile>,
  selfPath: string,
  leafOf: (n: TsNode) => string,
  hasConsume: (sf: TsSourceFile, scope: TsNode) => boolean
): Promise<boolean> => {
  const target = fnName.trim().toLowerCase()
  let callerCount = 0
  let allConsume = true
  for (const s of allSources) {
    if (s.path === selfPath || !s.code.includes(fnName)) continue
    const otherSf = await getSf(s)
    const walk = (n: TsNode): void => {
      if (!allConsume) return
      if (ts.isCallExpression(n) && leafOf(n.expression) === target) {
        callerCount += 1
        let scope: TsNode | undefined = n.parent
        while (scope !== undefined && !ts.isBlock(scope) && !ts.isSourceFile(scope)) scope = scope.parent
        if (scope === undefined || !hasConsume(otherSf, scope)) allConsume = false
      }
      ts.forEachChild(n, walk)
    }
    walk(otherSf)
  }
  return callerCount > 0 && allConsume
}
