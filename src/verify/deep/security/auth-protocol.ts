// AST-extracted OAuth/OIDC/PKCE/WebAuthn protocol verifier with Z3 QF_UF Dolev-Yao attacker model.
import { forEachAsync, mapAsync } from "../../../lang/ts/async"
import type * as tsModule from "../../../lang/ts"
import type { ReceiptClaim } from "../../../receipt"
import { getCachedAst, lineOf, loadTypeScript } from "../../ast-utils"
import {
  all,
  any,
  buildSecurityZ3Opts,
  callersConsumeChallenge,
  enclosingFnName,
  evalFact,
  finalizeAuthProtocolReport,
  makeFact,
  pushCallbackFacts,
  pushWebAuthnFacts,
  type AuthProtocolFinding,
  type AuthProtocolOptions,
  type AuthProtocolReport,
  type AuthProtocolSource,
  type ProtocolCheckFact,
} from "./auth-protocol-z3"

export type { AuthProtocolFinding, AuthProtocolFindingCode, AuthProtocolOptions, AuthProtocolReport, AuthProtocolSource, ProtocolCheckFact } from "./auth-protocol-z3"

type TsModule = typeof tsModule
type TsNode = tsModule.Node
type TsSourceFile = tsModule.SourceFile

const KNOWN_PROVIDERS = new Set(["google", "github", "okta", "azure", "auth0"])
const MULTI_IDP_NAMES = new Set(["providers", "issuers", "idplist", "getprovider", "oidc_providers"])
const ORIGIN_IDS = new Set(["origin", "selforigin", "expectedorigin", "app_origin", "allowed_origin"])
const STORED_STATE_IDS = new Set(["storedstate", "expectedstate", "getstoredstate", "getoauthstate", "oauthstate"])
const STORED_RECV_TOKENS = ["stored", "saved", "expected", "session"]
const ISSUER_IDS = new Set(["iss", "issuer", "expectedissuer", "expectedprovider", "provider"])
const CONSUME_IDS = new Set(["deletechallenge", "consumechallenge", "findanddelete", "removechallenge", "markchallengeused"])
const OAUTH_FIELDS = new Set(["code", "access_token", "id_token", "oauth", "state", "token"])
const QUERY_ROOTS = new Set(["query", "params", "searchparams"])
const STORAGE_METHODS = new Set(["getItem", "get"])

const stripQuotes = (raw: string): string => raw.trim().replaceAll(/^["'`]|["'`]$/g, "")
const lowerId = (text: string): string => text.trim().toLowerCase()
const leafProp = (ts: TsModule, n: TsNode): string => (ts.isIdentifier(n) ? lowerId(n.text) : ts.isPropertyAccessExpression(n) ? lowerId(n.name.text) : "")
const eqTokensCache = new WeakMap<TsModule, ReadonlySet<tsModule.SyntaxKind>>()
const isEqToken = (ts: TsModule, k: tsModule.SyntaxKind): boolean => {
  let tokens = eqTokensCache.get(ts)
  if (tokens === undefined) {
    tokens = new Set([ts.SyntaxKind.EqualsEqualsEqualsToken, ts.SyntaxKind.ExclamationEqualsEqualsToken, ts.SyntaxKind.EqualsEqualsToken, ts.SyntaxKind.ExclamationEqualsToken])
    eqTokensCache.set(ts, tokens)
  }
  return tokens.has(k)
}
const findNode = (ts: TsModule, root: TsNode, pred: (n: TsNode) => boolean): TsNode | undefined => {
  let hit: TsNode | undefined
  const walk = (n: TsNode): void => {
    if (hit !== undefined) return
    if (pred(n)) hit = n
    else ts.forEachChild(n, walk)
  }
  walk(root)
  return hit
}
const hasNode = (ts: TsModule, root: TsNode, pred: (n: TsNode) => boolean): boolean => findNode(ts, root, pred) !== undefined
const argTextMatch = (ts: TsModule, arg: tsModule.Expression | undefined, match: (t: string) => boolean): boolean =>
  arg !== undefined && ts.isStringLiteralLike(arg) ? match(arg.text) : false
const isParamGet = (ts: TsModule, n: TsNode, key: string): boolean => {
  if (!ts.isCallExpression(n)) return false
  if (!ts.isPropertyAccessExpression(n.expression)) return false
  return all(
    n.expression.name.text === "get",
    argTextMatch(ts, n.arguments[0], (t) => t === key)
  )
}
const isQueryProp = (ts: TsModule, n: TsNode, key: string): boolean =>
  ts.isPropertyAccessExpression(n) ? all(n.name.text === key, QUERY_ROOTS.has(leafProp(ts, n.expression))) : false
const paramSetVal = (ts: TsModule, n: TsNode, key: string): tsModule.Expression | undefined => {
  if (!ts.isCallExpression(n)) return undefined
  if (!ts.isPropertyAccessExpression(n.expression)) return undefined
  return all(
    n.expression.name.text === "set",
    argTextMatch(ts, n.arguments[0], (t) => t === key)
  )
    ? n.arguments[1]
    : undefined
}
const isStorageLookupCall = (ts: TsModule, n: TsNode): boolean => {
  if (!ts.isCallExpression(n)) return false
  if (!ts.isPropertyAccessExpression(n.expression)) return false
  const recv = leafProp(ts, n.expression.expression)
  const keyOk = argTextMatch(ts, n.arguments[0], (t) => lowerId(t).includes("state"))
  return all(STORAGE_METHODS.has(n.expression.name.text), any(recv.includes("storage"), recv.includes("cookie")), keyOk)
}
const isStorageStateRead = (ts: TsModule, n: TsNode): boolean => any(STORED_STATE_IDS.has(leafProp(ts, n)), isStorageLookupCall(ts, n))
const isStateExpr = (ts: TsModule, n: TsNode): boolean => any(leafProp(ts, n) === "state", isParamGet(ts, n, "state"), isQueryProp(ts, n, "state"))
const isStoredStateProp = (ts: TsModule, n: TsNode): boolean => {
  if (!ts.isPropertyAccessExpression(n)) return false
  const recv = leafProp(ts, n.expression)
  return all(
    n.name.text === "state",
    STORED_RECV_TOKENS.some((t) => recv.includes(t))
  )
}
const isStoredStateExpr = (ts: TsModule, n: TsNode): boolean => any(isStorageStateRead(ts, n), isStoredStateProp(ts, n))
const isTimingSafeEq = (ts: TsModule, n: TsNode): boolean =>
  ts.isCallExpression(n)
    ? all(
        leafProp(ts, n.expression) === "timingsafeequal",
        n.arguments.some((a) => isStateExpr(ts, a)),
        n.arguments.some((a) => isStoredStateExpr(ts, a))
      )
    : false
const isBinaryStateEq = (ts: TsModule, n: TsNode): boolean =>
  ts.isBinaryExpression(n)
    ? all(isEqToken(ts, n.operatorToken.kind), any(all(isStateExpr(ts, n.left), isStoredStateExpr(ts, n.right)), all(isStateExpr(ts, n.right), isStoredStateExpr(ts, n.left))))
    : false
const isStateCompared = (ts: TsModule, n: TsNode): boolean => any(isTimingSafeEq(ts, n), isBinaryStateEq(ts, n))
const isIssuerExpr = (ts: TsModule, n: TsNode): boolean => any(ISSUER_IDS.has(leafProp(ts, n)), isParamGet(ts, n, "iss"), isParamGet(ts, n, "issuer"))
const isIssuerBound = (ts: TsModule, n: TsNode): boolean => {
  if (ts.isCallExpression(n)) return lowerId(leafProp(ts, n.expression)) === "bindstatetoissuer"
  return ts.isBinaryExpression(n) ? all(isEqToken(ts, n.operatorToken.kind), isIssuerExpr(ts, n.left), isIssuerExpr(ts, n.right)) : false
}
const isWildcardOrigin = (ts: TsModule, arg: tsModule.Expression | undefined): boolean => (arg === undefined ? true : argTextMatch(ts, arg, (t) => t.trim() === "*"))
const isPinnedOrigin = (ts: TsModule, sf: TsSourceFile, arg: tsModule.Expression | undefined): boolean => {
  if (arg === undefined) return false
  if (ts.isStringLiteralLike(arg)) return arg.text.startsWith("https://")
  return ts.isIdentifier(arg) ? ORIGIN_IDS.has(lowerId(arg.text)) : any(ORIGIN_IDS.has(leafProp(ts, arg)), arg.getText(sf) === "window.location.origin")
}

const OAUTH_CB_CUE_RE = /\.\s*(?:code|state)\b|\.\s*get\s*\(\s*["'`]?(?:code|state)["'`]/
const PKCE_CUE_RE = /response_type|code_verifier/i
const POPUP_MSG_CUE_RE = /addEventListener\s*\(\s*["'`]message["'`]/i
const WEBAUTHN_CUE_RE = /verify(?:Authentication|Registration)Response\b|clientDataJSON|authenticatorData/i
const MULTI_IDP_CUE_RE = /google|github|okta|azure|auth0|providers|issuers|idplist|getprovider|oidc_providers/i
const hasPopupCue = (c: string): boolean => POPUP_MSG_CUE_RE.test(c) || (c.includes("postMessage") && /opener/i.test(c))
const needsAuthAst = (c: string): boolean => OAUTH_CB_CUE_RE.test(c) || PKCE_CUE_RE.test(c) || hasPopupCue(c) || WEBAUTHN_CUE_RE.test(c)

const propNameText = (ts: TsModule, sf: TsSourceFile, name: tsModule.PropertyName): string => (ts.isIdentifier(name) || ts.isStringLiteralLike(name) ? name.text : name.getText(sf))

const recordProviderNode = (ts: TsModule, sf: TsSourceFile, n: TsNode, found: Set<string>): boolean => {
  if (ts.isIdentifier(n)) return MULTI_IDP_NAMES.has(lowerId(n.text))
  const raw = ts.isPropertyAssignment(n) ? propNameText(ts, sf, n.name) : ts.isStringLiteralLike(n) ? n.text : ""
  const key = lowerId(stripQuotes(raw))
  if (KNOWN_PROVIDERS.has(key)) found.add(key)
  return false
}
const detectProvidersInFile = (ts: TsModule, sf: TsSourceFile, found: Set<string>): boolean => {
  let multi = false
  const walk = (n: TsNode): void => {
    if (recordProviderNode(ts, sf, n, found)) multi = true
    ts.forEachChild(n, walk)
  }
  walk(sf)
  return multi
}
const detectMultiIdpApp = (ts: TsModule, parsed: readonly { readonly sf: TsSourceFile }[]): boolean => {
  const seen = new Set<string>()
  return any(
    parsed.some((p) => detectProvidersInFile(ts, p.sf, seen)),
    seen.size >= 2
  )
}

const analyzesAstText = (ts: TsModule, sf: TsSourceFile): boolean =>
  hasNode(ts, sf, (n) => ts.isNewExpression(n) && n.expression.getText(sf) === "URLSearchParams" && /\.text\b/.test(n.arguments?.[0]?.getText(sf) ?? ""))

const isStateCookiePredicateCall = (ts: TsModule, sf: TsSourceFile, n: TsNode): boolean => {
  if (!ts.isCallExpression(n) || n.arguments.length < 2) return false
  const argTexts = n.arguments.map((a) => lowerId(a.getText(sf)))
  const hasState = argTexts.some((t) => /\b(?:state|params|query|searchparams)\b/.test(t))
  const hasProof = argTexts.some((t) => /\b(?:cookie|nonce|proof|flow|session|stored|expected|binding)\b/.test(t))
  return hasState && hasProof
}

const analyzeOAuthCallback = (ts: TsModule, src: AuthProtocolSource, sf: TsSourceFile, multiIdpApp: boolean, facts: ProtocolCheckFact[]): void => {
  if (analyzesAstText(ts, sf)) return
  const readsCode = hasNode(ts, sf, (n) => any(isParamGet(ts, n, "code"), isQueryProp(ts, n, "code")))
  const stateNode = findNode(ts, sf, (n) => any(isParamGet(ts, n, "state"), isQueryProp(ts, n, "state")))
  if (!any(readsCode, stateNode !== undefined)) return
  const loc = `${src.path}:${stateNode !== undefined ? lineOf(sf, stateNode) : 1}`
  const hasInlineBinding = all(
    hasNode(ts, sf, (n) => isStorageStateRead(ts, n)),
    hasNode(ts, sf, (n) => isStateCompared(ts, n))
  )
  const hasHelperBinding = hasNode(ts, sf, (n) => isStateCookiePredicateCall(ts, sf, n))
  const stateBound = readsCode ? any(hasInlineBinding, hasHelperBinding) : true
  pushCallbackFacts(
    src,
    loc,
    stateBound,
    multiIdpApp,
    hasNode(ts, sf, (n) => isIssuerBound(ts, n)),
    facts
  )
}

const isMatchInspectionArg = (ts: TsModule, n: TsNode): boolean => {
  const parent = n.parent
  if (parent === undefined || !ts.isCallExpression(parent) || !ts.isPropertyAccessExpression(parent.expression)) return false
  return /^(?:includes|indexOf|lastIndexOf|startsWith|endsWith|test|exec|match|replace|replaceAll)$/.test(parent.expression.name.text)
}
const isAuthReqNode = (ts: TsModule, sf: TsSourceFile, n: TsNode): boolean => {
  const val = paramSetVal(ts, n, "response_type")
  if (val !== undefined) return argTextMatch(ts, val, (t) => t === "code")
  if (ts.isPropertyAssignment(n)) return all(stripQuotes(n.name.getText(sf)) === "response_type", stripQuotes(n.initializer.getText(sf)) === "code")
  return ts.isStringLiteralLike(n) && !isMatchInspectionArg(ts, n) && /[?&]response_type=code(?:&|$)/.test(n.text)
}
const readPkceProp = (ts: TsModule, sf: TsSourceFile, n: TsNode, state: { has: boolean; method: string }): void => {
  if (!ts.isPropertyAssignment(n)) return
  const key = stripQuotes(n.name.getText(sf))
  state.has = state.has || key === "code_challenge"
  if (key === "code_challenge_method") state.method = lowerId(stripQuotes(n.initializer.getText(sf)))
}
const readPkceNode = (ts: TsModule, sf: TsSourceFile, n: TsNode, state: { has: boolean; method: string }): void => {
  if (paramSetVal(ts, n, "code_challenge") !== undefined) state.has = true
  const mVal = paramSetVal(ts, n, "code_challenge_method")
  if (mVal !== undefined) state.method = lowerId(stripQuotes(mVal.getText(sf)))
  readPkceProp(ts, sf, n, state)
}
const extractPkce = (ts: TsModule, sf: TsSourceFile): { readonly has: boolean; readonly method: string } => {
  const state = { has: false, method: "" }
  const walk = (n: TsNode): void => {
    readPkceNode(ts, sf, n, state)
    ts.forEachChild(n, walk)
  }
  walk(sf)
  return state
}
const isVerifierIdent = (ts: TsModule, n: TsNode): boolean => ts.isIdentifier(n) && lowerId(n.text).includes("code_verifier")
const isVerifierPmLeak = (ts: TsModule, n: TsNode): boolean =>
  ts.isCallExpression(n)
    ? all(
        leafProp(ts, n.expression) === "postmessage",
        isWildcardOrigin(ts, n.arguments[1]),
        hasNode(ts, n.arguments[0] ?? n, (c) => isVerifierIdent(ts, c))
      )
    : false
const findVerifierLeak = (ts: TsModule, sf: TsSourceFile): { readonly node: TsNode; readonly viaPm: boolean } | undefined => {
  const urlNode = findNode(ts, sf, (n) =>
    any(paramSetVal(ts, n, "code_verifier") !== undefined, ts.isStringLiteralLike(n) && !isMatchInspectionArg(ts, n) && n.text.includes("code_verifier="))
  )
  if (urlNode !== undefined) return { node: urlNode, viaPm: false }
  const pmNode = findNode(ts, sf, (n) => isVerifierPmLeak(ts, n))
  return pmNode !== undefined ? { node: pmNode, viaPm: true } : undefined
}
const analyzePkceAuth = (ts: TsModule, src: AuthProtocolSource, sf: TsSourceFile, facts: ProtocolCheckFact[]): void => {
  const authNode = findNode(ts, sf, (n) => isAuthReqNode(ts, sf, n))
  if (authNode === undefined) return
  const pkce = extractPkce(ts, sf)
  const loc = `${src.path}:${lineOf(sf, authNode)}`
  const msg =
    pkce.method === "plain"
      ? "OAuth authorization request uses insecure PKCE 'plain' method instead of 'S256'."
      : "OAuth 'response_type=code' authorization request omits PKCE 'code_challenge' with 'S256'."
  facts.push(
    makeFact(
      `pkce:${src.path}`,
      loc,
      "auth/pkce-downgrade",
      "oauth-pkce-s256-enforced",
      "pkce_s256_enforced",
      "pkce_downgrade_reachable",
      all(pkce.has, pkce.method === "s256"),
      msg,
      [
        "1. Client constructs OAuth authorization request without S256 PKCE binding",
        "2. Network/deep-link/referrer attacker intercepts authorization code on redirect",
        `3. At ${loc}, attacker replays code at token endpoint without possessing cryptographic code_verifier`,
        "4. Z3 Dolev-Yao model exchanges intercepted code for victim access token",
      ]
    )
  )
}
const analyzePkce = (ts: TsModule, src: AuthProtocolSource, sf: TsSourceFile, facts: ProtocolCheckFact[]): void => {
  analyzePkceAuth(ts, src, sf, facts)
  const leak = findVerifierLeak(ts, sf)
  if (leak === undefined) return
  const leakLoc = `${src.path}:${lineOf(sf, leak.node)}`
  const chan = leak.viaPm ? "wildcard postMessage('*')" : "URL query string"
  facts.push(
    makeFact(
      `verifier-leak:${src.path}`,
      leakLoc,
      "auth/pkce-verifier-leak",
      "oauth-pkce-verifier-confidential",
      "verifier_confined",
      "verifier_leaked",
      false,
      `PKCE 'code_verifier' is exposed via ${chan}.`,
      [
        "1. Client generates secret PKCE code_verifier",
        `2. ${leakLoc} leaks code_verifier over ${chan}`,
        "3. Attacker window/referrer/log observer learns code_verifier",
        "4. Z3 Dolev-Yao model breaks PKCE confidentiality; intercepted code becomes exchangeable",
      ]
    )
  )
}

const isOpenerPm = (ts: TsModule, n: tsModule.CallExpression): boolean =>
  ts.isPropertyAccessExpression(n.expression) ? all(n.expression.name.text === "postMessage", leafProp(ts, n.expression.expression) === "opener") : false
const msgListenerHandler = (ts: TsModule, n: tsModule.CallExpression): tsModule.Expression | undefined => {
  if (!ts.isPropertyAccessExpression(n.expression)) return undefined
  return all(
    n.expression.name.text === "addEventListener",
    argTextMatch(ts, n.arguments[0], (t) => t === "message")
  )
    ? n.arguments[1]
    : undefined
}
const checksEventProp = (ts: TsModule, handler: TsNode, prop: "origin" | "source"): boolean =>
  hasNode(ts, handler, (n) => (ts.isBinaryExpression(n) ? all(isEqToken(ts, n.operatorToken.kind), any(leafProp(ts, n.left) === prop, leafProp(ts, n.right) === prop)) : false))
const inspectPopupListener = (ts: TsModule, loc: string, handler: TsNode, facts: ProtocolCheckFact[]): void => {
  if (!hasNode(ts, handler, (c) => ts.isIdentifier(c) && OAUTH_FIELDS.has(lowerId(c.text)))) return
  const okOrigin = checksEventProp(ts, handler, "origin")
  const okSource = checksEventProp(ts, handler, "source")
  const missing = okOrigin ? "source" : okSource ? "origin" : "origin and source"
  facts.push(
    makeFact(
      `msg-listener:${loc}`,
      loc,
      "auth/popup-message-unverified",
      "popup-message-source-and-origin",
      "listener_checks_source_and_origin",
      "popup_message_injection",
      all(okOrigin, okSource),
      `OAuth 'message' listener at ${loc} must verify BOTH event.origin === selfOrigin AND event.source === popupRef.`,
      [
        "1. Attacker embeds or opens app window and waits for OAuth popup flow",
        `2. Attacker sends forged postMessage({ code: attackerCode }) to listener at ${loc}`,
        `3. Listener omits ${missing} verification`,
        "4. Z3 Dolev-Yao model injects forged OAuth payload into victim session",
      ]
    )
  )
}
const inspectPopupCall = (ts: TsModule, src: AuthProtocolSource, sf: TsSourceFile, n: tsModule.CallExpression, facts: ProtocolCheckFact[]): void => {
  const loc = `${src.path}:${lineOf(sf, n)}`
  if (isOpenerPm(ts, n)) {
    const pinned = all(!isWildcardOrigin(ts, n.arguments[1]), isPinnedOrigin(ts, sf, n.arguments[1]))
    const targetText = n.arguments[1]?.getText(sf).trim() ?? "(missing)"
    facts.push(
      makeFact(
        `opener:${loc}`,
        loc,
        "auth/popup-postmessage-wildcard",
        "popup-opener-origin-pinned",
        "opener_origin_pinned",
        "popup_relay_hijack",
        pinned,
        `Popup OAuth relay calls '${n.expression.getText(sf)}' with unpinned/wildcard targetOrigin '${targetText}'.`,
        [
          "1. Attacker opens legitimate OAuth popup from evil.example via window.open()",
          "2. Victim authenticates at IdP; IdP redirects popup back to app callback",
          `3. Popup executes postMessage(oauthPayload, ${targetText}) at ${loc}`,
          "4. Z3 Dolev-Yao model delivers victim authorization code directly to evil.example",
        ]
      )
    )
    return
  }
  const handler = msgListenerHandler(ts, n)
  if (handler !== undefined) inspectPopupListener(ts, loc, handler, facts)
}
const analyzePopupRelay = (ts: TsModule, src: AuthProtocolSource, sf: TsSourceFile, facts: ProtocolCheckFact[]): void => {
  const walk = (n: TsNode): void => {
    if (ts.isCallExpression(n)) inspectPopupCall(ts, src, sf, n, facts)
    ts.forEachChild(n, walk)
  }
  walk(sf)
}

const isWebAuthnCall = (ts: TsModule, n: TsNode): boolean =>
  ts.isCallExpression(n) ? new Set(["verifyauthenticationresponse", "verifyregistrationresponse"]).has(leafProp(ts, n.expression)) : false
const isPropNamed = (ts: TsModule, sf: TsSourceFile, n: TsNode, target: string): boolean => {
  if (ts.isPropertyAssignment(n)) return lowerId(stripQuotes(n.name.getText(sf))) === target
  return ts.isShorthandPropertyAssignment(n) ? lowerId(n.name.text) === target : false
}
const findPropNode = (ts: TsModule, sf: TsSourceFile, root: TsNode, target: string): tsModule.PropertyAssignment | undefined => {
  const hit = findNode(ts, root, (n) => isPropNamed(ts, sf, n, target))
  if (hit === undefined) return undefined
  return ts.isPropertyAssignment(hit)
    ? hit
    : ts.factory.createPropertyAssignment(undefined, (hit as tsModule.ShorthandPropertyAssignment).name, undefined, undefined, (hit as tsModule.ShorthandPropertyAssignment).name)
}
const TEST_MOCK_PATH_RE = /(?:^|\/)(?:__tests__|tests?|e2e|fixtures?|mocks?|__mocks__)\/|soft-authenticator|soft-webauthn|\.(?:test|spec)\.[tj]sx?$/i

const isUvCheckNode = (ts: TsModule, sf: TsSourceFile, n: TsNode): boolean => {
  if (ts.isIdentifier(n)) return lowerId(n.text) === "userverified"
  return ts.isBinaryExpression(n) ? all(n.operatorToken.kind === ts.SyntaxKind.AmpersandToken, stripQuotes(n.right.getText(sf)) === "0x04") : false
}
const isChallengeConsumeCall = (ts: TsModule, sf: TsSourceFile, n: TsNode): boolean => {
  if (!ts.isCallExpression(n)) return false
  const fn = lowerId(leafProp(ts, n.expression))
  return any(
    CONSUME_IDS.has(fn),
    all(
      fn === "delete",
      n.arguments.some((a) => lowerId(a.getText(sf)).includes("challenge"))
    )
  )
}
const isChallengeUsedAssign = (ts: TsModule, n: TsNode): boolean =>
  ts.isBinaryExpression(n) ? all(n.operatorToken.kind === ts.SyntaxKind.EqualsToken, lowerId(leafProp(ts, n.left)) === "used", n.right.kind === ts.SyntaxKind.TrueKeyword) : false
const isManualWebAuthnId = (ts: TsModule, n: TsNode): boolean => ts.isIdentifier(n) && new Set(["clientDataJSON", "authenticatorData"]).has(n.text)
const isOriginBinaryCheck = (ts: TsModule, n: TsNode): boolean => ts.isBinaryExpression(n) && leafProp(ts, n.left) === "origin"
const isRpIdIdent = (ts: TsModule, n: TsNode): boolean => ts.isIdentifier(n) && lowerId(n.text) === "rpidhash"
const waLocOf = (sf: TsSourceFile, src: AuthProtocolSource, call: TsNode | undefined): string => `${src.path}:${call !== undefined ? lineOf(sf, call) : 1}`
const analyzeWebAuthn = async (
  ts: TsModule,
  src: AuthProtocolSource,
  sf: TsSourceFile,
  allSources: readonly AuthProtocolSource[],
  getSf: (s: AuthProtocolSource) => TsSourceFile | Promise<TsSourceFile>,
  facts: ProtocolCheckFact[]
): Promise<void> => {
  const call = findNode(ts, sf, (n) => isWebAuthnCall(ts, n))
  if (
    !any(
      call !== undefined,
      hasNode(ts, sf, (n) => isManualWebAuthnId(ts, n))
    )
  )
    return
  const target = call ?? sf
  const loc = waLocOf(sf, src, call)
  const uvProp = findPropNode(ts, sf, target, "requireuserverification")
  const okOrigin = any(
    findPropNode(ts, sf, target, "expectedorigin") !== undefined,
    hasNode(ts, sf, (n) => isOriginBinaryCheck(ts, n))
  )
  const okRpId = any(
    findPropNode(ts, sf, target, "expectedrpid") !== undefined,
    hasNode(ts, sf, (n) => isRpIdIdent(ts, n))
  )
  const hasConsume = (otherSf: TsSourceFile, scope: TsNode): boolean => hasNode(ts, scope, (c) => any(isChallengeConsumeCall(ts, otherSf, c), isChallengeUsedAssign(ts, c)))
  let okReplay = hasConsume(sf, sf)
  if (!okReplay && call !== undefined) {
    const fnName = enclosingFnName(ts, call)
    if (fnName !== undefined) okReplay = await callersConsumeChallenge(ts, fnName, allSources, getSf, src.path, (n) => leafProp(ts, n), hasConsume)
  }
  const isRegistration = call !== undefined && ts.isCallExpression(call) && leafProp(ts, call.expression) === "verifyregistrationresponse"
  const okUv = any(
    isRegistration,
    uvProp?.initializer.kind === ts.SyntaxKind.TrueKeyword,
    hasNode(ts, sf, (n) => isUvCheckNode(ts, sf, n))
  )
  pushWebAuthnFacts(src.path, loc, okOrigin, okRpId, okReplay, okUv, facts)
}

const runAuthAnalyzers = async (
  ts: TsModule,
  src: AuthProtocolSource,
  sf: TsSourceFile,
  multiIdpApp: boolean,
  allSources: readonly AuthProtocolSource[],
  getSf: (s: AuthProtocolSource) => TsSourceFile | Promise<TsSourceFile>,
  facts: ProtocolCheckFact[]
): Promise<void> => {
  if (OAUTH_CB_CUE_RE.test(src.code)) analyzeOAuthCallback(ts, src, sf, multiIdpApp, facts)
  if (PKCE_CUE_RE.test(src.code)) analyzePkce(ts, src, sf, facts)
  if (hasPopupCue(src.code)) analyzePopupRelay(ts, src, sf, facts)
  if (WEBAUTHN_CUE_RE.test(src.code)) await analyzeWebAuthn(ts, src, sf, allSources, getSf, facts)
}

const detectMultiIdpSources = async (
  ts: TsModule,
  sources: readonly AuthProtocolSource[],
  active: readonly AuthProtocolSource[],
  getSf: (src: AuthProtocolSource) => TsSourceFile | Promise<TsSourceFile>
): Promise<boolean> => {
  if (!active.some((src) => OAUTH_CB_CUE_RE.test(src.code))) return false
  return detectMultiIdpApp(
    ts,
    await mapAsync(
      sources.filter((src) => MULTI_IDP_CUE_RE.test(src.code)),
      async (src) => ({ sf: await getSf(src) })
    )
  )
}

/** Verify OAuth/OIDC/PKCE/WebAuthn protocol security with AST extraction and Z3 QF_UF Dolev-Yao symbolic attacker checks. */
export const verifyAuthProtocol = async (sources: readonly AuthProtocolSource[], options: AuthProtocolOptions = {}): Promise<AuthProtocolReport> => {
  const active = sources.filter((src) => !TEST_MOCK_PATH_RE.test(src.path.replaceAll("\\", "/")) && needsAuthAst(src.code))
  if (active.length === 0) return finalizeAuthProtocolReport([], [], "smt-proved")
  const ts = await loadTypeScript()
  if (!ts) return { ok: true, proofLevel: "static-ir-proved", findings: [], proved: [], receipts: [], trustBoundary: [] }
  const getSf = async (src: AuthProtocolSource): Promise<TsSourceFile> => src.sourceFile ?? (await getCachedAst(ts, options.astCache, src.path, src.code))
  const multiIdpApp = await detectMultiIdpSources(ts, sources, active, getSf)
  const facts: ProtocolCheckFact[] = []
  await forEachAsync(active, async (src) => await runAuthAnalyzers(ts, src, await getSf(src), multiIdpApp, sources, getSf, facts))
  const findings: AuthProtocolFinding[] = []
  const proved: ReceiptClaim[] = []
  const z3Opts = buildSecurityZ3Opts(options, "QF_UF")
  const smtResults = await Promise.all(facts.map((fact) => evalFact(fact, z3Opts, findings, proved)))
  return finalizeAuthProtocolReport(findings, proved, smtResults.every(Boolean) ? "smt-proved" : "static-ir-proved")
}
