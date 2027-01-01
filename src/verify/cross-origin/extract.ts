// P21 AST extractor distinguishing Window.postMessage from Worker/MessagePort/BroadcastChannel and extracting origin guards and iframe sandboxes.
import type { IframeSpec, OAuthTraceEvent, OriginGuardSpec, OutboundPostMessageCall, WebAuthnEvent } from "../../check/postmessage/index"
import { getCachedAst, lineOf, unwrapExpr as unwrap, type SharedAstCache, type TsModule } from "../ast-utils"
import { WORKER_SELF_IDS, isWorkerGlobalScopeModule } from "./worker-scope"

export type { TsModule }

export interface ExtractedOriginGuard {
  readonly location: string
  readonly spec?: OriginGuardSpec
  readonly inconclusiveReason?: string
}

export interface ExtractedIframe {
  readonly location: string
  readonly spec?: IframeSpec
  readonly inconclusiveReason?: string
}

export interface ExtractedSourceCrossOrigin {
  readonly guards: readonly ExtractedOriginGuard[]
  readonly outboundWindowCalls: readonly OutboundPostMessageCall[]
  readonly ignoredNonWindowCalls: readonly string[]
  readonly iframes: readonly ExtractedIframe[]
  readonly oauthEvents: readonly OAuthTraceEvent[]
  readonly webauthnEvents: readonly WebAuthnEvent[]
}

const NON_WINDOW_TYPES = new Set(["Worker", "SharedWorker", "ServiceWorker", "MessagePort", "BroadcastChannel", "Client", "WindowClient"])
const NON_WINDOW_CTORS = new Set(["Worker", "SharedWorker", "MessageChannel", "BroadcastChannel"])

const getTypeNameText = (ts: TsModule, typeNode: import("../../lang/ts").TypeNode | undefined): string =>
  typeNode !== undefined && ts.isTypeReferenceNode(typeNode) && ts.isIdentifier(typeNode.typeName) ? typeNode.typeName.text : ""

const collectNonWindowReceivers = (ts: TsModule, sf: import("../../lang/ts").SourceFile): Set<string> => {
  const nonWindow = new Set<string>()
  const visit = (node: import("../../lang/ts").Node): void => {
    if (ts.isVariableDeclaration(node) && ts.isIdentifier(node.name)) {
      if (NON_WINDOW_TYPES.has(getTypeNameText(ts, node.type))) nonWindow.add(node.name.text)
      if (node.initializer !== undefined) {
        const init = unwrap(ts, node.initializer)
        if (ts.isNewExpression(init) && ts.isIdentifier(init.expression) && NON_WINDOW_CTORS.has(init.expression.text)) {
          nonWindow.add(node.name.text)
        }
        if (ts.isPropertyAccessExpression(init) && (init.name.text === "port1" || init.name.text === "port2")) {
          nonWindow.add(node.name.text)
        }
        if (ts.isPropertyAccessExpression(init) && init.name.text === "controller" && /serviceWorker/i.test(init.expression.getText(sf))) {
          nonWindow.add(node.name.text)
        }
      }
    }
    if (ts.isParameter(node) && ts.isIdentifier(node.name)) {
      if (NON_WINDOW_TYPES.has(getTypeNameText(ts, node.type))) nonWindow.add(node.name.text)
    }
    ts.forEachChild(node, visit)
  }
  visit(sf)
  return nonWindow
}

const isNonWindowReceiver = (ts: TsModule, expr: import("../../lang/ts").Expression, nonWindowIds: ReadonlySet<string>): boolean => {
  const inner = unwrap(ts, expr)
  if (ts.isIdentifier(inner)) return nonWindowIds.has(inner.text)
  if (ts.isPropertyAccessExpression(inner)) {
    if (inner.name.text === "port1" || inner.name.text === "port2") return true
    if (ts.isIdentifier(inner.expression) && nonWindowIds.has(inner.expression.text)) return true
    if (/serviceWorker\.controller$/i.test(inner.getText())) return true
  }
  if (ts.isNewExpression(inner) && ts.isIdentifier(inner.expression) && NON_WINDOW_CTORS.has(inner.expression.text)) return true
  return false
}

const extractStringArray = (ts: TsModule, expr: import("../../lang/ts").Expression): string[] | undefined => {
  const inner = unwrap(ts, expr)
  if (!ts.isArrayLiteralExpression(inner)) return undefined
  const out: string[] = []
  for (const el of inner.elements) {
    if (!ts.isStringLiteral(el) && !ts.isNoSubstitutionTemplateLiteral(el)) return undefined
    out.push(el.text)
  }
  return out
}

const isOriginExpr = (exprText: string): boolean => /(?:^|\.)origin$/.test(exprText.trim())

interface PolarizedOriginGuard {
  readonly spec: OriginGuardSpec
  readonly negated: boolean
}

const originValuesOf = (spec: OriginGuardSpec): readonly string[] | undefined => (spec.kind === "exact" ? [spec.value] : spec.kind === "allowlist" ? spec.values : undefined)

const stmtAlwaysTerminates = (ts: TsModule, stmt: import("../../lang/ts").Statement): boolean =>
  ts.isReturnStatement(stmt) || ts.isThrowStatement(stmt) || (ts.isBlock(stmt) && stmt.statements.some((s) => ts.isReturnStatement(s) || ts.isThrowStatement(s)))

const findDominatingOriginGuard = (
  ts: TsModule,
  sf: import("../../lang/ts").SourceFile,
  handler: import("../../lang/ts").FunctionLikeDeclarationBase
): OriginGuardSpec | undefined => {
  if (handler.body === undefined || !ts.isBlock(handler.body)) return undefined
  const p0 = handler.parameters[0]?.name
  const evParam = p0 !== undefined && ts.isIdentifier(p0) ? p0.text : undefined
  const usesPayload = (root: import("../../lang/ts").Node): boolean => {
    if (evParam === undefined) return false
    let used = false
    const walk = (n: import("../../lang/ts").Node): void => {
      if (used || ts.isFunctionLike(n)) return
      if (ts.isPropertyAccessExpression(n) && ts.isIdentifier(n.expression) && n.expression.text === evParam) {
        if (n.name.text !== "origin") used = true
        return
      }
      if (ts.isElementAccessExpression(n) && ts.isIdentifier(n.expression) && n.expression.text === evParam) {
        used = true
        return
      }
      if (ts.isVariableDeclaration(n) && n.initializer && ts.isIdentifier(n.initializer) && n.initializer.text === evParam) {
        used = true
        return
      }
      if (ts.isCallExpression(n) && n.arguments.some((a) => ts.isIdentifier(a) && a.text === evParam)) {
        used = true
        return
      }
      ts.forEachChild(n, walk)
    }
    walk(root)
    return used
  }
  const stmts = handler.body.statements
  for (let i = 0; i < stmts.length; i += 1) {
    const stmt = stmts[i]!
    if (ts.isIfStatement(stmt)) {
      if (usesPayload(stmt.expression)) return undefined
      const res = extractOriginGuardWithPolarity(ts, sf, stmt.expression)
      if (res !== undefined) {
        const isExit = stmtAlwaysTerminates(ts, stmt.thenStatement)
        const restClean = stmts.slice(i + 1).every((s) => !usesPayload(s))
        if (res.negated && isExit && !usesPayload(stmt.thenStatement)) return res.spec
        if (!res.negated && !isExit && restClean && (stmt.elseStatement === undefined || !usesPayload(stmt.elseStatement))) return res.spec
        if (res.negated && !isExit && restClean && !usesPayload(stmt.thenStatement)) return res.spec
      }
    }
    if (usesPayload(stmt)) return undefined
  }
  return undefined
}

const extractOriginGuardWithPolarity = (ts: TsModule, sf: import("../../lang/ts").SourceFile, expr: import("../../lang/ts").Expression): PolarizedOriginGuard | undefined => {
  const inner = unwrap(ts, expr)
  if (ts.isPrefixUnaryExpression(inner) && inner.operator === ts.SyntaxKind.ExclamationToken) {
    const sub = extractOriginGuardWithPolarity(ts, sf, inner.operand)
    return sub !== undefined ? { spec: sub.spec, negated: !sub.negated } : undefined
  }
  if (ts.isBinaryExpression(inner)) {
    const op = inner.operatorToken.kind
    const isEq = op === ts.SyntaxKind.EqualsEqualsEqualsToken || op === ts.SyntaxKind.EqualsEqualsToken
    const isNeq = op === ts.SyntaxKind.ExclamationEqualsEqualsToken || op === ts.SyntaxKind.ExclamationEqualsToken
    if (isEq || isNeq) {
      const leftText = inner.left.getText(sf)
      const rightText = inner.right.getText(sf)
      if (isOriginExpr(leftText) && (ts.isStringLiteral(inner.right) || ts.isNoSubstitutionTemplateLiteral(inner.right))) {
        return { spec: { kind: "exact", value: inner.right.text }, negated: isNeq }
      }
      if (isOriginExpr(rightText) && (ts.isStringLiteral(inner.left) || ts.isNoSubstitutionTemplateLiteral(inner.left))) {
        return { spec: { kind: "exact", value: inner.left.text }, negated: isNeq }
      }
    }
    if (op === ts.SyntaxKind.BarBarToken) {
      const l = extractOriginGuardWithPolarity(ts, sf, inner.left)
      const r = extractOriginGuardWithPolarity(ts, sf, inner.right)
      if (l === undefined || r === undefined) return undefined
      if (!l.negated && !r.negated) {
        const lv = originValuesOf(l.spec)
        const rv = originValuesOf(r.spec)
        if (lv !== undefined && rv !== undefined) {
          return { spec: { kind: "allowlist", values: [...lv, ...rv] }, negated: false }
        }
      }
      return undefined
    }
    if (op === ts.SyntaxKind.AmpersandAmpersandToken) {
      const l = extractOriginGuardWithPolarity(ts, sf, inner.left)
      const r = extractOriginGuardWithPolarity(ts, sf, inner.right)
      if (l !== undefined && r !== undefined) {
        if (l.negated && r.negated) {
          const lv = originValuesOf(l.spec)
          const rv = originValuesOf(r.spec)
          if (lv !== undefined && rv !== undefined) {
            return { spec: { kind: "allowlist", values: [...lv, ...rv] }, negated: true }
          }
        }
        return undefined
      }
      if (l !== undefined && !l.negated) return l
      if (r !== undefined && !r.negated) return r
      return undefined
    }
  }
  if (ts.isCallExpression(inner) && ts.isPropertyAccessExpression(inner.expression)) {
    const method = inner.expression.name.text
    const recvText = inner.expression.expression.getText(sf)
    const arg0 = inner.arguments[0]
    if (arg0 !== undefined) {
      if (isOriginExpr(recvText) && (ts.isStringLiteral(arg0) || ts.isNoSubstitutionTemplateLiteral(arg0))) {
        if (method === "includes") return { spec: { kind: "includes", substring: arg0.text }, negated: false }
        if (method === "startsWith") return { spec: { kind: "startsWith", prefix: arg0.text }, negated: false }
        if (method === "endsWith") return { spec: { kind: "endsWith", suffix: arg0.text }, negated: false }
      }
      if (method === "includes" && isOriginExpr(arg0.getText(sf))) {
        const arr = extractStringArray(ts, inner.expression.expression)
        if (arr !== undefined) return { spec: { kind: "allowlist", values: arr }, negated: false }
      }
      if (method === "test" && isOriginExpr(arg0.getText(sf)) && ts.isRegularExpressionLiteral(inner.expression.expression)) {
        const lit = inner.expression.expression.text
        const lastSlash = lit.lastIndexOf("/")
        const pattern = lastSlash > 0 ? lit.slice(1, lastSlash) : lit
        return { spec: { kind: "regex", pattern }, negated: false }
      }
    }
  }
  return undefined
}

const WINDOW_RECEIVERS = new Set(["window", "globalThis", "self", "parent", "top", "opener"])

const isWindowMessageReceiver = (ts: TsModule, expr: import("../../lang/ts").Expression): boolean => {
  const inner = unwrap(ts, expr)
  if (ts.isIdentifier(inner)) return WINDOW_RECEIVERS.has(inner.text)
  if (ts.isPropertyAccessExpression(inner)) {
    const prop = inner.name.text
    if (prop === "contentWindow") return true
    const base = unwrap(ts, inner.expression)
    if (ts.isIdentifier(base) && WINDOW_RECEIVERS.has(base.text) && (prop === "parent" || prop === "top" || prop === "opener" || prop === "window")) {
      return true
    }
  }
  if (ts.isElementAccessExpression(inner)) {
    const base = unwrap(ts, inner.expression)
    if (ts.isIdentifier(base) && base.text === "frames") return true
    if (ts.isPropertyAccessExpression(base) && ts.isIdentifier(base.expression) && WINDOW_RECEIVERS.has(base.expression.text) && base.name.text === "frames") {
      return true
    }
  }
  return false
}

const isMessageListener = (ts: TsModule, node: import("../../lang/ts").CallExpression): import("../../lang/ts").FunctionLikeDeclarationBase | undefined => {
  const isBare = ts.isIdentifier(node.expression) && node.expression.text === "addEventListener"
  const isWindowProp = ts.isPropertyAccessExpression(node.expression) && node.expression.name.text === "addEventListener" && isWindowMessageReceiver(ts, node.expression.expression)
  if (!isBare && !isWindowProp) return undefined
  const ev = node.arguments[0]
  const handler = node.arguments[1]
  if (ev === undefined || handler === undefined) return undefined
  if (!ts.isStringLiteral(ev) || ev.text !== "message") return undefined
  if (ts.isArrowFunction(handler) || ts.isFunctionExpression(handler)) return handler
  return undefined
}

const NAV_CALL_NAMES = new Set(["fetch", "redirect", "open", "assign", "replace"])

const isInUrlOrNavContext = (ts: TsModule, node: import("../../lang/ts").Node): boolean => {
  let cur: import("../../lang/ts").Node = node
  let parent = cur.parent
  while (parent !== undefined) {
    if (
      ts.isParenthesizedExpression(parent) ||
      ts.isAsExpression(parent) ||
      ts.isNonNullExpression(parent) ||
      ts.isSatisfiesExpression(parent) ||
      ts.isConditionalExpression(parent) ||
      (ts.isBinaryExpression(parent) && parent.operatorToken.kind === ts.SyntaxKind.PlusToken)
    ) {
      cur = parent
      parent = cur.parent
      continue
    }
    if (ts.isCallExpression(parent) && parent.arguments.includes(cur as import("../../lang/ts").Expression)) {
      const callee = parent.expression
      if (ts.isIdentifier(callee) && NAV_CALL_NAMES.has(callee.text)) return true
      if (ts.isPropertyAccessExpression(callee)) {
        const method = callee.name.text
        const recv = unwrap(ts, callee.expression)
        const recvName = ts.isIdentifier(recv) ? recv.text : ts.isPropertyAccessExpression(recv) ? recv.name.text : ""
        if (method === "open" && (recvName === "window" || recvName === "globalThis" || recvName === "self")) return true
        if ((method === "assign" || method === "replace") && recvName === "location") return true
        if (method === "fetch" && (recvName === "window" || recvName === "globalThis" || recvName === "self")) return true
      }
      return false
    }
    if (ts.isNewExpression(parent) && ts.isIdentifier(parent.expression) && (parent.expression.text === "URL" || parent.expression.text === "URLSearchParams")) {
      return true
    }
    if (ts.isBinaryExpression(parent) && parent.operatorToken.kind === ts.SyntaxKind.EqualsToken && parent.right === cur) {
      const lhs = unwrap(ts, parent.left)
      if (ts.isPropertyAccessExpression(lhs) && lhs.name.text === "href") return true
      if (ts.isIdentifier(lhs) && lhs.text === "location") return true
      if (ts.isPropertyAccessExpression(lhs) && lhs.name.text === "location") return true
    }
    if (
      ts.isJsxExpression(parent) &&
      parent.parent !== undefined &&
      ts.isJsxAttribute(parent.parent) &&
      ts.isIdentifier(parent.parent.name) &&
      parent.parent.name.text === "href"
    ) {
      return true
    }
    if (ts.isJsxAttribute(parent) && ts.isIdentifier(parent.name) && parent.name.text === "href") return true
    return false
  }
  return false
}

const isOAuthAuthorizeUrlLiteral = (ts: TsModule, node: import("../../lang/ts").StringLiteral | import("../../lang/ts").NoSubstitutionTemplateLiteral): boolean => {
  if (!node.text.includes("response_type=code")) return false
  const trimmed = node.text.trim()
  if (!/[?&]response_type=code(?:&|$)/.test(trimmed)) return false
  return /^https?:\/\/\S+$/i.test(trimmed) || isInUrlOrNavContext(ts, node)
}

const extractIframe = (ts: TsModule, sf: import("../../lang/ts").SourceFile, path: string, el: import("../../lang/ts").JsxOpeningLikeElement): ExtractedIframe => {
  const loc = `${path}:${lineOf(sf, el.getStart(sf))}`
  let sandboxTokens: string[] | undefined
  let hasSandboxAttr = false
  let trustedOrigin = false
  let inconclusiveReason: string | undefined

  const splitTokens = (s: string): string[] => (s.trim().length === 0 ? [] : s.trim().split(/\s+/))
  for (const attr of el.attributes.properties) {
    if (ts.isJsxSpreadAttribute(attr)) {
      inconclusiveReason = `iframe spreads dynamic props (${attr.expression.getText(sf)}); sandbox cannot be proved statically.`
      continue
    }
    const name = ts.isIdentifier(attr.name) ? attr.name.text : attr.name.getText(sf)
    if (name === "src" && attr.initializer !== undefined && ts.isStringLiteral(attr.initializer)) {
      trustedOrigin = attr.initializer.text.startsWith("/") && !attr.initializer.text.startsWith("//")
    }
    if (name !== "sandbox") continue
    hasSandboxAttr = true
    if (attr.initializer === undefined) sandboxTokens = []
    else if (ts.isStringLiteral(attr.initializer)) sandboxTokens = splitTokens(attr.initializer.text)
    else if (ts.isJsxExpression(attr.initializer) && attr.initializer.expression !== undefined) {
      const inner = unwrap(ts, attr.initializer.expression)
      if (ts.isStringLiteral(inner) || ts.isNoSubstitutionTemplateLiteral(inner)) sandboxTokens = splitTokens(inner.text)
      else inconclusiveReason = `Dynamic iframe sandbox expression "${inner.getText(sf)}" cannot be resolved statically.`
    }
  }
  return inconclusiveReason !== undefined
    ? { location: loc, inconclusiveReason }
    : { location: loc, spec: { id: loc, trustedOrigin, ...(hasSandboxAttr ? { sandbox: sandboxTokens ?? [] } : {}) } }
}

/** Extract P21 postMessage guards, outbound calls, iframe sandboxes, OAuth PKCE, and WebAuthn traces from a TS/TSX file. */
export const extractCrossOriginFromSource = async (
  ts: TsModule,
  path: string,
  code: string,
  sourceFile?: import("../../lang/ts").SourceFile,
  astCache?: SharedAstCache
): Promise<ExtractedSourceCrossOrigin> => {
  const sf = sourceFile ?? (await getCachedAst(ts, astCache, path, code))
  const nonWindowIds = collectNonWindowReceivers(ts, sf)
  const isWorkerScope = isWorkerGlobalScopeModule(ts, sf)

  const guards: ExtractedOriginGuard[] = []
  const outboundWindowCalls: OutboundPostMessageCall[] = []
  const ignoredNonWindowCalls: string[] = []
  const iframes: ExtractedIframe[] = []
  const oauthEvents: OAuthTraceEvent[] = []
  const webauthnEvents: WebAuthnEvent[] = []

  const getPropKey = (name: import("../../lang/ts").PropertyName): string =>
    ts.isIdentifier(name) || ts.isStringLiteral(name) || ts.isNumericLiteral(name) ? name.text : name.getText(sf).replace(/['"]/g, "")

  const getObjProp = (obj: import("../../lang/ts").ObjectLiteralExpression, key: string): import("../../lang/ts").Expression | undefined => {
    const found = obj.properties.find((prop) => ts.isPropertyAssignment(prop) && getPropKey(prop.name) === key)
    return found !== undefined && ts.isPropertyAssignment(found) ? found.initializer : undefined
  }
  const readObjPropStr = (obj: import("../../lang/ts").ObjectLiteralExpression, key: string): string | undefined => {
    const init = getObjProp(obj, key)
    return init !== undefined && (ts.isStringLiteral(init) || ts.isNoSubstitutionTemplateLiteral(init)) ? init.text : undefined
  }
  const readObjPropBool = (obj: import("../../lang/ts").ObjectLiteralExpression, key: string): boolean | undefined => {
    const k = getObjProp(obj, key)?.kind
    return k === ts.SyntaxKind.TrueKeyword ? true : k === ts.SyntaxKind.FalseKeyword ? false : undefined
  }

  const pushOutbound = (loc: string, targetArg: import("../../lang/ts").Expression | undefined, argCount: number, isWorker = false): void => {
    if (targetArg === undefined) outboundWindowCalls.push({ location: loc, targetOrigin: "", validatedOrigin: false, argCount, isWorker })
    else if (ts.isStringLiteral(targetArg) || ts.isNoSubstitutionTemplateLiteral(targetArg))
      outboundWindowCalls.push({ location: loc, targetOrigin: targetArg.text, validatedOrigin: targetArg.text !== "*", argCount, isWorker })
    else outboundWindowCalls.push({ location: loc, targetOrigin: targetArg.getText(sf), validatedOrigin: false, argCount, isWorker })
  }

  const visit = (node: import("../../lang/ts").Node): void => {
    if (ts.isJsxSelfClosingElement(node) || ts.isJsxOpeningElement(node)) {
      if (ts.isIdentifier(node.tagName) && node.tagName.text === "iframe") {
        iframes.push(extractIframe(ts, sf, path, node))
      }
    }

    if (ts.isCallExpression(node)) {
      // 1. message listener origin guard extraction (guard must dominate payload uses)
      const handler = isMessageListener(ts, node)
      if (handler !== undefined && handler.body !== undefined) {
        const loc = `${path}:${lineOf(sf, handler.getStart(sf))}`
        const foundGuard = findDominatingOriginGuard(ts, sf, handler)
        guards.push(
          foundGuard !== undefined ? { location: loc, spec: foundGuard } : { location: loc, inconclusiveReason: "message event listener has no dominating event.origin guard." }
        )
      }

      // 2. Outbound postMessage distinguishing Window vs Worker/MessagePort/BroadcastChannel
      if (ts.isPropertyAccessExpression(node.expression) && node.expression.name.text === "postMessage") {
        const loc = `${path}:${lineOf(sf, node.getStart(sf))}`
        const recvText = node.expression.expression.getText(sf)
        const isExplicitWindow = /^(?:window|globalThis|parent|top|opener|frames\[.+\]|.+\.contentWindow)$/.test(recvText)
        const isWorkerSelfCall = isWorkerScope && WORKER_SELF_IDS.has(recvText)
        const targetArg = node.arguments[1]
        if (isNonWindowReceiver(ts, node.expression.expression, nonWindowIds) || isWorkerSelfCall || (targetArg === undefined && !isExplicitWindow)) ignoredNonWindowCalls.push(loc)
        else pushOutbound(loc, targetArg, node.arguments.length, false)
      }

      // 3. OAuth URLSearchParams / authorize / tokenExchange hints
      if (ts.isStringLiteral(node.expression) === false && node.arguments[0] !== undefined && ts.isObjectLiteralExpression(node.arguments[0])) {
        const cname = node.expression.getText(sf)
        const obj = node.arguments[0]
        if (/authorizeOAuth|startOAuth|buildAuthorizeUrl/.test(cname)) {
          const state = readObjPropStr(obj, "state") ?? ""
          const challenge = readObjPropStr(obj, "codeChallenge") ?? readObjPropStr(obj, "code_challenge")
          const methodRaw = readObjPropStr(obj, "codeChallengeMethod") ?? readObjPropStr(obj, "code_challenge_method")
          const method = methodRaw === "S256" || methodRaw === "plain" ? methodRaw : undefined
          oauthEvents.push({
            kind: "authorize",
            state,
            location: `${path}:${lineOf(sf, node.getStart(sf))}`,
            ...(challenge !== undefined ? { codeChallenge: challenge } : {}),
            ...(method !== undefined ? { codeChallengeMethod: method } : {}),
          })
        } else if (/verifyWebAuthn|assertWebAuthn/.test(cname)) {
          const challenge = readObjPropStr(obj, "challenge") ?? ""
          const rpId = readObjPropStr(obj, "rpId") ?? ""
          const origin = readObjPropStr(obj, "origin")
          const userVerified = readObjPropBool(obj, "userVerified")
          webauthnEvents.push({ kind: "challenge", challenge, rpId })
          webauthnEvents.push({
            kind: "assertion",
            challenge,
            rpId,
            ...(origin !== undefined ? { origin } : {}),
            ...(userVerified !== undefined ? { userVerified } : {}),
          })
        }
      }
    }

    // 4. Bare postMessage(...) calls target global Window unless inside a dedicated Worker global scope
    if (ts.isCallExpression(node) && ts.isIdentifier(node.expression) && node.expression.text === "postMessage") {
      const loc = `${path}:${lineOf(sf, node.getStart(sf))}`
      if (isWorkerScope) ignoredNonWindowCalls.push(loc)
      else pushOutbound(loc, node.arguments[1], node.arguments.length, false)
    }

    // 5. Query-string SPA OAuth response_type=code check (URL literals or navigation/fetch expressions only)
    if ((ts.isStringLiteral(node) || ts.isNoSubstitutionTemplateLiteral(node)) && isOAuthAuthorizeUrlLiteral(ts, node)) {
      const qIdx = node.text.indexOf("?")
      const params = new URLSearchParams(qIdx >= 0 ? node.text.slice(qIdx + 1) : node.text)
      const state = params.get("state") ?? ""
      const challenge = params.get("code_challenge") ?? undefined
      const methodRaw = params.get("code_challenge_method")
      const method = methodRaw === "S256" || methodRaw === "plain" ? methodRaw : undefined
      oauthEvents.push({
        kind: "authorize",
        state,
        location: `${path}:${lineOf(sf, node.getStart(sf))}`,
        ...(challenge !== undefined ? { codeChallenge: challenge } : {}),
        ...(method !== undefined ? { codeChallengeMethod: method } : {}),
      })
    }

    ts.forEachChild(node, visit)
  }

  visit(sf)
  return { guards, outboundWindowCalls, ignoredNonWindowCalls, iframes, oauthEvents, webauthnEvents }
}
