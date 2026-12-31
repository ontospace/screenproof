// lemmascript-exempt(io-adapter): P21 AST extractor distinguishing Window.postMessage from Worker/MessagePort/BroadcastChannel and extracting origin guards and iframe sandboxes.
import type { IframeSpec, OAuthTraceEvent, OriginGuardSpec, OutboundPostMessageCall, WebAuthnEvent } from "../../check/postmessage/index"
import { lineOf, parseSourceFile, type TsModule } from "../ast-utils"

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

const unwrap = (ts: TsModule, expr: import("typescript").Expression): import("typescript").Expression => {
  if (ts.isParenthesizedExpression(expr) || ts.isAsExpression(expr) || ts.isNonNullExpression(expr)) return unwrap(ts, expr.expression)
  return expr
}

const collectNonWindowReceivers = (ts: TsModule, sf: import("typescript").SourceFile): Set<string> => {
  const nonWindow = new Set<string>()
  const visit = (node: import("typescript").Node): void => {
    if (ts.isVariableDeclaration(node) && ts.isIdentifier(node.name)) {
      const typeText = node.type?.getText(sf) ?? ""
      if (NON_WINDOW_TYPES.has(typeText)) nonWindow.add(node.name.text)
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
      const typeText = node.type?.getText(sf) ?? ""
      if (NON_WINDOW_TYPES.has(typeText)) nonWindow.add(node.name.text)
    }
    ts.forEachChild(node, visit)
  }
  visit(sf)
  return nonWindow
}

const isNonWindowReceiver = (ts: TsModule, expr: import("typescript").Expression, nonWindowIds: ReadonlySet<string>): boolean => {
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

const extractStringArray = (ts: TsModule, expr: import("typescript").Expression): string[] | undefined => {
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

const stmtAlwaysTerminates = (ts: TsModule, stmt: import("typescript").Statement): boolean => {
  if (ts.isReturnStatement(stmt) || ts.isThrowStatement(stmt)) return true
  if (ts.isBlock(stmt)) return stmt.statements.some((s) => ts.isReturnStatement(s) || ts.isThrowStatement(s))
  return false
}

const extractOriginGuardWithPolarity = (ts: TsModule, sf: import("typescript").SourceFile, expr: import("typescript").Expression): PolarizedOriginGuard | undefined => {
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

const isWindowMessageReceiver = (ts: TsModule, expr: import("typescript").Expression): boolean => {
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

const isMessageListener = (ts: TsModule, node: import("typescript").CallExpression): import("typescript").FunctionLikeDeclarationBase | undefined => {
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

const isInUrlOrNavContext = (ts: TsModule, node: import("typescript").Node): boolean => {
  let cur: import("typescript").Node = node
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
    if (ts.isCallExpression(parent) && parent.arguments.includes(cur as import("typescript").Expression)) {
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

const isOAuthAuthorizeUrlLiteral = (ts: TsModule, node: import("typescript").StringLiteral | import("typescript").NoSubstitutionTemplateLiteral): boolean => {
  const trimmed = node.text.trim()
  if (!/[?&]response_type=code(?:&|$)/.test(trimmed)) return false
  return /^https?:\/\/\S+$/i.test(trimmed) || isInUrlOrNavContext(ts, node)
}

const extractIframe = (ts: TsModule, sf: import("typescript").SourceFile, path: string, el: import("typescript").JsxOpeningLikeElement): ExtractedIframe => {
  const loc = `${path}:${lineOf(sf, el.getStart(sf))}`
  let sandboxTokens: string[] | undefined
  let hasSandboxAttr = false
  let trustedOrigin = false
  let inconclusiveReason: string | undefined

  for (const attr of el.attributes.properties) {
    if (ts.isJsxSpreadAttribute(attr)) {
      inconclusiveReason = `iframe spreads dynamic props (${attr.expression.getText(sf)}); sandbox cannot be proved statically.`
      continue
    }
    const name = attr.name.getText(sf)
    if (name === "src" && attr.initializer !== undefined && ts.isStringLiteral(attr.initializer)) {
      trustedOrigin = attr.initializer.text.startsWith("/") && !attr.initializer.text.startsWith("//")
    }
    if (name === "sandbox") {
      hasSandboxAttr = true
      if (attr.initializer === undefined) {
        sandboxTokens = []
      } else if (ts.isStringLiteral(attr.initializer)) {
        sandboxTokens = attr.initializer.text.trim().length === 0 ? [] : attr.initializer.text.trim().split(/\s+/)
      } else if (ts.isJsxExpression(attr.initializer) && attr.initializer.expression !== undefined) {
        const inner = unwrap(ts, attr.initializer.expression)
        if (ts.isStringLiteral(inner) || ts.isNoSubstitutionTemplateLiteral(inner)) {
          sandboxTokens = inner.text.trim().length === 0 ? [] : inner.text.trim().split(/\s+/)
        } else {
          inconclusiveReason = `Dynamic iframe sandbox expression "${inner.getText(sf)}" cannot be resolved statically.`
        }
      }
    }
  }

  if (inconclusiveReason !== undefined) {
    return { location: loc, inconclusiveReason }
  }
  return {
    location: loc,
    spec: {
      id: loc,
      trustedOrigin,
      ...(hasSandboxAttr ? { sandbox: sandboxTokens ?? [] } : {}),
    },
  }
}

/** Extract P21 postMessage guards, outbound calls, iframe sandboxes, OAuth PKCE, and WebAuthn traces from a TS/TSX file. */
export const extractCrossOriginFromSource = (ts: TsModule, path: string, code: string, sourceFile?: import("typescript").SourceFile): ExtractedSourceCrossOrigin => {
  const sf = sourceFile ?? parseSourceFile(ts, path, code)
  const nonWindowIds = collectNonWindowReceivers(ts, sf)

  const guards: ExtractedOriginGuard[] = []
  const outboundWindowCalls: OutboundPostMessageCall[] = []
  const ignoredNonWindowCalls: string[] = []
  const iframes: ExtractedIframe[] = []
  const oauthEvents: OAuthTraceEvent[] = []
  const webauthnEvents: WebAuthnEvent[] = []

  const readObjPropStr = (obj: import("typescript").ObjectLiteralExpression, key: string): string | undefined => {
    for (const prop of obj.properties) {
      if (ts.isPropertyAssignment(prop) && prop.name.getText(sf).replace(/['"]/g, "") === key) {
        if (ts.isStringLiteral(prop.initializer) || ts.isNoSubstitutionTemplateLiteral(prop.initializer)) return prop.initializer.text
      }
    }
    return undefined
  }

  const readObjPropBool = (obj: import("typescript").ObjectLiteralExpression, key: string): boolean | undefined => {
    for (const prop of obj.properties) {
      if (ts.isPropertyAssignment(prop) && prop.name.getText(sf).replace(/['"]/g, "") === key) {
        if (prop.initializer.kind === ts.SyntaxKind.TrueKeyword) return true
        if (prop.initializer.kind === ts.SyntaxKind.FalseKeyword) return false
      }
    }
    return undefined
  }

  const visit = (node: import("typescript").Node): void => {
    if (ts.isJsxSelfClosingElement(node) || ts.isJsxOpeningElement(node)) {
      if (node.tagName.getText(sf) === "iframe") {
        iframes.push(extractIframe(ts, sf, path, node))
      }
    }

    if (ts.isCallExpression(node)) {
      // 1. message listener origin guard extraction
      const handler = isMessageListener(ts, node)
      if (handler !== undefined && handler.body !== undefined) {
        const loc = `${path}:${lineOf(sf, handler.getStart(sf))}`
        let foundGuard: OriginGuardSpec | undefined
        const searchGuard = (n: import("typescript").Node): void => {
          if (foundGuard !== undefined) return
          if (ts.isIfStatement(n)) {
            const res = extractOriginGuardWithPolarity(ts, sf, n.expression)
            if (res !== undefined) {
              const isExitGuard = stmtAlwaysTerminates(ts, n.thenStatement)
              if ((!res.negated && !isExitGuard) || (res.negated && isExitGuard)) {
                foundGuard = res.spec
                return
              }
            }
          }
          ts.forEachChild(n, searchGuard)
        }
        searchGuard(handler.body)
        guards.push(
          foundGuard !== undefined
            ? { location: loc, spec: foundGuard }
            : { location: loc, inconclusiveReason: "message event listener has no statically recognized event.origin guard." }
        )
      }

      // 2. Outbound postMessage distinguishing Window vs Worker/MessagePort/BroadcastChannel
      if (ts.isPropertyAccessExpression(node.expression) && node.expression.name.text === "postMessage") {
        const loc = `${path}:${lineOf(sf, node.getStart(sf))}`
        const recvText = node.expression.expression.getText(sf)
        const isExplicitWindow = /^(?:window|globalThis|parent|top|opener|frames\[.+\]|.+\.contentWindow)$/.test(recvText)
        const targetArg = node.arguments[1]
        if (isNonWindowReceiver(ts, node.expression.expression, nonWindowIds) || (targetArg === undefined && !isExplicitWindow)) {
          ignoredNonWindowCalls.push(loc)
        } else {
          if (targetArg === undefined) {
            outboundWindowCalls.push({ location: loc, targetOrigin: "", validatedOrigin: false })
          } else if (ts.isStringLiteral(targetArg) || ts.isNoSubstitutionTemplateLiteral(targetArg)) {
            outboundWindowCalls.push({ location: loc, targetOrigin: targetArg.text, validatedOrigin: targetArg.text !== "*" })
          } else {
            outboundWindowCalls.push({ location: loc, targetOrigin: targetArg.getText(sf), validatedOrigin: false })
          }
        }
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

    // 4. Bare postMessage(...) calls target global Window
    if (ts.isCallExpression(node) && ts.isIdentifier(node.expression) && node.expression.text === "postMessage") {
      const loc = `${path}:${lineOf(sf, node.getStart(sf))}`
      const targetArg = node.arguments[1]
      if (targetArg === undefined) {
        outboundWindowCalls.push({ location: loc, targetOrigin: "", validatedOrigin: false })
      } else if (ts.isStringLiteral(targetArg) || ts.isNoSubstitutionTemplateLiteral(targetArg)) {
        outboundWindowCalls.push({ location: loc, targetOrigin: targetArg.text, validatedOrigin: targetArg.text !== "*" })
      } else {
        outboundWindowCalls.push({ location: loc, targetOrigin: targetArg.getText(sf), validatedOrigin: false })
      }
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
