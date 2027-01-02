// Structural detection of Dedicated/Shared/Service Worker global-scope modules (no filename heuristics).
import type { TsModule } from "./extract"

const WORKER_GLOBAL_TYPES_RE = /\b(?:DedicatedWorkerGlobalScope|SharedWorkerGlobalScope|ServiceWorkerGlobalScope|importScripts)\b/
export const WORKER_SELF_IDS = new Set(["self", "globalThis"])

const isOnMessageTarget = (ts: TsModule, lhs: import("../../lang/ts").Expression): boolean =>
  (ts.isIdentifier(lhs) && lhs.text === "onmessage") ||
  (ts.isPropertyAccessExpression(lhs) && lhs.name.text === "onmessage" && ts.isIdentifier(lhs.expression) && WORKER_SELF_IDS.has(lhs.expression.text))

/** Return true when a module uses Worker global scope APIs or message handlers without DOM/JSX access. */
export const isWorkerGlobalScopeModule = (ts: TsModule, sf: import("../../lang/ts").SourceFile): boolean => {
  if (WORKER_GLOBAL_TYPES_RE.test(sf.text)) return true
  let [hasDom, hasHandler] = [false, false]
  const walk = (n: import("../../lang/ts").Node): void => {
    if (hasDom) return
    if (ts.isJsxElement(n) || ts.isJsxSelfClosingElement(n) || ts.isJsxFragment(n)) {
      hasDom = true
      return
    }
    if (ts.isPropertyAccessExpression(n) && ts.isIdentifier(n.expression) && (n.expression.text === "window" || n.expression.text === "document")) {
      hasDom = true
      return
    }
    if (ts.isBinaryExpression(n) && n.operatorToken.kind === ts.SyntaxKind.EqualsToken && isOnMessageTarget(ts, n.left)) hasHandler = true
    if (
      ts.isCallExpression(n) &&
      ts.isPropertyAccessExpression(n.expression) &&
      n.expression.name.text === "addEventListener" &&
      ts.isIdentifier(n.expression.expression) &&
      WORKER_SELF_IDS.has(n.expression.expression.text) &&
      n.arguments[0] !== undefined &&
      ts.isStringLiteral(n.arguments[0]) &&
      n.arguments[0].text === "message"
    )
      hasHandler = true
    ts.forEachChild(n, walk)
  }
  walk(sf)
  return hasHandler && !hasDom
}
