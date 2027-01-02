// Fast keyword and regex pre-filter cues for formal AST/SMT verifiers.
import * as ts from "../lang/ts"
import type { ReactFindingCode } from "./react/types"

export const REACT_CODE_TO_RULE: Readonly<Record<ReactFindingCode, string>> = {
  "hook-slot-conditional": "react/hook-order",
  "hook-slot-aliased-conditional": "react/hook-order",
  "opaque-hook-unmodeled": "react/hook-order",
  "batched-lost-update": "react/lost-updates",
  "missing-effect-dep": "react/effect-termination",
  "async-unmount-race": "react/async-unmount-race",
  "strictmode-resource-leak": "react/strict-mode-idempotency",
  "effect-infinite-loop": "react/effect-termination",
  "effect-cycle-unresolved": "react/effect-termination",
  "use-ref-render-mutation": "react/ref-purity",
  "sync-store-unstable-snapshot": "react/sync-external-store-stability",
  "sync-store-opaque-selector": "react/sync-external-store-stability",
  "missing-context-provider": "react/provider-key-composition",
  "unstable-list-key": "react/unstable-list-key",
  "dynamic-tree-boundary": "react/provider-key-composition",
}

const hasAny = (code: string, needles: readonly string[]): boolean => needles.some((n) => code.includes(n))
const REACT_SIGNALS = ["useState", "useEffect", "useLayoutEffect", "useRef", "useSyncExternalStore", "useContext", "createContext"]
const SIGNAL_APIS = ["createSignal", "createMemo", "createEffect", "$state", "$derived", "signal("]
const CROSS_ORIGIN_CUES = ["postMessage", 'addEventListener("message"', "addEventListener('message'", "<iframe", "window.open"]
const SANITIZER_CUES = ["innerHTML", "outerHTML", "dangerouslySetInnerHTML", "insertAdjacentHTML", "document.write", "DOMPurify", "createPolicy", "createContextualFragment"]

export const hasReactSignal = (code: string): boolean => hasAny(code, REACT_SIGNALS)

export const hasSignalApi = (code: string): boolean => hasAny(code, SIGNAL_APIS)

export const hasCrossOriginCue = (code: string): boolean => hasAny(code, CROSS_ORIGIN_CUES)

export const hasSanitizerCue = (code: string): boolean => hasAny(code, SANITIZER_CUES)

const unwrapCueExpr = (node: ts.Expression): ts.Expression =>
  ts.isParenthesizedExpression(node) || ts.isNonNullExpression(node) || ts.isAsExpression(node) || ts.isSatisfiesExpression(node) ? unwrapCueExpr(node.expression) : node

const hasDynamicElementWrite = async (c: string, filePath = "cue.ts"): Promise<boolean> => {
  if (!c.includes("[") || !c.includes("]") || !c.includes("=")) return false
  const sf = await ts.parseSource(filePath, c)
  let found = false
  const visit = (node: ts.Node): void => {
    if (found) return
    if (ts.isBinaryExpression(node) && node.operatorToken.kind >= ts.SyntaxKind.FirstAssignment && node.operatorToken.kind <= ts.SyntaxKind.LastAssignment) {
      const target = unwrapCueExpr(node.left)
      if (ts.isElementAccessExpression(target) && !ts.isNumericLiteral(unwrapCueExpr(target.argumentExpression))) {
        found = true
        return
      }
    }
    ts.forEachChild(node, visit)
  }
  visit(sf)
  return found
}

export const hasProtoClobberCue = async (c: string, filePath = "cue.ts"): Promise<boolean> =>
  c.includes("__proto__") || c.includes("Object.assign") || (await hasDynamicElementWrite(c, filePath))

export const AGENT_UI_CUE_RE =
  /\b(?:executeTool|runAction|deployAction|requestApproval|confirmAction|hitlApprove|approveAction|setPrivilege|escalatePrivilege)\b|\b(?:callLlm|fetchWeb|searchRag|readWebPage|scrapeUrl|getUntrusted)|from\s+["'](?:openai|@openai\/agents|@anthropic-ai\/sdk|ai|@ai-sdk\/|langchain|@langchain\/|@modelcontextprotocol\/sdk|@google\/generative-ai|@google\/genai|llamaindex|mastra)/

export const TAINT_CUE_RE =
  /(?:console\.(?:log|info|debug|warn|error|trace|dir)|localStorage|sessionStorage|Sentry|analytics|mixpanel|amplitude|posthog|gtag|sendBeacon|location\.(?:assign|replace)|history\.(?:pushState|replaceState)|searchParams\.(?:set|append)|\bfetch\s*\(|axios|\.send\s*\(|target\.value|@screenproof-declassify|@taint|secret|apikey|api_key|privatekey|private_key|password|passwd|pwd|cvv|cvc|creditcard|cardnumber|token|bearer|jwt|authorization|email|\bssn\b|socialsecurity|taxid|nationalid|phone|mobile|telephone|\bdob\b|dateofbirth|birthdate|birthday|address|passport|driverslicense|iban|bankaccount|\bpii\b)/i

export const OCAP_CUE_RE =
  /\b(?:fetch|XMLHttpRequest|WebSocket|EventSource|sendBeacon|localStorage|sessionStorage|indexedDB|eval|Function|open|cookie|clipboard|geolocation|subtle|env|globalThis|window|self|global|Reflect|child_process|node:fs|node:http|node:https|node:net|node:dgram|node:child_process)\b|from\s+["'](?:fs|http|https|net|dgram|child_process)["']/

const BLOCK_TAG_RE = /<(?:div|p|ul|ol|table|section|article|header|footer|main|aside|nav|form|h[1-6]|pre|blockquote)[\s/>]/
export const hasHydrationCue = (code: string, ssrActive: boolean): boolean => {
  if (
    ssrActive &&
    (code.includes("Date.now") ||
      code.includes("new Date") ||
      code.includes("Math.random") ||
      code.includes("randomUUID") ||
      code.includes("window.") ||
      code.includes("document.") ||
      code.includes("localStorage"))
  )
    return true
  const pIdx = code.search(/<p[\s>]/)
  if (pIdx !== -1 && BLOCK_TAG_RE.test(code.slice(pIdx + 2))) return true
  if (code.includes("<table") && code.includes("<tr")) return true
  if (/<li[\s>]/.test(code)) return true
  const aIdx = code.search(/<a[\s>]/)
  if (aIdx !== -1 && /<a[\s>]/.test(code.slice(aIdx + 2))) return true
  const bIdx = code.search(/<button[\s>]/)
  return bIdx !== -1 && /<button[\s>]/.test(code.slice(bIdx + 7))
}

export const hasRenderCostCue = (code: string): boolean => code.includes(".map(") || code.includes(".Provider") || code.includes("React.memo") || code.includes("memo(")

export const isLensMigrationSource = (code: string): boolean =>
  /\bexport\s+(?:const|function)\s+up\b/.test(code) &&
  /\bexport\s+(?:const|function)\s+down\b/.test(code) &&
  /\b(?:type|interface)\s+V1\b/.test(code) &&
  /\b(?:type|interface)\s+V2\b/.test(code)
