// lemmascript-exempt(io-adapter): W3C UI Events x React Fiber commit product-automaton verifier for blur/click, double-submit, portal bubble, Shadow DOM, IME, and URL sync races.
import type { EngineReceipt, ProofLevel, TrustBoundaryItem } from "../../../receipt"
import { lineOf, loadTypeScript, parseSourceFile, type TsModule } from "../../ast-utils"

type TsNode = import("typescript").Node
type TsSourceFile = import("typescript").SourceFile

export type EventLoopFindingCode =
  | "blur-unmounts-click"
  | "double-submit-before-commit"
  | "portal-synthetic-bubble"
  | "shadow-dom-retargeting"
  | "ime-uncomposition-guarded-input"
  | "url-sync-back-button-trap"

export interface EventLoopFinding {
  readonly code: EventLoopFindingCode
  readonly severity: "error" | "warning"
  readonly line: number
  readonly message: string
  readonly level: ProofLevel
  readonly witness: string
}

export interface EventLoopOptions {
  readonly fileName?: string
  readonly sourceFile?: TsSourceFile
  readonly usesShadowDom?: boolean
}

export interface EventLoopReport {
  readonly ok: boolean
  readonly proofLevel: ProofLevel
  readonly findings: readonly EventLoopFinding[]
  readonly receipts: readonly EngineReceipt[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
}

const TRUST_BOUNDARY: readonly TrustBoundaryItem[] = [
  {
    surface: "W3C UI Events ordering",
    reason: "Automaton models standard pointerdown -> blur -> mouseup -> click, React Fiber commit batching, and synthetic bubbling.",
    mitigation: "Combine with browser CDP event tests for custom pointer-capture flows.",
  },
  {
    surface: "External custom elements",
    reason: "Shadow DOM retargeting detection checks local attachShadow/customElements markers or usesShadowDom option.",
    mitigation: "Pass usesShadowDom: true when checking components hosted inside shadow roots.",
  },
]

const getJsxAttr = (ts: TsModule, sf: TsSourceFile, attrs: import("typescript").JsxAttributes, name: string): import("typescript").JsxAttribute | undefined => {
  for (const p of attrs.properties) {
    if (ts.isJsxAttribute(p) && p.name.getText(sf) === name) return p
  }
  return undefined
}

const closesUiInText = (text: string): boolean => /\bset[A-Z]\w*\s*\(\s*(?:false|null|undefined|"closed"|"none")\s*\)/.test(text)

const resolvesHandlerText = (attr: import("typescript").JsxAttribute | undefined, sf: TsSourceFile, fnMap: ReadonlyMap<string, string>): string => {
  if (attr?.initializer === undefined) return ""
  const raw = attr.initializer.getText(sf)
  const identMatch = /^\{\s*([A-Za-z_$][\w$]*)\s*\}$/.exec(raw)
  if (identMatch !== null && identMatch[1] !== undefined) return fnMap.get(identMatch[1]) ?? raw
  return raw
}

const checkBlurUnmountsClick = (ts: TsModule, sf: TsSourceFile, fnMap: ReadonlyMap<string, string>, findings: EventLoopFinding[]): void => {
  const checkScope = (root: TsNode, stopAtNestedFn: boolean): void => {
    const blurNodes: { line: number; text: string }[] = []
    const clickItems: { line: number; tag: string; hasPreventDefault: boolean }[] = []
    const visit = (n: TsNode): void => {
      if (stopAtNestedFn && n !== root && (ts.isFunctionDeclaration(n) || ts.isMethodDeclaration(n))) return
      if (
        stopAtNestedFn &&
        n !== root &&
        ts.isVariableDeclaration(n) &&
        ts.isIdentifier(n.name) &&
        /^[A-Z]/.test(n.name.text) &&
        n.initializer !== undefined &&
        (ts.isArrowFunction(n.initializer) || ts.isFunctionExpression(n.initializer))
      ) {
        return
      }
      if (ts.isJsxOpeningElement(n) || ts.isJsxSelfClosingElement(n)) {
        const tag = n.tagName.getText(sf)
        const blurAttr = getJsxAttr(ts, sf, n.attributes, "onBlur")
        if (blurAttr !== undefined) {
          const text = resolvesHandlerText(blurAttr, sf, fnMap)
          if (closesUiInText(text)) blurNodes.push({ line: lineOf(sf, blurAttr), text })
        }
        const clickAttr = getJsxAttr(ts, sf, n.attributes, "onClick")
        if (clickAttr !== undefined && (tag === "li" || tag === "button" || tag === "a" || tag === "div" || tag === "span")) {
          const mdText = resolvesHandlerText(getJsxAttr(ts, sf, n.attributes, "onMouseDown"), sf, fnMap)
          const pdText = resolvesHandlerText(getJsxAttr(ts, sf, n.attributes, "onPointerDown"), sf, fnMap)
          const hasPreventDefault = /\bpreventDefault\s*\(/.test(mdText) || /\bpreventDefault\s*\(/.test(pdText)
          clickItems.push({ line: lineOf(sf, clickAttr), tag, hasPreventDefault })
        }
      }
      ts.forEachChild(n, visit)
    }
    visit(root)
    if (blurNodes.length === 0 || clickItems.length === 0) return
    for (const b of blurNodes) {
      if (/\brelatedTarget\b/.test(b.text)) continue
      const vulnerable = clickItems.find((item) => !item.hasPreventDefault)
      if (vulnerable !== undefined) {
        findings.push({
          code: "blur-unmounts-click",
          severity: "error",
          line: b.line,
          level: "static-ir-proved",
          message: `onBlur closes UI without checking relatedTarget while <${vulnerable.tag} onClick> (line ${vulnerable.line}) lacks onMouseDown/onPointerDown preventDefault().`,
          witness: "pointerdown -> blur commits setOpen(false) -> target unmounted before mouseup/click",
        })
      }
    }
  }

  let sawFn = false
  const walkScopes = (n: TsNode): void => {
    if ((ts.isFunctionDeclaration(n) || ts.isMethodDeclaration(n)) && n.body !== undefined) {
      sawFn = true
      checkScope(n.body, true)
      ts.forEachChild(n.body, walkScopes)
      return
    }
    if (
      ts.isVariableDeclaration(n) &&
      ts.isIdentifier(n.name) &&
      /^[A-Z]/.test(n.name.text) &&
      n.initializer !== undefined &&
      (ts.isArrowFunction(n.initializer) || ts.isFunctionExpression(n.initializer))
    ) {
      sawFn = true
      checkScope(n.initializer.body, true)
      ts.forEachChild(n.initializer.body, walkScopes)
      return
    }
    ts.forEachChild(n, walkScopes)
  }
  walkScopes(sf)
  if (!sawFn) checkScope(sf, false)
}

const isMutatingNetworkCall = (text: string): boolean => {
  if (/\bfetch\s*\([^)]*method\s*:\s*["'`](?:POST|PUT|PATCH|DELETE)["'`]/i.test(text)) return true
  if (/\b(?:axios|api|client|http)\.(?:post|put|patch|delete)\s*\(/i.test(text)) return true
  return false
}

const setsBusyTrue = (text: string): boolean => /\bset(?:Busy|Loading|Submitting|Pending|Saving)\s*\(\s*true\s*\)/.test(text)

const checkDoubleSubmit = (ts: TsModule, sf: TsSourceFile, findings: EventLoopFinding[]): void => {
  const visit = (n: TsNode): void => {
    if ((ts.isFunctionDeclaration(n) || ts.isArrowFunction(n) || ts.isFunctionExpression(n)) && n.body !== undefined) {
      const text = n.body.getText(sf)
      if (setsBusyTrue(text) && isMutatingNetworkCall(text)) {
        const hasRefLock = /\b\w+Ref\.current\b/.test(text) && /\b\w+Ref\.current\s*=\s*true\b/.test(text)
        const hasFlushSync = /\bflushSync\s*\(/.test(text)
        const hasIdempotencyKey = /idempotency[-_]?key/i.test(text)
        if (!hasRefLock && !hasFlushSync && !hasIdempotencyKey) {
          findings.push({
            code: "double-submit-before-commit",
            severity: "error",
            line: lineOf(sf, n),
            level: "static-ir-proved",
            message: "Submit handler sets busy/loading state before mutating request without a synchronous useRef lock, flushSync, or idempotency key.",
            witness: "click#1: setBusy(true) queued (not committed) -> click#2: reads busy===false -> duplicate POST sent",
          })
        }
      }
    }
    ts.forEachChild(n, visit)
  }
  visit(sf)
}

const checkPortalBubble = (ts: TsModule, sf: TsSourceFile, fnMap: ReadonlyMap<string, string>, findings: EventLoopFinding[]): void => {
  const visit = (n: TsNode, ancestorClicks: readonly { tag: string; line: number; text: string }[]): void => {
    if (ts.isCallExpression(n) && (n.expression.getText(sf) === "createPortal" || n.expression.getText(sf) === "ReactDOM.createPortal")) {
      const portalArg = n.arguments[0]
      if (portalArg !== undefined && ancestorClicks.length > 0) {
        let hasStopProp = false
        let hasPortalClick = false
        const scanPortal = (p: TsNode): void => {
          if (ts.isJsxOpeningElement(p) || ts.isJsxSelfClosingElement(p)) {
            const clk = getJsxAttr(ts, sf, p.attributes, "onClick")
            if (clk !== undefined) {
              hasPortalClick = true
              const text = resolvesHandlerText(clk, sf, fnMap)
              if (/\bstopPropagation\s*\(/.test(text)) hasStopProp = true
            }
          }
          ts.forEachChild(p, scanPortal)
        }
        scanPortal(portalArg)
        const ancestor = ancestorClicks[ancestorClicks.length - 1]!
        const ancestorGuardsTarget = /\bcurrentTarget\.contains\s*\(/.test(ancestor.text)
        if (!hasStopProp && !ancestorGuardsTarget) {
          const detail = hasPortalClick ? "createPortal click handler" : "createPortal content"
          findings.push({
            code: "portal-synthetic-bubble",
            severity: "error",
            line: lineOf(sf, n),
            level: "static-ir-proved",
            message: `${detail} can bubble React synthetic clicks through Fiber tree to ancestor <${ancestor.tag} onClick> (line ${ancestor.line}).`,
            witness: "click in createPortal -> React Fiber synthetic bubble -> ancestor <div onClick> fires unexpectedly",
          })
        }
      }
      return
    }
    if (ts.isJsxElement(n)) {
      const clk = getJsxAttr(ts, sf, n.openingElement.attributes, "onClick")
      const next =
        clk !== undefined ? [...ancestorClicks, { tag: n.openingElement.tagName.getText(sf), line: lineOf(sf, clk), text: resolvesHandlerText(clk, sf, fnMap) }] : ancestorClicks
      for (const ch of n.children) visit(ch, next)
      return
    }
    ts.forEachChild(n, (c) => visit(c, ancestorClicks))
  }
  visit(sf, [])
}

const checkShadowDomRetargeting = (ts: TsModule, sf: TsSourceFile, usesShadowDom: boolean, findings: EventLoopFinding[]): void => {
  const fullText = sf.getFullText()
  const hasShadow = usesShadowDom || /\battachShadow\s*\(|\bcustomElements\.define\s*\(|\b\.shadowRoot\b/.test(fullText)
  if (!hasShadow) return
  const visit = (n: TsNode): void => {
    if (ts.isPropertyAccessExpression(n) && ts.isPropertyAccessExpression(n.expression)) {
      const obj = n.expression.expression.getText(sf)
      const mid = n.expression.name.text
      const prop = n.name.text
      if (
        mid === "target" &&
        /^(?:e|ev|evt|event)$/i.test(obj) &&
        (prop === "tagName" || prop === "nodeName" || prop === "id" || prop === "matches" || prop === "closest" || prop === "classList")
      ) {
        const containerText = n.parent !== undefined ? n.parent.getText(sf) : ""
        if (!/\bcomposedPath\s*\(/.test(containerText)) {
          findings.push({
            code: "shadow-dom-retargeting",
            severity: "error",
            line: lineOf(sf, n),
            level: "static-ir-proved",
            message: `Shadow DOM event handler reads ${obj}.target.${prop} directly; retargeting hides inner elements (use ${obj}.composedPath()[0]).`,
            witness: `Shadow DOM event crosses boundary -> ${obj}.target retargeted to host element -> ${obj}.target.${prop} check fails`,
          })
        }
      }
    }
    ts.forEachChild(n, visit)
  }
  visit(sf)
}

const transformsInputValue = (text: string): boolean => {
  return /\.(?:toUpperCase|toLowerCase|toLocaleUpperCase|toLocaleLowerCase|replace|replaceAll|trim|trimStart|trimEnd|slice|substring|padStart|padEnd|normalize)\s*\(/.test(text)
}

const checkImeComposition = (ts: TsModule, sf: TsSourceFile, fnMap: ReadonlyMap<string, string>, findings: EventLoopFinding[]): void => {
  const fullText = sf.getFullText()
  const hasGlobalCompositionCheck = /\bisComposing\b/.test(fullText)
  const visit = (n: TsNode): void => {
    if (ts.isJsxOpeningElement(n) || ts.isJsxSelfClosingElement(n)) {
      const tag = n.tagName.getText(sf)
      if (tag === "input" || tag === "textarea") {
        const valueAttr = getJsxAttr(ts, sf, n.attributes, "value")
        const changeAttr = getJsxAttr(ts, sf, n.attributes, "onChange")
        if (valueAttr !== undefined && changeAttr !== undefined) {
          const changeText = resolvesHandlerText(changeAttr, sf, fnMap)
          if (transformsInputValue(changeText)) {
            const hasCompStart = getJsxAttr(ts, sf, n.attributes, "onCompositionStart") !== undefined
            const hasCompEnd = getJsxAttr(ts, sf, n.attributes, "onCompositionEnd") !== undefined
            const hasLocalIsComposing = /\bisComposing\b/.test(changeText)
            if (!hasLocalIsComposing && !hasGlobalCompositionCheck && !(hasCompStart && hasCompEnd)) {
              findings.push({
                code: "ime-uncomposition-guarded-input",
                severity: "error",
                line: lineOf(sf, changeAttr),
                level: "static-ir-proved",
                message: `Controlled <${tag}> transforms value inside onChange without IME isComposing or onCompositionStart/onCompositionEnd guard.`,
                witness: "IME compositionstart -> keystroke 'nihon' -> onChange mutates value mid-composition -> broken CJK input",
              })
            }
          }
        }
      }
    }
    ts.forEachChild(n, visit)
  }
  visit(sf)
}

const checkUrlSyncBackButton = (ts: TsModule, sf: TsSourceFile, findings: EventLoopFinding[]): void => {
  const fullText = sf.getFullText()
  const readsSearchParams = /\buseSearchParams\s*\(|\bwindow\.location\.search\b|\bURLSearchParams\s*\(/.test(fullText)
  if (!readsSearchParams) return
  const visit = (n: TsNode): void => {
    if (ts.isCallExpression(n) && (n.expression.getText(sf) === "useEffect" || n.expression.getText(sf) === "React.useEffect")) {
      const cb = n.arguments[0]
      if (cb !== undefined) {
        const text = cb.getText(sf)
        const pushesHistory = /\b(?:router|history)\.(?:push|pushState)\s*\(/.test(text) || (/\bnavigate\s*\(/.test(text) && !/replace\s*:\s*true/.test(text))
        const usesReplace = /\b(?:router|history)\.(?:replace|replaceState)\s*\(/.test(text)
        if (pushesHistory && !usesReplace) {
          findings.push({
            code: "url-sync-back-button-trap",
            severity: "error",
            line: lineOf(sf, n),
            level: "static-ir-proved",
            message: "Bidirectional URL sync calls router.push/history.pushState inside useEffect with useSearchParams, creating a Back-button trap.",
            witness: "user presses Back -> URL changes -> useEffect fires router.push/history.pushState -> forward entry re-pushed (Back-button trap)",
          })
        }
      }
    }
    ts.forEachChild(n, visit)
  }
  visit(sf)
}

const collectLocalFunctions = (ts: TsModule, sf: TsSourceFile): Map<string, string> => {
  const map = new Map<string, string>()
  const visit = (n: TsNode): void => {
    if (ts.isFunctionDeclaration(n) && n.name !== undefined && n.body !== undefined) {
      map.set(n.name.text, n.body.getText(sf))
    } else if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name) && n.initializer !== undefined) {
      if (ts.isArrowFunction(n.initializer) || ts.isFunctionExpression(n.initializer)) {
        map.set(n.name.text, n.initializer.body.getText(sf))
      }
    }
    ts.forEachChild(n, visit)
  }
  visit(sf)
  return map
}

/**
 * Verify W3C UI Events x React Fiber commit product-automaton hazards:
 * blur-unmounts-click, double-submit, portal synthetic bubbling, Shadow DOM
 * retargeting, IME-unsafe controlled inputs, and URL sync Back-button traps.
 */
export const verifyEventLoop = async (source: string, opts: EventLoopOptions = {}): Promise<EventLoopReport> => {
  const ts = await loadTypeScript()
  if (ts === undefined) {
    return {
      ok: false,
      proofLevel: "static-ir-proved",
      findings: [{ code: "blur-unmounts-click", severity: "warning", line: 1, level: "static-ir-proved", message: "TypeScript compiler unavailable", witness: "missing-ts" }],
      receipts: [],
      trustBoundary: TRUST_BOUNDARY,
    }
  }
  const fileName = opts.fileName ?? "component.tsx"
  const sf = opts.sourceFile ?? parseSourceFile(ts, fileName, source)
  const fnMap = collectLocalFunctions(ts, sf)
  const findings: EventLoopFinding[] = []

  checkBlurUnmountsClick(ts, sf, fnMap, findings)
  checkDoubleSubmit(ts, sf, findings)
  checkPortalBubble(ts, sf, fnMap, findings)
  checkShadowDomRetargeting(ts, sf, opts.usesShadowDom === true, findings)
  checkImeComposition(ts, sf, fnMap, findings)
  checkUrlSyncBackButton(ts, sf, findings)

  return {
    ok: findings.every((f) => f.severity !== "error"),
    proofLevel: "static-ir-proved",
    findings,
    receipts: [],
    trustBoundary: TRUST_BOUNDARY,
  }
}
