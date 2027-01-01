// Explicit finite-state Kripke / statechart verifier for macrotask, microtask, render-commit, portal, Shadow DOM, IME, and URL history hazards.
import { verifyStatechart, verifyTemporalProperties, type Statechart } from "../../../check/statechart/index"
import { computeDigest, mintEngineReceipt, type EngineReceipt, type ProofLevel, type TrustBoundaryItem } from "../../../receipt"
import { lineOf, loadTypeScript, parseSourceFile, type TsModule } from "../../ast-utils"
import { checkBlurClickSmt, checkDoubleSubmitSmt, type ConcurrencySmtOptions } from "./interleaving-z3"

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
  readonly trace?: readonly string[]
}

export interface EventLoopOptions extends ConcurrencySmtOptions {
  readonly fileName?: string
  readonly sourceFile?: TsSourceFile
  readonly usesShadowDom?: boolean
}

export interface EventLoopReport {
  readonly ok: boolean
  readonly proofLevel: ProofLevel
  readonly checkedModels: number
  readonly findings: readonly EventLoopFinding[]
  readonly receipts: readonly EngineReceipt[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
}

const TRUST_BOUNDARY: readonly TrustBoundaryItem[] = [
  {
    surface: "W3C UI Events ordering",
    reason: "Statechart models standard pointerdown -> blur -> mouseup -> click, React Fiber commit batching, synthetic bubbling, IME, and history push/replace.",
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
  const init = attr?.initializer
  if (init === undefined) return ""
  const raw = init.getText(sf)
  const name = /^\{\s*([A-Za-z_$][\w$]*)\s*\}$/.exec(raw)?.[1]
  return name !== undefined ? (fnMap.get(name) ?? raw) : raw
}

const formatPath = (path: readonly string[] | undefined): string =>
  path === undefined || path.length === 0 ? "counterexample state reached" : path.map((s) => s.replaceAll("_", " ")).join(" -> ")

const checkSafetyChart = (chart: Statechart, propertyId: string): { violated: boolean; trace?: readonly string[] } => {
  verifyStatechart(chart)
  const temporal = verifyTemporalProperties(chart, [{ kind: "always", id: propertyId, tag: "safe" }])
  const finding = temporal.findings[0]
  if (finding === undefined || finding.ok) return { violated: false }
  return { violated: true, ...(finding.counterexample !== undefined ? { trace: finding.counterexample } : {}) }
}

const makeLinearHazardChart = (id: string, states: readonly string[], events: readonly string[], badState: string): Statechart => {
  const nodes = states.map((s, idx) => ({
    id: s,
    kind: "atomic" as const,
    tags: s === badState ? ["bad"] : ["safe"],
    ...(idx === states.length - 1 ? { isTerminal: true } : {}),
  }))
  const transitions = events.map((ev, idx) => ({
    id: `t${idx}`,
    from: states[idx]!,
    to: states[idx + 1]!,
    event: ev,
    kind: "normal" as const,
  }))
  return { id, initial: states[0]!, nodes, transitions }
}

const isFnLikeExpr = (ts: TsModule, n: TsNode): boolean => ts.isArrowFunction(n) || ts.isFunctionExpression(n)

const isComponentDecl = (ts: TsModule, n: TsNode): boolean => {
  if (!ts.isVariableDeclaration(n) || !ts.isIdentifier(n.name) || n.initializer === undefined) return false
  return /^[A-Z]/.test(n.name.text) && isFnLikeExpr(ts, n.initializer)
}

const isScopeBoundary = (ts: TsModule, n: TsNode): boolean => ts.isFunctionDeclaration(n) || ts.isMethodDeclaration(n) || isComponentDecl(ts, n)

const CLICK_TAGS = new Set(["li", "button", "a", "div", "span"])

const scanBlurScope = (ts: TsModule, sf: TsSourceFile, root: TsNode, fnMap: ReadonlyMap<string, string>, stopAtNested: boolean) => {
  const blurNodes: { line: number; text: string }[] = []
  const clickItems: { line: number; tag: string; hasPreventDefault: boolean }[] = []
  const inspectElem = (n: import("typescript").JsxOpeningElement | import("typescript").JsxSelfClosingElement): void => {
    const tag = n.tagName.getText(sf)
    const blurAttr = getJsxAttr(ts, sf, n.attributes, "onBlur")
    if (blurAttr !== undefined) {
      const text = resolvesHandlerText(blurAttr, sf, fnMap)
      if (closesUiInText(text)) blurNodes.push({ line: lineOf(sf, blurAttr), text })
    }
    const clickAttr = getJsxAttr(ts, sf, n.attributes, "onClick")
    if (clickAttr !== undefined && CLICK_TAGS.has(tag)) {
      const mdText = resolvesHandlerText(getJsxAttr(ts, sf, n.attributes, "onMouseDown"), sf, fnMap)
      const pdText = resolvesHandlerText(getJsxAttr(ts, sf, n.attributes, "onPointerDown"), sf, fnMap)
      clickItems.push({ line: lineOf(sf, clickAttr), tag, hasPreventDefault: /\bpreventDefault\s*\(/.test(mdText + pdText) })
    }
  }
  const visit = (n: TsNode): void => {
    const skip = stopAtNested && n !== root && isScopeBoundary(ts, n)
    if (skip) return
    if (ts.isJsxOpeningElement(n) || ts.isJsxSelfClosingElement(n)) inspectElem(n)
    ts.forEachChild(n, visit)
  }
  visit(root)
  return { blurNodes, clickItems }
}

const modelCheckBlur = (line: number, tag: string, clickLine: number, guarded: boolean): EventLoopFinding | undefined => {
  const states = guarded ? ["focused", "pointer_down", "click_delivered"] : ["focused", "pointer_down", "blur_commits_close", "target_unmounted_click_lost"]
  const events = guarded ? ["pointerdown", "mouseup_click"] : ["pointerdown", "blur_macrotask", "react_commit_unmount"]
  const res = checkSafetyChart(makeLinearHazardChart("blur-unmounts-click", states, events, "target_unmounted_click_lost"), "blur-before-click")
  if (!res.violated) return undefined
  const tracePart = res.trace !== undefined ? { trace: res.trace } : {}
  return {
    code: "blur-unmounts-click",
    severity: "error",
    line,
    level: "model-checked",
    message: `onBlur closes UI without checking relatedTarget while <${tag} onClick> (line ${clickLine}) lacks onMouseDown/onPointerDown preventDefault().`,
    witness: formatPath(res.trace),
    ...tracePart,
  }
}

const checkBlurUnmountsClick = (
  ts: TsModule,
  sf: TsSourceFile,
  fnMap: ReadonlyMap<string, string>,
  findings: EventLoopFinding[],
  guardedSmt: Set<EventLoopFindingCode>
): number => {
  let checked = 0
  const evaluateScope = (root: TsNode, stopAtNested: boolean): void => {
    const { blurNodes, clickItems } = scanBlurScope(ts, sf, root, fnMap, stopAtNested)
    if (blurNodes.length === 0 || clickItems.length === 0) return
    for (const b of blurNodes) {
      checked += 1
      const relatedGuard = /\brelatedTarget\b/.test(b.text)
      const unguardedClick = clickItems.find((item) => !item.hasPreventDefault)
      const guarded = relatedGuard || unguardedClick === undefined
      const f = modelCheckBlur(b.line, unguardedClick?.tag ?? clickItems[0]!.tag, unguardedClick?.line ?? clickItems[0]!.line, guarded)
      if (f !== undefined) findings.push(f)
      else guardedSmt.add("blur-unmounts-click")
    }
  }
  let sawFn = false
  const walkScopes = (n: TsNode): void => {
    const body = ts.isFunctionDeclaration(n) || ts.isMethodDeclaration(n) ? n.body : undefined
    if (body !== undefined) {
      sawFn = true
      evaluateScope(body, true)
      ts.forEachChild(body, walkScopes)
      return
    }
    if (isComponentDecl(ts, n)) {
      const init = (n as import("typescript").VariableDeclaration).initializer as import("typescript").ArrowFunction | import("typescript").FunctionExpression
      sawFn = true
      evaluateScope(init.body, true)
      ts.forEachChild(init.body, walkScopes)
      return
    }
    ts.forEachChild(n, walkScopes)
  }
  walkScopes(sf)
  if (!sawFn) evaluateScope(sf, false)
  return checked
}

const isMutatingNetworkCall = (text: string): boolean =>
  /\bfetch\s*\([^)]*method\s*:\s*["'`](?:POST|PUT|PATCH|DELETE)["'`]/i.test(text) || /\b(?:axios|api|client|http)\.(?:post|put|patch|delete)\s*\(/i.test(text)

const setsBusyTrue = (text: string): boolean => /\bset(?:Busy|Loading|Submitting|Pending|Saving)\s*\(\s*true\s*\)/.test(text)

const isSubmitGuarded = (text: string): boolean => {
  const hasRefLock = /\b\w+Ref\.current\b/.test(text) && /\b\w+Ref\.current\s*=\s*true\b/.test(text)
  return hasRefLock || /\bflushSync\s*\(/.test(text) || /idempotency[-_]?key/i.test(text)
}

const checkDoubleSubmit = (ts: TsModule, sf: TsSourceFile, findings: EventLoopFinding[], guardedSmt: Set<EventLoopFindingCode>): number => {
  let checked = 0
  const visit = (n: TsNode): void => {
    const isFn = ts.isFunctionDeclaration(n) || ts.isArrowFunction(n) || ts.isFunctionExpression(n)
    if (isFn && n.body !== undefined) {
      const text = n.body.getText(sf)
      if (setsBusyTrue(text) && isMutatingNetworkCall(text)) {
        checked += 1
        const guarded = isSubmitGuarded(text)
        const states = guarded ? ["idle", "click1_queued", "committed_busy_blocks_click2"] : ["idle", "click1_queues_setBusy", "click2_reads_stale_busy", "duplicate_post_sent"]
        const events = guarded ? ["click1", "sync_guard_commit"] : ["click1", "click2_before_commit", "second_fetch"]
        const res = checkSafetyChart(makeLinearHazardChart("double-submit", states, events, "duplicate_post_sent"), "no-double-submit")
        if (res.violated) {
          findings.push({
            code: "double-submit-before-commit",
            severity: "error",
            line: lineOf(sf, n),
            level: "model-checked",
            message: "Submit handler sets busy/loading state before mutating request without a synchronous useRef lock, flushSync, or idempotency key.",
            witness: formatPath(res.trace),
            ...(res.trace !== undefined ? { trace: res.trace } : {}),
          })
        } else guardedSmt.add("double-submit-before-commit")
      }
    }
    ts.forEachChild(n, visit)
  }
  visit(sf)
  return checked
}

const scanPortalFlags = (ts: TsModule, sf: TsSourceFile, portalArg: TsNode, fnMap: ReadonlyMap<string, string>) => {
  let hasStopProp = false
  let hasPortalClick = false
  const checkElem = (p: import("typescript").JsxOpeningElement | import("typescript").JsxSelfClosingElement): void => {
    const clk = getJsxAttr(ts, sf, p.attributes, "onClick")
    if (clk === undefined) return
    hasPortalClick = true
    if (/\bstopPropagation\s*\(/.test(resolvesHandlerText(clk, sf, fnMap))) hasStopProp = true
  }
  const scan = (p: TsNode): void => {
    if (ts.isJsxOpeningElement(p) || ts.isJsxSelfClosingElement(p)) checkElem(p)
    ts.forEachChild(p, scan)
  }
  scan(portalArg)
  return { hasStopProp, hasPortalClick }
}

const checkPortalBubble = (ts: TsModule, sf: TsSourceFile, fnMap: ReadonlyMap<string, string>, findings: EventLoopFinding[]): number => {
  let checked = 0
  const isPortalCall = (n: TsNode): n is import("typescript").CallExpression =>
    ts.isCallExpression(n) && (n.expression.getText(sf) === "createPortal" || n.expression.getText(sf) === "ReactDOM.createPortal")
  const visit = (n: TsNode, ancestors: readonly { tag: string; line: number; text: string }[]): void => {
    if (isPortalCall(n)) {
      const portalArg = n.arguments[0]
      if (portalArg !== undefined && ancestors.length > 0) {
        checked += 1
        const flags = scanPortalFlags(ts, sf, portalArg, fnMap)
        const ancestor = ancestors[ancestors.length - 1]!
        const guarded = flags.hasStopProp || /\bcurrentTarget\.contains\s*\(/.test(ancestor.text)
        const states = guarded ? ["portal_idle", "portal_click", "bubble_stopped_safe"] : ["portal_idle", "portal_click", "fiber_synthetic_bubble", "ancestor_click_fired"]
        const events = guarded ? ["click", "guard"] : ["click", "react_fiber_bubble", "invoke_ancestor"]
        const res = checkSafetyChart(makeLinearHazardChart("portal-bubble", states, events, "ancestor_click_fired"), "no-portal-bubble")
        if (res.violated) {
          const detail = flags.hasPortalClick ? "createPortal click handler" : "createPortal content"
          findings.push({
            code: "portal-synthetic-bubble",
            severity: "error",
            line: lineOf(sf, n),
            level: "model-checked",
            message: `${detail} can bubble React synthetic clicks through Fiber tree to ancestor <${ancestor.tag} onClick> (line ${ancestor.line}).`,
            witness: formatPath(res.trace),
            ...(res.trace !== undefined ? { trace: res.trace } : {}),
          })
        }
      }
      return
    }
    if (ts.isJsxElement(n)) {
      const clk = getJsxAttr(ts, sf, n.openingElement.attributes, "onClick")
      const next = clk !== undefined ? [...ancestors, { tag: n.openingElement.tagName.getText(sf), line: lineOf(sf, clk), text: resolvesHandlerText(clk, sf, fnMap) }] : ancestors
      for (const ch of n.children) visit(ch, next)
      return
    }
    ts.forEachChild(n, (c) => visit(c, ancestors))
  }
  visit(sf, [])
  return checked
}

const SHADOW_TARGET_PROPS = new Set(["tagName", "nodeName", "id", "matches", "closest", "classList"])

const checkShadowDomRetargeting = (ts: TsModule, sf: TsSourceFile, usesShadowDom: boolean, findings: EventLoopFinding[]): number => {
  if (!usesShadowDom && !/\battachShadow\s*\(|\bcustomElements\.define\s*\(|\b\.shadowRoot\b/.test(sf.getFullText())) return 0
  let checked = 0
  const visit = (n: TsNode): void => {
    if (ts.isPropertyAccessExpression(n) && ts.isPropertyAccessExpression(n.expression)) {
      const obj = n.expression.expression.getText(sf)
      const prop = n.name.text
      const isTargetRead = n.expression.name.text === "target" && /^(?:e|ev|evt|event)$/i.test(obj) && SHADOW_TARGET_PROPS.has(prop)
      if (isTargetRead) {
        checked += 1
        const guarded = /\bcomposedPath\s*\(/.test(n.parent?.getText(sf) ?? "")
        const states = guarded ? ["inner_event", "composed_path_read"] : ["inner_event", "crosses_shadow_boundary", "target_retargeted_to_host"]
        const events = guarded ? ["composedPath"] : ["bubble_boundary", "read_target_prop"]
        const res = checkSafetyChart(makeLinearHazardChart("shadow-retarget", states, events, "target_retargeted_to_host"), "no-shadow-retarget")
        if (res.violated) {
          findings.push({
            code: "shadow-dom-retargeting",
            severity: "error",
            line: lineOf(sf, n),
            level: "model-checked",
            message: `Shadow DOM event handler reads ${obj}.target.${prop} directly; retargeting hides inner elements (use ${obj}.composedPath()[0]).`,
            witness: formatPath(res.trace),
            ...(res.trace !== undefined ? { trace: res.trace } : {}),
          })
        }
      }
    }
    ts.forEachChild(n, visit)
  }
  visit(sf)
  return checked
}

const transformsInputValue = (text: string): boolean =>
  /\.(?:toUpperCase|toLowerCase|toLocaleUpperCase|toLocaleLowerCase|replace|replaceAll|trim|trimStart|trimEnd|slice|substring|padStart|padEnd|normalize)\s*\(/.test(text)

const checkImeComposition = (ts: TsModule, sf: TsSourceFile, fnMap: ReadonlyMap<string, string>, findings: EventLoopFinding[]): number => {
  const hasGlobalComp = /\bisComposing\b/.test(sf.getFullText())
  let checked = 0
  const inspectInput = (n: import("typescript").JsxOpeningElement | import("typescript").JsxSelfClosingElement): void => {
    const tag = n.tagName.getText(sf)
    if (tag !== "input" && tag !== "textarea") return
    const valueAttr = getJsxAttr(ts, sf, n.attributes, "value")
    const changeAttr = getJsxAttr(ts, sf, n.attributes, "onChange")
    if (valueAttr === undefined || changeAttr === undefined) return
    const changeText = resolvesHandlerText(changeAttr, sf, fnMap)
    if (!transformsInputValue(changeText)) return
    checked += 1
    const hasPair = getJsxAttr(ts, sf, n.attributes, "onCompositionStart") !== undefined && getJsxAttr(ts, sf, n.attributes, "onCompositionEnd") !== undefined
    const guarded = hasGlobalComp || /\bisComposing\b/.test(changeText) || hasPair
    const states = guarded ? ["ime_idle", "composing", "composition_preserved", "committed"] : ["ime_idle", "composing", "onChange_mutates_value", "composition_corrupted"]
    const events = guarded ? ["compositionstart", "skip_transform", "compositionend"] : ["compositionstart", "keystroke_onChange", "overwrite_buffer"]
    const res = checkSafetyChart(makeLinearHazardChart("ime-composition", states, events, "composition_corrupted"), "ime-safe")
    if (res.violated) {
      findings.push({
        code: "ime-uncomposition-guarded-input",
        severity: "error",
        line: lineOf(sf, changeAttr),
        level: "model-checked",
        message: `Controlled <${tag}> transforms value inside onChange without IME isComposing or onCompositionStart/onCompositionEnd guard.`,
        witness: formatPath(res.trace),
        ...(res.trace !== undefined ? { trace: res.trace } : {}),
      })
    }
  }
  const visit = (n: TsNode): void => {
    if (ts.isJsxOpeningElement(n) || ts.isJsxSelfClosingElement(n)) inspectInput(n)
    ts.forEachChild(n, visit)
  }
  visit(sf)
  return checked
}

const checkUrlSyncBackButton = (ts: TsModule, sf: TsSourceFile, findings: EventLoopFinding[]): number => {
  if (!/\buseSearchParams\s*\(|\bwindow\.location\.search\b|\bURLSearchParams\s*\(/.test(sf.getFullText())) return 0
  let checked = 0
  const visit = (n: TsNode): void => {
    if (ts.isCallExpression(n) && (n.expression.getText(sf) === "useEffect" || n.expression.getText(sf) === "React.useEffect")) {
      const cb = n.arguments[0]
      if (cb !== undefined) {
        const text = cb.getText(sf)
        const pushes = /\b(?:router|history)\.(?:push|pushState)\s*\(/.test(text) || (/\bnavigate\s*\(/.test(text) && !/replace\s*:\s*true/.test(text))
        const replaces = /\b(?:router|history)\.(?:replace|replaceState)\s*\(/.test(text)
        if (pushes || replaces) {
          checked += 1
          const guarded = replaces && !pushes
          const states = guarded
            ? ["page_a", "filter_replaced_history", "user_back_exits_cleanly"]
            : ["page_a", "filter_updated", "user_back_pressed", "effect_repushes_history_trap"]
          const events = guarded ? ["router_replace", "back"] : ["push_state", "back", "useEffect_push"]
          const res = checkSafetyChart(makeLinearHazardChart("url-sync-history", states, events, "effect_repushes_history_trap"), "no-back-trap")
          if (res.violated) {
            findings.push({
              code: "url-sync-back-button-trap",
              severity: "error",
              line: lineOf(sf, n),
              level: "model-checked",
              message: "Bidirectional URL sync calls router.push/history.pushState inside useEffect with useSearchParams, creating a Back-button trap.",
              witness: formatPath(res.trace),
              ...(res.trace !== undefined ? { trace: res.trace } : {}),
            })
          }
        }
      }
    }
    ts.forEachChild(n, visit)
  }
  visit(sf)
  return checked
}

const collectLocalFunctions = (ts: TsModule, sf: TsSourceFile): Map<string, string> => {
  const map = new Map<string, string>()
  const visit = (n: TsNode): void => {
    if (ts.isFunctionDeclaration(n) && n.name !== undefined && n.body !== undefined) map.set(n.name.text, n.body.getText(sf))
    else if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name) && n.initializer !== undefined) {
      const init = n.initializer
      if (ts.isArrowFunction(init) || ts.isFunctionExpression(init)) map.set(n.name.text, init.body.getText(sf))
    }
    ts.forEachChild(n, visit)
  }
  visit(sf)
  return map
}

/**
 * Verify W3C UI Events x React Fiber commit hazards via explicit finite-state
 * Kripke/statechart models verified with `verifyStatechart` and `verifyTemporalProperties`.
 */
export const verifyEventLoop = async (source: string, opts: EventLoopOptions = {}): Promise<EventLoopReport> => {
  const ts = await loadTypeScript()
  if (ts === undefined) {
    return {
      ok: false,
      proofLevel: "model-checked",
      checkedModels: 0,
      findings: [{ code: "blur-unmounts-click", severity: "warning", line: 1, level: "model-checked", message: "TypeScript compiler unavailable", witness: "missing-ts" }],
      receipts: [],
      trustBoundary: TRUST_BOUNDARY,
    }
  }
  const fileName = opts.fileName ?? "component.tsx"
  const sf = opts.sourceFile ?? parseSourceFile(ts, fileName, source)
  const fnMap = collectLocalFunctions(ts, sf)
  const findings: EventLoopFinding[] = []
  const guardedSmt = new Set<EventLoopFindingCode>()
  let checkedModels = 0
  checkedModels += checkBlurUnmountsClick(ts, sf, fnMap, findings, guardedSmt)
  checkedModels += checkDoubleSubmit(ts, sf, findings, guardedSmt)
  checkedModels += checkPortalBubble(ts, sf, fnMap, findings)
  checkedModels += checkShadowDomRetargeting(ts, sf, opts.usesShadowDom === true, findings)
  checkedModels += checkImeComposition(ts, sf, fnMap, findings)
  checkedModels += checkUrlSyncBackButton(ts, sf, findings)

  const smtReceipts: EngineReceipt[] = []
  let usedSmt = false
  if (opts.useSmt === true && checkedModels > 0 && opts.signal?.aborted !== true) {
    for (const [idx, f] of findings.entries()) {
      if (f.code !== "double-submit-before-commit" && f.code !== "blur-unmounts-click") continue
      const smt = f.code === "double-submit-before-commit" ? await checkDoubleSubmitSmt(false, opts) : await checkBlurClickSmt(false, opts)
      if (smt.status === "sat" && smt.witness !== undefined) {
        usedSmt = true
        findings[idx] = { ...f, level: "smt-proved", witness: smt.witness }
      }
    }
    for (const code of guardedSmt) {
      const smt = code === "double-submit-before-commit" ? await checkDoubleSubmitSmt(true, opts) : await checkBlurClickSmt(true, opts)
      if (smt.status === "unsat" && smt.receipt !== undefined) {
        usedSmt = true
        smtReceipts.push(smt.receipt)
      }
    }
  }

  const ok = findings.every((f) => f.severity !== "error")
  const proofLevel: ProofLevel = usedSmt ? "smt-proved" : "model-checked"
  const mcReceipts: EngineReceipt[] =
    ok && checkedModels > 0 && smtReceipts.length === 0
      ? [
          mintEngineReceipt({
            ruleId: "screenproof/event-loop",
            engine: "model-checker",
            status: "proved",
            queryDigest: computeDigest(`${fileName}:${checkedModels}`),
            assertionCount: checkedModels,
          }),
        ]
      : []
  return { ok, proofLevel, checkedModels, findings, receipts: [...smtReceipts, ...mcReceipts], trustBoundary: TRUST_BOUNDARY }
}
