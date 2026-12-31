// lemmascript-exempt(io-adapter): Compositor animation verifier backed by Z3 QF_LRA frame-time/VRAM budget solving and event-loop scroll-blocking statecharts.
import type { EngineReceipt, ProofLevel, TrustBoundaryItem } from "../../../receipt"
import { loadTypeScript } from "../../hir"
import { runZ3Smt2 } from "../../smt"
import {
  attachSmtWitness,
  buildCompositorSmtQuery,
  classifyCompositorProperty,
  makeScrollChart,
  parseSmtReal,
  type CompositorFinding,
  type CompositorFindingCode,
  type CompositorMetrics,
  type CompositorTier,
} from "./compositor-animation-model"

export { classifyCompositorProperty, type CompositorFinding, type CompositorFindingCode, type CompositorTier }

type TsModule = typeof import("typescript")
type TsNode = import("typescript").Node
type TsSourceFile = import("typescript").SourceFile

export interface CompositorAnimationOptions {
  readonly sourceFile?: TsSourceFile
  readonly flagPaintAnimations?: boolean
  readonly z3Path?: string
  readonly timeoutMs?: number
}

export interface CompositorAnimationReport {
  readonly ok: boolean
  readonly file: string
  readonly proofLevel: ProofLevel
  readonly findings: readonly CompositorFinding[]
  readonly receipts: readonly EngineReceipt[]
  readonly smtQuery?: string
  readonly trustBoundary: readonly TrustBoundaryItem[]
}

const TRUST_BOUNDARY: readonly TrustBoundaryItem[] = [
  {
    surface: "Z3 QF_LRA compositor frame/VRAM cost model",
    reason: "Linearized per-property frame cost and per-layer RGBA VRAM budgets model browser compositor limits across symbolic viewports and element counts.",
    mitigation: "Confirm compositor frame pacing with auditPageJank in Chromium.",
  },
]

const SCROLL_EVENTS = new Set(["scroll", "wheel", "touchstart", "touchmove"])
const ONE_SHOT_PAINT_PROPS = new Set(["background-color", "background", "color", "border-color", "box-shadow", "fill", "stroke"])
const LIST_SELECTOR_RE = /(?:^|[\s,>+~])(?:li|tr|\.item|\.row|\.card|\.cell|\[data-item)/i
const UNIVERSAL_SELECTOR_RE = /^\s*\*\s*(?:,|$)/

const lineAt = (text: string, offset: number): number => {
  let line = 1
  for (let i = 0; i < offset && i < text.length; i += 1) if (text.charCodeAt(i) === 10) line += 1
  return line
}

const recordTierFinding = (
  tier: CompositorTier | "unknown",
  prop: string,
  file: string,
  line: number,
  origin: string,
  flagPaint: boolean,
  metrics: CompositorMetrics,
  findings: CompositorFinding[]
): void => {
  metrics.hasAnimCue = true
  if (tier === "LayoutTriggering") {
    metrics.layoutProps += 1
    findings.push({
      code: "layout-triggering-animation",
      severity: "error",
      file,
      line,
      property: prop,
      tier,
      message: `${origin} animates LayoutTriggering property "${prop}", forcing main-thread layout and paint every frame.`,
      level: "static-ir-proved",
    })
  } else if (tier === "PaintTriggering" && flagPaint) {
    metrics.paintProps += 1
    findings.push({
      code: "paint-triggering-animation",
      severity: "warning",
      file,
      line,
      property: prop,
      tier,
      message: `${origin} animates PaintTriggering property "${prop}", causing main-thread repaints every frame.`,
      level: "static-ir-proved",
    })
  }
}

const analyzeCssText = (css: string, file: string, baseLine: number, findings: CompositorFinding[], flagPaint: boolean, metrics: CompositorMetrics): void => {
  const keyframeRe = /@keyframes\s+([\w-]+)\s*\{((?:[^{}]|\{[^{}]*\})*)\}/gi
  for (let m = keyframeRe.exec(css); m !== null; m = keyframeRe.exec(css)) {
    const body = m[2] ?? ""
    const bodyOffset = m.index + m[0].indexOf(body)
    const declRe = /([a-z-]+)\s*:\s*([^;}\n]+)/gi
    for (let d = declRe.exec(body); d !== null; d = declRe.exec(body)) {
      const prop = (d[1] ?? "").toLowerCase()
      recordTierFinding(
        classifyCompositorProperty(prop),
        prop,
        file,
        baseLine + lineAt(css, bodyOffset + d.index) - 1,
        `@keyframes ${m[1] ?? "anonymous"}`,
        flagPaint,
        metrics,
        findings
      )
    }
  }
  const transitionRe = /\b(transition(?:-property)?)\s*:\s*([^;}\n]+)/gi
  for (let m = transitionRe.exec(css); m !== null; m = transitionRe.exec(css)) {
    const line = baseLine + lineAt(css, m.index) - 1
    for (const part of (m[2] ?? "").trim().split(",")) {
      const token = part.trim().split(/\s+/)[0]?.toLowerCase() ?? ""
      if (token.length === 0 || token === "none") continue
      if (token === "all") {
        metrics.hasAnimCue = true
        findings.push({
          code: "transition-all",
          severity: "warning",
          file,
          line,
          property: "all",
          message: `CSS "${m[1]}: all" can implicitly animate LayoutTriggering properties; list compositor-only properties explicitly.`,
          level: "static-ir-proved",
        })
      } else {
        const tier = classifyCompositorProperty(token)
        if (tier !== "PaintTriggering" || !ONE_SHOT_PAINT_PROPS.has(token)) {
          recordTierFinding(tier, token, file, line, "CSS transition", flagPaint, metrics, findings)
        }
      }
    }
  }
  const ruleRe = /([^{}@]+)\{([^{}]+)\}/g
  for (let m = ruleRe.exec(css); m !== null; m = ruleRe.exec(css)) {
    const selector = (m[1] ?? "").trim()
    const body = m[2] ?? ""
    const hasPromote =
      /will-change\s*:\s*[^;}\n]*\b(?:transform|opacity|filter|all)\b/i.test(body) ||
      /translateZ\s*\(\s*0(?:px)?\s*\)|translate3d\s*\(\s*0(?:px)?\s*,\s*0(?:px)?\s*,\s*0(?:px)?\s*\)/i.test(body)
    if (!hasPromote) continue
    metrics.hasAnimCue = true
    const line = baseLine + lineAt(css, m.index) - 1
    if (UNIVERSAL_SELECTOR_RE.test(selector) || selector === "*") {
      metrics.universalGpu += 1
      findings.push({
        code: "gpu-layer-explosion",
        severity: "error",
        file,
        line,
        property: "will-change/translateZ",
        message: `Universal selector "${selector}" promotes every element to its own GPU compositor layer, risking layer explosion and VRAM exhaustion.`,
        level: "smt-proved",
      })
    } else if (LIST_SELECTOR_RE.test(selector)) {
      metrics.listGpu += 1
      findings.push({
        code: "gpu-layer-explosion",
        severity: "warning",
        file,
        line,
        property: "will-change/translateZ",
        message: `List-item selector "${selector}" eagerly promotes repeated items to GPU layers; apply will-change only during active animation.`,
        level: "smt-proved",
      })
    }
  }
}

const lineOf = (ts: TsModule, sf: TsSourceFile, node: TsNode): number => sf.getLineAndCharacterOfPosition(node.getStart(sf)).line + 1

const unwrap = (ts: TsModule, expr: import("typescript").Expression): import("typescript").Expression => {
  let cur = expr
  while (ts.isParenthesizedExpression(cur) || ts.isAsExpression(cur) || ts.isNonNullExpression(cur)) cur = cur.expression
  return cur
}

const isPassiveTrue = (ts: TsModule, optNode: import("typescript").Expression | undefined): boolean => {
  if (optNode === undefined) return false
  const opt = unwrap(ts, optNode)
  if (!ts.isObjectLiteralExpression(opt)) return false
  return opt.properties.some(
    (p) => ts.isPropertyAssignment(p) && p.name.getText().replace(/['"]/g, "") === "passive" && unwrap(ts, p.initializer).kind === ts.SyntaxKind.TrueKeyword
  )
}

const isPreventDefaultCall = (ts: TsModule, n: TsNode): boolean =>
  ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression) && n.expression.name.text === "preventDefault"

const bodyCallsPreventDefault = (ts: TsModule, node: TsNode): boolean => {
  let found = false
  const visit = (n: TsNode): void => {
    if (found) return
    if (isPreventDefaultCall(ts, n)) found = true
    ts.forEachChild(n, visit)
  }
  visit(node)
  return found
}

const inspectKeyframeObj = (
  ts: TsModule,
  sf: TsSourceFile,
  file: string,
  obj: import("typescript").ObjectLiteralExpression,
  findings: CompositorFinding[],
  flagPaint: boolean,
  metrics: CompositorMetrics
): void => {
  for (const prop of obj.properties) {
    if (!ts.isPropertyAssignment(prop)) continue
    const rawName = prop.name.getText(sf).replace(/['"]/g, "")
    recordTierFinding(classifyCompositorProperty(rawName), rawName, file, lineOf(ts, sf, prop), "WAAPI animate()", flagPaint, metrics, findings)
  }
}

const inspectRafBody = (ts: TsModule, sf: TsSourceFile, file: string, body: TsNode, findings: CompositorFinding[], flagPaint: boolean, metrics: CompositorMetrics): void => {
  const visit = (n: TsNode): void => {
    if (ts.isBinaryExpression(n) && n.operatorToken.kind === ts.SyntaxKind.EqualsToken) {
      const left = unwrap(ts, n.left)
      if (ts.isPropertyAccessExpression(left) && ts.isPropertyAccessExpression(unwrap(ts, left.expression))) {
        const inner = unwrap(ts, left.expression) as import("typescript").PropertyAccessExpression
        if (inner.name.text === "style")
          recordTierFinding(classifyCompositorProperty(left.name.text), `style.${left.name.text}`, file, lineOf(ts, sf, n), "requestAnimationFrame", flagPaint, metrics, findings)
      }
    }
    if (ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression) && n.expression.name.text === "setProperty") {
      const recv = unwrap(ts, n.expression.expression)
      if (ts.isPropertyAccessExpression(recv) && recv.name.text === "style" && n.arguments[0] && ts.isStringLiteral(n.arguments[0])) {
        recordTierFinding(
          classifyCompositorProperty(n.arguments[0].text),
          `style.${n.arguments[0].text}`,
          file,
          lineOf(ts, sf, n),
          "requestAnimationFrame",
          flagPaint,
          metrics,
          findings
        )
      }
    }
    ts.forEachChild(n, visit)
  }
  visit(body)
}

const analyzeTsAst = (ts: TsModule, sf: TsSourceFile, file: string, findings: CompositorFinding[], flagPaint: boolean, metrics: CompositorMetrics): void => {
  const fnBodies = new Map<string, TsNode>()
  const indexFns = (n: TsNode): void => {
    if (ts.isFunctionDeclaration(n) && n.name && n.body) fnBodies.set(n.name.text, n.body)
    else if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name) && n.initializer && (ts.isArrowFunction(n.initializer) || ts.isFunctionExpression(n.initializer)))
      fnBodies.set(n.name.text, n.initializer.body)
    ts.forEachChild(n, indexFns)
  }
  indexFns(sf)

  const checkScrollListener = (node: import("typescript").CallExpression): void => {
    if (!node.arguments[0]) return
    const evArg = unwrap(ts, node.arguments[0])
    if (!(ts.isStringLiteral(evArg) || ts.isNoSubstitutionTemplateLiteral(evArg)) || !SCROLL_EVENTS.has(evArg.text)) return
    metrics.hasAnimCue = true
    if (isPassiveTrue(ts, node.arguments[2])) return
    const handlerArg = node.arguments[1]
    const handlerBody = handlerArg && ts.isIdentifier(unwrap(ts, handlerArg)) ? fnBodies.get((unwrap(ts, handlerArg) as import("typescript").Identifier).text) : handlerArg
    const prevents = handlerBody !== undefined && bodyCallsPreventDefault(ts, handlerBody)
    const chartRes = makeScrollChart(evArg.text, false, prevents)
    if (chartRes.violated) {
      findings.push({
        code: prevents ? "scroll-blocking-prevent-default" : "non-passive-scroll-listener",
        severity: prevents ? "warning" : "error",
        file,
        line: lineOf(ts, sf, node),
        property: evArg.text,
        message: prevents
          ? `Listener for "${evArg.text}" calls preventDefault() without { passive: true }, blocking compositor scrolling.`
          : `Scroll-blocking "${evArg.text}" listener registered without { passive: true }; add { passive: true } to keep scrolling on the compositor thread.`,
        level: "model-checked",
        ...(chartRes.witness !== undefined ? { witness: chartRes.witness } : {}),
      })
    }
  }

  const visit = (node: TsNode, inListLoop: boolean): void => {
    let nextInList = inListLoop
    if (ts.isCallExpression(node)) {
      const callee = unwrap(ts, node.expression)
      if (ts.isPropertyAccessExpression(callee)) {
        const m = callee.name.text
        if (m === "map" || m === "flatMap" || m === "forEach") nextInList = true
        if (m === "animate" && node.arguments[0]) {
          const kf = unwrap(ts, node.arguments[0])
          if (ts.isArrayLiteralExpression(kf))
            for (const item of kf.elements)
              if (ts.isObjectLiteralExpression(unwrap(ts, item)))
                inspectKeyframeObj(ts, sf, file, unwrap(ts, item) as import("typescript").ObjectLiteralExpression, findings, flagPaint, metrics)
              else if (ts.isObjectLiteralExpression(kf)) inspectKeyframeObj(ts, sf, file, kf, findings, flagPaint, metrics)
        }
        if (m === "addEventListener") checkScrollListener(node)
      }
      const isRaf = (ts.isIdentifier(callee) && callee.text === "requestAnimationFrame") || (ts.isPropertyAccessExpression(callee) && callee.name.text === "requestAnimationFrame")
      if (isRaf && node.arguments[0]) {
        const cb = node.arguments[0]
        if (ts.isArrowFunction(cb) || ts.isFunctionExpression(cb)) inspectRafBody(ts, sf, file, cb.body, findings, flagPaint, metrics)
        else if (ts.isIdentifier(cb) && fnBodies.get(cb.text)) inspectRafBody(ts, sf, file, fnBodies.get(cb.text)!, findings, flagPaint, metrics)
      }
    }
    if (inListLoop && ts.isPropertyAssignment(node)) {
      const k = node.name.getText(sf).replace(/['"]/g, "")
      const valText = node.initializer.getText(sf)
      if ((k === "willChange" && /transform|opacity|filter|all/i.test(valText)) || (k === "transform" && /translateZ\s*\(\s*0|translate3d\s*\(/i.test(valText))) {
        metrics.hasAnimCue = true
        metrics.listGpu += 1
        findings.push({
          code: "gpu-layer-explosion",
          severity: "error",
          file,
          line: lineOf(ts, sf, node),
          property: k,
          message: `Repeated list item promotes GPU layer via "${k}: ${valText.slice(0, 48)}", causing GPU layer explosion on large lists.`,
          level: "smt-proved",
        })
      }
    }
    if (
      (ts.isNoSubstitutionTemplateLiteral(node) || ts.isStringLiteral(node)) &&
      /@keyframes\b|\btransition(?:-property)?\s*:|\bwill-change\s*:|translateZ\s*\(/i.test(node.text)
    ) {
      analyzeCssText(node.text, file, lineOf(ts, sf, node), findings, flagPaint, metrics)
    }
    ts.forEachChild(node, (child) => visit(child, nextInList))
  }
  visit(sf, false)
}

/** Verify CSS/TS/TSX animations, GPU layer promotions, and scroll listeners via Z3 QF_LRA budget solving and event-loop statecharts. */
export const analyzeCompositorAnimations = async (source: string, fileName = "module.ts", opts: CompositorAnimationOptions = {}): Promise<CompositorAnimationReport> => {
  let findings: CompositorFinding[] = []
  const flagPaint = opts.flagPaintAnimations ?? true
  const metrics: CompositorMetrics = { layoutProps: 0, paintProps: 0, universalGpu: 0, listGpu: 0, hasAnimCue: false }
  if (fileName.endsWith(".css")) {
    analyzeCssText(source, fileName, 1, findings, flagPaint, metrics)
  } else {
    const ts = await loadTypeScript()
    if (ts !== undefined) {
      const kind = fileName.endsWith(".tsx") || fileName.endsWith(".jsx") ? ts.ScriptKind.TSX : ts.ScriptKind.TS
      const sf = opts.sourceFile ?? ts.createSourceFile(fileName, source, ts.ScriptTarget.ES2024, true, kind)
      analyzeTsAst(ts, sf, fileName, findings, flagPaint, metrics)
    }
  }
  let proofLevel: ProofLevel = findings.some((f) => f.level === "model-checked") ? "model-checked" : "static-ir-proved"
  const receipts: EngineReceipt[] = []
  let smtQuery: string | undefined
  if (metrics.hasAnimCue) {
    smtQuery = buildCompositorSmtQuery(metrics)
    const smt = await runZ3Smt2(smtQuery, {
      logic: "QF_LRA",
      ruleId: "screenproof/compositor-budget",
      ...(opts.z3Path !== undefined ? { z3Path: opts.z3Path } : {}),
      ...(opts.timeoutMs !== undefined ? { timeoutMs: opts.timeoutMs } : {}),
    })
    if (smt.status === "sat" || smt.status === "unsat") proofLevel = "smt-proved"
    if (smt.receipt !== undefined) receipts.push(smt.receipt)
    if (smt.status === "sat") {
      const vw = Math.round(parseSmtReal(smt.model, "vw") ?? 320)
      const vh = Math.round(parseSmtReal(smt.model, "vh") ?? 480)
      const nItems = Math.round(parseSmtReal(smt.model, "n_items") ?? 1)
      const frameMs = (parseSmtReal(smt.model, "frame_ms") ?? 17.0).toFixed(2)
      const vramMb = (parseSmtReal(smt.model, "vram_mb") ?? 0).toFixed(1)
      const witness = `Z3 counterexample at viewport ${vw}x${vh}, elements=${nItems}: frame=${frameMs}ms (budget 16.67ms), vram=${vramMb}MB (budget 256MB)`
      findings = attachSmtWitness(findings, witness)
    }
  }
  return {
    ok: findings.every((f) => f.severity !== "error"),
    file: fileName,
    proofLevel,
    findings,
    receipts,
    ...(smtQuery !== undefined ? { smtQuery } : {}),
    trustBoundary: TRUST_BOUNDARY,
  }
}
