// lemmascript-exempt(io-adapter): Compositor-layer property lattice, GPU layer explosion, and scroll-blocking listener verifier.
import type { ProofLevel, TrustBoundaryItem } from "../../../receipt"
import { loadTypeScript } from "../../hir"

type TsModule = typeof import("typescript")
type TsNode = import("typescript").Node
type TsSourceFile = import("typescript").SourceFile

/** Blink/WebKit compositor animation tier lattice: CompositorOnly < PaintTriggering < LayoutTriggering. */
export type CompositorTier = "CompositorOnly" | "PaintTriggering" | "LayoutTriggering"

/** Finding codes emitted by the compositor-animation verifier. */
export type CompositorFindingCode =
  | "layout-triggering-animation"
  | "paint-triggering-animation"
  | "transition-all"
  | "gpu-layer-explosion"
  | "non-passive-scroll-listener"
  | "scroll-blocking-prevent-default"

/** Structured finding emitted by `analyzeCompositorAnimations`. */
export interface CompositorFinding {
  readonly code: CompositorFindingCode
  readonly severity: "error" | "warning"
  readonly file: string
  readonly line: number
  readonly property: string
  readonly tier?: CompositorTier
  readonly message: string
  readonly level: ProofLevel
}

/** Options controlling `analyzeCompositorAnimations`. */
export interface CompositorAnimationOptions {
  readonly sourceFile?: TsSourceFile
  readonly flagPaintAnimations?: boolean
}

/** Structured report returned by `analyzeCompositorAnimations`. */
export interface CompositorAnimationReport {
  readonly ok: boolean
  readonly file: string
  readonly proofLevel: ProofLevel
  readonly findings: readonly CompositorFinding[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
}

const COMPOSITOR_TRUST_BOUNDARY: readonly TrustBoundaryItem[] = [
  {
    surface: "Runtime CSS cascade and compositor heuristics",
    reason: "Static analysis classifies declared animated properties and listener flags without executing browser layer squashing.",
    mitigation: "Confirm compositor frame pacing with auditPageJank in Chromium.",
  },
]

const COMPOSITOR_ONLY = new Set(["transform", "opacity", "filter", "clip-path", "translate", "scale", "rotate"])
const PAINT_TRIGGERING = new Set(["background", "background-color", "color", "box-shadow", "border-color", "border-radius", "outline", "text-shadow"])
const LAYOUT_TRIGGERING = new Set([
  "width",
  "height",
  "top",
  "left",
  "right",
  "bottom",
  "margin",
  "margin-top",
  "margin-right",
  "margin-bottom",
  "margin-left",
  "padding",
  "padding-top",
  "padding-right",
  "padding-bottom",
  "padding-left",
  "font-size",
  "gap",
  "row-gap",
  "column-gap",
  "border-width",
  "flex",
  "flex-basis",
  "flex-grow",
  "flex-shrink",
])

const SCROLL_BLOCKING_EVENTS = new Set(["scroll", "wheel", "touchstart", "touchmove"])
const LIST_ITEM_SELECTOR_RE = /(?:^|[\s,>+~])(?:li|tr|\.item|\.row|\.card|\.cell|\[data-item)/i
const UNIVERSAL_SELECTOR_RE = /^\s*\*\s*(?:,|$)/

const toKebab = (raw: string): string =>
  raw
    .trim()
    .replace(/([a-z0-9])([A-Z])/g, "$1-$2")
    .toLowerCase()

/** Classify a CSS or DOM style property name against the compositor property lattice. */
export const classifyCompositorProperty = (prop: string): CompositorTier | "unknown" => {
  const k = toKebab(prop)
  if (COMPOSITOR_ONLY.has(k)) return "CompositorOnly"
  if (PAINT_TRIGGERING.has(k)) return "PaintTriggering"
  if (LAYOUT_TRIGGERING.has(k) || k.startsWith("grid-")) return "LayoutTriggering"
  return "unknown"
}

const lineAt = (text: string, offset: number): number => {
  let line = 1
  for (let i = 0; i < offset && i < text.length; i += 1) if (text.charCodeAt(i) === 10) line += 1
  return line
}

const analyzeCssText = (css: string, file: string, baseLine: number, findings: CompositorFinding[], flagPaint: boolean): void => {
  const keyframeRe = /@keyframes\s+([\w-]+)\s*\{((?:[^{}]|\{[^{}]*\})*)\}/gi
  for (let m = keyframeRe.exec(css); m !== null; m = keyframeRe.exec(css)) {
    const kfName = m[1] ?? "anonymous"
    const body = m[2] ?? ""
    const bodyOffset = m.index + m[0].indexOf(body)
    const declRe = /([a-z-]+)\s*:\s*([^;}\n]+)/gi
    for (let d = declRe.exec(body); d !== null; d = declRe.exec(body)) {
      const prop = (d[1] ?? "").toLowerCase()
      const tier = classifyCompositorProperty(prop)
      const line = baseLine + lineAt(css, bodyOffset + d.index) - 1
      if (tier === "LayoutTriggering") {
        findings.push({
          code: "layout-triggering-animation",
          severity: "error",
          file,
          line,
          property: prop,
          tier,
          message: `@keyframes ${kfName} animates LayoutTriggering property "${prop}", forcing main-thread layout and paint every frame.`,
          level: "static-ir-proved",
        })
      } else if (tier === "PaintTriggering" && flagPaint) {
        findings.push({
          code: "paint-triggering-animation",
          severity: "warning",
          file,
          line,
          property: prop,
          tier,
          message: `@keyframes ${kfName} animates PaintTriggering property "${prop}", causing main-thread repaints every frame.`,
          level: "static-ir-proved",
        })
      }
    }
  }

  const transitionRe = /\b(transition(?:-property)?)\s*:\s*([^;}\n]+)/gi
  for (let m = transitionRe.exec(css); m !== null; m = transitionRe.exec(css)) {
    const rawVal = (m[2] ?? "").trim()
    const line = baseLine + lineAt(css, m.index) - 1
    for (const part of rawVal.split(",")) {
      const token = part.trim().split(/\s+/)[0]?.toLowerCase() ?? ""
      if (token.length === 0 || token === "none") continue
      if (token === "all") {
        findings.push({
          code: "transition-all",
          severity: "warning",
          file,
          line,
          property: "all",
          message: `CSS "${m[1]}: all" can implicitly animate LayoutTriggering properties; list compositor-only properties explicitly.`,
          level: "static-ir-proved",
        })
        continue
      }
      const tier = classifyCompositorProperty(token)
      if (tier === "LayoutTriggering") {
        findings.push({
          code: "layout-triggering-animation",
          severity: "error",
          file,
          line,
          property: token,
          tier,
          message: `CSS transition animates LayoutTriggering property "${token}", triggering main-thread layout every frame.`,
          level: "static-ir-proved",
        })
      } else if (tier === "PaintTriggering" && flagPaint) {
        findings.push({
          code: "paint-triggering-animation",
          severity: "warning",
          file,
          line,
          property: token,
          tier,
          message: `CSS transition animates PaintTriggering property "${token}", causing main-thread repaints.`,
          level: "static-ir-proved",
        })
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
    const line = baseLine + lineAt(css, m.index) - 1
    if (UNIVERSAL_SELECTOR_RE.test(selector) || selector === "*") {
      findings.push({
        code: "gpu-layer-explosion",
        severity: "error",
        file,
        line,
        property: "will-change/translateZ",
        message: `Universal selector "${selector}" promotes every element to its own GPU compositor layer, risking layer explosion and VRAM exhaustion.`,
        level: "static-ir-proved",
      })
    } else if (LIST_ITEM_SELECTOR_RE.test(selector)) {
      findings.push({
        code: "gpu-layer-explosion",
        severity: "warning",
        file,
        line,
        property: "will-change/translateZ",
        message: `List-item selector "${selector}" eagerly promotes repeated items to GPU layers; apply will-change only during active animation.`,
        level: "static-ir-proved",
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
  for (const prop of opt.properties) {
    if (ts.isPropertyAssignment(prop) && prop.name.getText().replace(/['"]/g, "") === "passive") {
      return unwrap(ts, prop.initializer).kind === ts.SyntaxKind.TrueKeyword
    }
  }
  return false
}

const bodyCallsPreventDefault = (ts: TsModule, node: TsNode): boolean => {
  let found = false
  const visit = (n: TsNode): void => {
    if (found) return
    if (ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression) && n.expression.name.text === "preventDefault") {
      found = true
      return
    }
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
  flagPaint: boolean
): void => {
  for (const prop of obj.properties) {
    if (!ts.isPropertyAssignment(prop)) continue
    const rawName = prop.name.getText(sf).replace(/['"]/g, "")
    const tier = classifyCompositorProperty(rawName)
    const line = lineOf(ts, sf, prop)
    if (tier === "LayoutTriggering") {
      findings.push({
        code: "layout-triggering-animation",
        severity: "error",
        file,
        line,
        property: rawName,
        tier,
        message: `WAAPI animate() mutates LayoutTriggering property "${rawName}", forcing main-thread layout and paint every frame.`,
        level: "static-ir-proved",
      })
    } else if (tier === "PaintTriggering" && flagPaint) {
      findings.push({
        code: "paint-triggering-animation",
        severity: "warning",
        file,
        line,
        property: rawName,
        tier,
        message: `WAAPI animate() mutates PaintTriggering property "${rawName}", causing main-thread repaints every frame.`,
        level: "static-ir-proved",
      })
    }
  }
}

const analyzeTsAst = (ts: TsModule, sf: TsSourceFile, file: string, findings: CompositorFinding[], flagPaint: boolean): void => {
  const fnBodies = new Map<string, TsNode>()
  const indexFns = (n: TsNode): void => {
    if (ts.isFunctionDeclaration(n) && n.name && n.body) fnBodies.set(n.name.text, n.body)
    else if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name) && n.initializer && (ts.isArrowFunction(n.initializer) || ts.isFunctionExpression(n.initializer))) {
      fnBodies.set(n.name.text, n.initializer.body)
    }
    ts.forEachChild(n, indexFns)
  }
  indexFns(sf)

  const inspectRafBody = (body: TsNode): void => {
    const visit = (n: TsNode): void => {
      if (ts.isBinaryExpression(n) && n.operatorToken.kind === ts.SyntaxKind.EqualsToken) {
        const left = unwrap(ts, n.left)
        if (
          ts.isPropertyAccessExpression(left) &&
          ts.isPropertyAccessExpression(unwrap(ts, left.expression)) &&
          (unwrap(ts, left.expression) as import("typescript").PropertyAccessExpression).name.text === "style"
        ) {
          const prop = left.name.text
          const tier = classifyCompositorProperty(prop)
          if (tier === "LayoutTriggering") {
            findings.push({
              code: "layout-triggering-animation",
              severity: "error",
              file,
              line: lineOf(ts, sf, n),
              property: `style.${prop}`,
              tier,
              message: `requestAnimationFrame mutates LayoutTriggering property "style.${prop}", forcing main-thread layout and paint every frame.`,
              level: "static-ir-proved",
            })
          } else if (tier === "PaintTriggering" && flagPaint) {
            findings.push({
              code: "paint-triggering-animation",
              severity: "warning",
              file,
              line: lineOf(ts, sf, n),
              property: `style.${prop}`,
              tier,
              message: `requestAnimationFrame mutates PaintTriggering property "style.${prop}", causing main-thread repaints every frame.`,
              level: "static-ir-proved",
            })
          }
        }
      }
      if (ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression) && n.expression.name.text === "setProperty") {
        const recv = unwrap(ts, n.expression.expression)
        if (ts.isPropertyAccessExpression(recv) && recv.name.text === "style" && n.arguments[0] && ts.isStringLiteral(n.arguments[0])) {
          const prop = n.arguments[0].text
          const tier = classifyCompositorProperty(prop)
          if (tier === "LayoutTriggering") {
            findings.push({
              code: "layout-triggering-animation",
              severity: "error",
              file,
              line: lineOf(ts, sf, n),
              property: `style.${prop}`,
              tier,
              message: `requestAnimationFrame calls style.setProperty("${prop}"), forcing main-thread layout every frame.`,
              level: "static-ir-proved",
            })
          }
        }
      }
      ts.forEachChild(n, visit)
    }
    visit(body)
  }

  const visit = (node: TsNode, inListLoop: boolean): void => {
    let nextInList = inListLoop
    if (ts.isCallExpression(node)) {
      const callee = unwrap(ts, node.expression)
      if (ts.isPropertyAccessExpression(callee)) {
        const method = callee.name.text
        if (method === "map" || method === "flatMap" || method === "forEach") nextInList = true
        if (method === "animate" && node.arguments[0]) {
          const kf = unwrap(ts, node.arguments[0])
          if (ts.isArrayLiteralExpression(kf)) {
            for (const item of kf.elements)
              if (ts.isObjectLiteralExpression(unwrap(ts, item)))
                inspectKeyframeObj(ts, sf, file, unwrap(ts, item) as import("typescript").ObjectLiteralExpression, findings, flagPaint)
          } else if (ts.isObjectLiteralExpression(kf)) {
            inspectKeyframeObj(ts, sf, file, kf, findings, flagPaint)
          }
        }
        if (method === "addEventListener" && node.arguments[0]) {
          const evArg = unwrap(ts, node.arguments[0])
          if ((ts.isStringLiteral(evArg) || ts.isNoSubstitutionTemplateLiteral(evArg)) && SCROLL_BLOCKING_EVENTS.has(evArg.text)) {
            if (!isPassiveTrue(ts, node.arguments[2])) {
              const handlerArg = node.arguments[1]
              const handlerBody =
                handlerArg && ts.isIdentifier(unwrap(ts, handlerArg)) ? fnBodies.get((unwrap(ts, handlerArg) as import("typescript").Identifier).text) : handlerArg
              const prevents = handlerBody !== undefined && bodyCallsPreventDefault(ts, handlerBody)
              findings.push({
                code: prevents ? "scroll-blocking-prevent-default" : "non-passive-scroll-listener",
                severity: prevents ? "warning" : "error",
                file,
                line: lineOf(ts, sf, node),
                property: evArg.text,
                message: prevents
                  ? `Listener for "${evArg.text}" calls preventDefault() without { passive: true }, blocking compositor scrolling.`
                  : `Scroll-blocking "${evArg.text}" listener registered without { passive: true }; add { passive: true } to keep scrolling on the compositor thread.`,
                level: "static-ir-proved",
              })
            }
          }
        }
      }
      if ((ts.isIdentifier(callee) && callee.text === "requestAnimationFrame") || (ts.isPropertyAccessExpression(callee) && callee.name.text === "requestAnimationFrame")) {
        const cb = node.arguments[0]
        if (cb && (ts.isArrowFunction(cb) || ts.isFunctionExpression(cb))) inspectRafBody(cb.body)
        else if (cb && ts.isIdentifier(cb)) {
          const target = fnBodies.get(cb.text)
          if (target) inspectRafBody(target)
        }
      }
    }

    if (inListLoop && ts.isPropertyAssignment(node)) {
      const k = node.name.getText(sf).replace(/['"]/g, "")
      const valText = node.initializer.getText(sf)
      if ((k === "willChange" && /transform|opacity|filter|all/i.test(valText)) || (k === "transform" && /translateZ\s*\(\s*0|translate3d\s*\(/i.test(valText))) {
        findings.push({
          code: "gpu-layer-explosion",
          severity: "error",
          file,
          line: lineOf(ts, sf, node),
          property: k,
          message: `Repeated list item promotes GPU layer via "${k}: ${valText.slice(0, 48)}", causing GPU layer explosion on large lists.`,
          level: "static-ir-proved",
        })
      }
    }

    if (ts.isNoSubstitutionTemplateLiteral(node) || ts.isStringLiteral(node)) {
      const text = node.text
      if (/@keyframes\b|\btransition(?:-property)?\s*:|\bwill-change\s*:|translateZ\s*\(/i.test(text)) {
        analyzeCssText(text, file, lineOf(ts, sf, node), findings, flagPaint)
      }
    }

    ts.forEachChild(node, (child) => visit(child, nextInList))
  }
  visit(sf, false)
}

/** Verify CSS/TS/TSX animations, GPU layer promotions, and scroll listeners against the compositor lattice. */
export const analyzeCompositorAnimations = async (source: string, fileName = "module.ts", opts: CompositorAnimationOptions = {}): Promise<CompositorAnimationReport> => {
  const findings: CompositorFinding[] = []
  const flagPaint = opts.flagPaintAnimations ?? true
  if (fileName.endsWith(".css")) {
    analyzeCssText(source, fileName, 1, findings, flagPaint)
  } else {
    const ts = await loadTypeScript()
    if (ts !== undefined) {
      const kind = fileName.endsWith(".tsx") || fileName.endsWith(".jsx") ? ts.ScriptKind.TSX : ts.ScriptKind.TS
      const sf = opts.sourceFile ?? ts.createSourceFile(fileName, source, ts.ScriptTarget.ES2024, true, kind)
      analyzeTsAst(ts, sf, fileName, findings, flagPaint)
    }
  }
  return {
    ok: findings.every((f) => f.severity !== "error"),
    file: fileName,
    proofLevel: "static-ir-proved",
    findings,
    trustBoundary: COMPOSITOR_TRUST_BOUNDARY,
  }
}
