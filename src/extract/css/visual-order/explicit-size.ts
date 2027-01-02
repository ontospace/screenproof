// Pure TypeScript JSX AST classifier for explicit <img> dimensions and out-of-flow positioning (P17 CLS).
import type { Expression, JsxAttributeLike, JsxOpeningElement, JsxSelfClosingElement, Node, SourceFile } from "../../../lang/ts"
import { lineOf, unwrapExpr, type TsModule } from "../../../verify/ast-utils"
import type { ReceiptClaim, ReceiptFinding } from "../../../receipt"

export type ImageSizingStatus = "explicit-size" | "out-of-flow" | "unsized" | "unknown"

export interface ImageSizingCheck {
  readonly file: string
  readonly line: number
  readonly status: ImageSizingStatus
  readonly reason: string
}

const TW_SIZE_TOKEN_RE = /^(?:size|w|h)-(?:\d+(?:\.\d+)?|px|full|screen|auto|min|max|fit|\d+\/\d+|\[[^\]]+\])$/
const TW_ASPECT_TOKEN_RE = /^aspect-(?:square|video|\d+\/\d+|\[[^\]]+\])$/

const classStringsFromExpr = (ts: TsModule, expr: Expression, out: string[]): void => {
  const inner = unwrapExpr(ts, expr)
  if (ts.isStringLiteral(inner) || ts.isNoSubstitutionTemplateLiteral(inner)) {
    out.push(inner.text)
  } else if (ts.isTemplateExpression(inner)) {
    out.push(inner.head.text)
    for (const span of inner.templateSpans) out.push(span.literal.text)
  } else if (ts.isCallExpression(inner)) {
    const callee = inner.expression
    const name = ts.isIdentifier(callee) ? callee.text : ts.isPropertyAccessExpression(callee) ? callee.name.text : ""
    if (name === "cn" || name === "clsx" || name === "classNames" || name === "twMerge" || name === "cva") {
      for (const arg of inner.arguments) classStringsFromExpr(ts, arg, out)
    }
  }
}

const analyzeTailwindClasses = (classes: readonly string[]): { readonly outOfFlow: boolean; readonly sized: boolean } => {
  let hasW = false
  let hasH = false
  let hasSize = false
  let hasAspect = false
  let outOfFlow = false
  for (const raw of classes) {
    for (const token of raw.split(/\s+/)) {
      if (!token) continue
      // Only unprefixed classes hold across every viewport and interaction state.
      if (token.includes(":")) continue
      if (token === "fixed" || token === "absolute") outOfFlow = true
      if (token.startsWith("size-") && TW_SIZE_TOKEN_RE.test(token)) hasSize = true
      else if (token.startsWith("w-") && TW_SIZE_TOKEN_RE.test(token)) hasW = true
      else if (token.startsWith("h-") && TW_SIZE_TOKEN_RE.test(token)) hasH = true
      else if (token.startsWith("aspect-") && TW_ASPECT_TOKEN_RE.test(token)) hasAspect = true
    }
  }
  return { outOfFlow, sized: hasSize || (hasW && hasH) || (hasAspect && (hasW || hasH)) }
}

const attrName = (ts: TsModule, attr: JsxAttributeLike): string | undefined => (ts.isJsxAttribute(attr) && ts.isIdentifier(attr.name) ? attr.name.text : undefined)

const hasPositiveDimensionValue = (ts: TsModule, attr: import("../../../lang/ts").JsxAttribute): boolean => {
  const init = attr.initializer
  if (!init) return false
  if (ts.isStringLiteral(init)) {
    const n = Number.parseFloat(init.text)
    return init.text.trim().length > 0 && (Number.isFinite(n) ? n > 0 : /^\d+(?:\.\d+)?(?:px|rem|em|vw|vh|%)?$/i.test(init.text.trim()))
  }
  if (!ts.isJsxExpression(init) || !init.expression) return false
  const expr = unwrapExpr(ts, init.expression)
  if (ts.isNumericLiteral(expr)) return Number(expr.text) > 0
  if (ts.isStringLiteral(expr) || ts.isNoSubstitutionTemplateLiteral(expr)) return expr.text.trim().length > 0
  // Any non-undefined dynamic dimension expression (e.g. width={size}) reserves a dimension unless explicitly undefined/null.
  return expr.kind !== ts.SyntaxKind.UndefinedKeyword && expr.kind !== ts.SyntaxKind.NullKeyword
}

const analyzeInlineStyle = (ts: TsModule, attr: import("../../../lang/ts").JsxAttribute): { readonly outOfFlow: boolean; readonly sized: boolean } => {
  if (!attr.initializer || !ts.isJsxExpression(attr.initializer) || !attr.initializer.expression) return { outOfFlow: false, sized: false }
  const expr = unwrapExpr(ts, attr.initializer.expression)
  if (!ts.isObjectLiteralExpression(expr)) return { outOfFlow: false, sized: false }
  let hasW = false
  let hasH = false
  let hasAspect = false
  let outOfFlow = false
  for (const prop of expr.properties) {
    if (!ts.isPropertyAssignment(prop)) continue
    const key = ts.isIdentifier(prop.name) ? prop.name.text : ts.isStringLiteral(prop.name) ? prop.name.text : ""
    const val = unwrapExpr(ts, prop.initializer)
    if (key === "width" && val.kind !== ts.SyntaxKind.UndefinedKeyword && val.kind !== ts.SyntaxKind.NullKeyword) hasW = true
    if (key === "height" && val.kind !== ts.SyntaxKind.UndefinedKeyword && val.kind !== ts.SyntaxKind.NullKeyword) hasH = true
    if (key === "aspectRatio" && val.kind !== ts.SyntaxKind.UndefinedKeyword && val.kind !== ts.SyntaxKind.NullKeyword) hasAspect = true
    if (key === "position" && (ts.isStringLiteral(val) || ts.isNoSubstitutionTemplateLiteral(val)) && (val.text === "fixed" || val.text === "absolute")) {
      outOfFlow = true
    }
  }
  return { outOfFlow, sized: (hasW && hasH) || hasAspect }
}

export const classifyJsxImage = (ts: TsModule, open: JsxOpeningElement | JsxSelfClosingElement): { readonly status: ImageSizingStatus; readonly reason: string } => {
  let hasWidth = false
  let hasHeight = false
  let hasSpread = false
  let hasDynamicClass = false
  const classes: string[] = []
  let styleInfo = { outOfFlow: false, sized: false }

  for (const prop of open.attributes.properties) {
    if (ts.isJsxSpreadAttribute(prop)) {
      hasSpread = true
      continue
    }
    const name = attrName(ts, prop)
    if (!name || !ts.isJsxAttribute(prop)) continue
    if (name === "width") hasWidth = hasPositiveDimensionValue(ts, prop)
    else if (name === "height") hasHeight = hasPositiveDimensionValue(ts, prop)
    else if (name === "style") styleInfo = analyzeInlineStyle(ts, prop)
    else if (name === "className" || name === "class") {
      if (prop.initializer && ts.isStringLiteral(prop.initializer)) classes.push(prop.initializer.text)
      else if (prop.initializer && ts.isJsxExpression(prop.initializer) && prop.initializer.expression) {
        const before = classes.length
        classStringsFromExpr(ts, prop.initializer.expression, classes)
        if (classes.length === before) hasDynamicClass = true
      }
    }
  }

  const tw = analyzeTailwindClasses(classes)
  if (tw.outOfFlow || styleInfo.outOfFlow) return { status: "out-of-flow", reason: "Element uses fixed or absolute positioning and does not shift sibling flow." }
  if (hasWidth && hasHeight) return { status: "explicit-size", reason: "<img> declares explicit width and height attributes." }
  if (styleInfo.sized) return { status: "explicit-size", reason: "<img> declares explicit inline style dimensions or aspect-ratio." }
  if (tw.sized) return { status: "explicit-size", reason: "<img> declares explicit unprefixed Tailwind size/width+height/aspect utility classes." }
  if (hasSpread || hasDynamicClass) return { status: "unknown", reason: "<img> sizing depends on spread or dynamic className attributes." }
  return { status: "unsized", reason: "<img> omits explicit width/height, aspect-ratio, or out-of-flow positioning, risking Cumulative Layout Shift on load." }
}

/** Walk the TypeScript JSX AST (never comments or strings) to classify every literal `<img>` element. */
export const collectJsxImageChecks = (ts: TsModule, sf: SourceFile, file: string): readonly ImageSizingCheck[] => {
  const checks: ImageSizingCheck[] = []
  const visit = (node: Node): void => {
    if (ts.isJsxOpeningElement(node) || ts.isJsxSelfClosingElement(node)) {
      if (ts.isIdentifier(node.tagName) && node.tagName.text === "img") {
        const { status, reason } = classifyJsxImage(ts, node)
        checks.push({ file, line: lineOf(sf, node), status, reason })
      }
    }
    ts.forEachChild(node, visit)
  }
  visit(sf)
  return checks
}

export const applyJsxImageChecks = (
  checks: readonly ImageSizingCheck[],
  findings: ReceiptFinding[],
  proved: ReceiptClaim[]
): { readonly hasUnsized: boolean; readonly hasUnknown: boolean; readonly explicitCount: number } => {
  let hasUnsized = false
  let hasUnknown = false
  let explicitCount = 0
  for (const check of checks) {
    const location = `${check.file}:${check.line}`
    if (check.status === "explicit-size" || check.status === "out-of-flow") {
      explicitCount++
      proved.push({
        ruleId: "performance/cls-zero",
        file: check.file,
        line: check.line,
        subject: `${location} (<img>)`,
        level: "static-ir-proved",
        property: "Intrinsic media box does not shift sibling layout on settlement",
        detail: check.reason,
      })
    } else if (check.status === "unsized") {
      hasUnsized = true
      findings.push({
        code: "performance/cls-zero",
        location,
        severity: "error",
        level: "static-ir-proved",
        message: check.reason,
      })
    } else {
      hasUnknown = true
    }
  }
  return { hasUnsized, hasUnknown, explicitCount }
}
