// lemmascript-exempt(io-adapter): AST-backed DOM, JSX link security, and button accessibility autofix rules.
import {
  collectNodes,
  containsPreventDefaultCall,
  findAncestor,
  findInnermostAtLine,
  findLocalFunctionBody,
  getStaticStringText,
  lineAtOffset,
  literalQuote,
  nodeCoversLine,
  unwrapExpr,
  type FixContext,
  type TextEdit,
  type TsExpression,
  type TsModule,
  type TsNode,
} from "./autofix-ast"

const SCROLL_EVENTS = new Set(["scroll", "wheel", "touchstart", "touchmove"])
const REQUIRED_REL_TOKENS = ["noopener", "noreferrer"] as const

type JsxOpenNode = import("typescript").JsxOpeningElement | import("typescript").JsxSelfClosingElement
type JsxAttr = import("typescript").JsxAttribute

const isJsxOpenNode = (ts: TsModule, node: TsNode): node is JsxOpenNode => ts.isJsxOpeningElement(node) || ts.isJsxSelfClosingElement(node)

const isAddEventListenerCall = (ts: TsModule, node: TsNode): node is import("typescript").CallExpression =>
  ts.isCallExpression(node) && ts.isPropertyAccessExpression(node.expression) && node.expression.name.text === "addEventListener"

const handlerCallsPreventDefault = (ctx: FixContext, handler: TsExpression | undefined): boolean => {
  if (handler === undefined) return false
  const inner = unwrapExpr(ctx.ts, handler)
  if (ctx.ts.isIdentifier(inner)) {
    const localBody = findLocalFunctionBody(ctx, inner.text)
    return localBody !== undefined && containsPreventDefaultCall(ctx.ts, localBody)
  }
  return containsPreventDefaultCall(ctx.ts, inner)
}

const hasPassiveOrSpread = (ts: TsModule, obj: import("typescript").ObjectLiteralExpression): boolean =>
  obj.properties.some((prop) => {
    if (ts.isSpreadAssignment(prop)) return true
    return ts.isPropertyAssignment(prop) || ts.isShorthandPropertyAssignment(prop) ? propNameText(ts, prop.name) === "passive" : false
  })

const propNameText = (ts: TsModule, name: import("typescript").PropertyName): string | undefined => {
  if (ts.isIdentifier(name) || ts.isStringLiteral(name)) return name.text
  return undefined
}

const editPassiveInOptions = (ctx: FixContext, call: import("typescript").CallExpression, optsArg: TsExpression, code: string): TextEdit | undefined => {
  const inner = unwrapExpr(ctx.ts, optsArg)
  if (!ctx.ts.isObjectLiteralExpression(inner)) return undefined
  if (hasPassiveOrSpread(ctx.ts, inner)) return undefined
  return insertPassiveProp(ctx, call, inner, code)
}

const insertPassiveProp = (ctx: FixContext, call: import("typescript").CallExpression, obj: import("typescript").ObjectLiteralExpression, code: string): TextEdit => {
  const openPos = obj.getStart(ctx.sf)
  const closePos = obj.getEnd() - 1
  const line = lineAtOffset(ctx.sf, call.getStart(ctx.sf))
  if (obj.properties.length === 0) return { start: openPos, end: obj.getEnd(), replacement: "{ passive: true }", code, line }
  const lastProp = obj.properties[obj.properties.length - 1]!
  const between = ctx.code.slice(lastProp.getEnd(), closePos)
  const commaIdx = between.indexOf(",")
  const start = commaIdx === -1 ? lastProp.getEnd() : lastProp.getEnd() + commaIdx + 1
  const sep = commaIdx === -1 ? ", " : " "
  return { start, end: closePos, replacement: `${sep}passive: true `, code, line }
}

const insertPassiveThirdArg = (ctx: FixContext, call: import("typescript").CallExpression, code: string): TextEdit | undefined => {
  const handler = call.arguments[1]
  if (handler === undefined) return undefined
  const line = lineAtOffset(ctx.sf, call.getStart(ctx.sf))
  const afterHandler = handler.getEnd()
  const closeParen = call.getEnd() - 1
  const between = ctx.code.slice(afterHandler, closeParen)
  const sep = between.trimStart().startsWith(",") ? " " : ", "
  const insertAt = between.trimStart().startsWith(",") ? afterHandler + between.indexOf(",") + 1 : afterHandler
  return { start: insertAt, end: insertAt, replacement: `${sep}{ passive: true }`, code, line }
}

const isEligibleScrollCall = (ctx: FixContext, call: import("typescript").CallExpression): boolean => {
  const evt = getStaticStringText(ctx.ts, call.arguments[0])
  if (evt === undefined || !SCROLL_EVENTS.has(evt)) return false
  return !handlerCallsPreventDefault(ctx, call.arguments[1])
}

/** Rule 1: `deep/jank/non-passive-scroll-listener`. */
export const fixNonPassiveScrollListener = (ctx: FixContext, line: number, code: string): TextEdit | undefined => {
  const call = findInnermostAtLine(ctx, line, (n): n is import("typescript").CallExpression => isAddEventListenerCall(ctx.ts, n))
  if (call === undefined || !isEligibleScrollCall(ctx, call)) return undefined
  const optsArg = call.arguments[2]
  return optsArg === undefined ? insertPassiveThirdArg(ctx, call, code) : editPassiveInOptions(ctx, call, optsArg, code)
}

const jsxTagText = (ctx: FixContext, node: JsxOpenNode): string => node.tagName.getText(ctx.sf)

const findJsxAttr = (ts: TsModule, node: JsxOpenNode, attrName: string): JsxAttr | undefined =>
  node.attributes.properties.find((p): p is JsxAttr => ts.isJsxAttribute(p) && p.name.getText() === attrName)

interface StaticJsxAttr {
  readonly value: string
  readonly raw: string
  readonly wrapped: boolean
  readonly node: TsNode
}

const getWrappedJsxString = (ts: TsModule, init: import("typescript").JsxExpression): StaticJsxAttr | undefined => {
  const expr = init.expression
  if (expr === undefined || !ts.isStringLiteral(expr)) return undefined
  return { value: expr.text, raw: expr.getText(), wrapped: true, node: init }
}

const getStaticJsxAttr = (ts: TsModule, attr: JsxAttr | undefined): StaticJsxAttr | undefined => {
  const init = attr?.initializer
  if (init === undefined) return undefined
  if (ts.isStringLiteral(init)) return { value: init.text, raw: init.getText(), wrapped: false, node: init }
  return ts.isJsxExpression(init) ? getWrappedJsxString(ts, init) : undefined
}

const mergeRelTokens = (existing: string): string | undefined => {
  const tokens = existing.split(/\s+/).filter((t) => t.length > 0)
  const lower = new Set(tokens.map((t) => t.toLowerCase()))
  const missing = REQUIRED_REL_TOKENS.filter((t) => !lower.has(t))
  if (missing.length === 0) return undefined
  return [...tokens, ...missing].join(" ")
}

const formatMergedRel = (relStatic: StaticJsxAttr, merged: string): string => {
  const quote = literalQuote(relStatic.raw)
  return relStatic.wrapped ? `{${quote}${merged}${quote}}` : `${quote}${merged}${quote}`
}

const replaceRelAttrEdit = (ctx: FixContext, relAttr: JsxAttr, line: number, code: string): TextEdit | undefined => {
  const relStatic = getStaticJsxAttr(ctx.ts, relAttr)
  const merged = relStatic === undefined ? undefined : mergeRelTokens(relStatic.value)
  if (relStatic === undefined || merged === undefined) return undefined
  return { start: relStatic.node.getStart(ctx.sf), end: relStatic.node.getEnd(), replacement: formatMergedRel(relStatic, merged), code, line }
}

const buildRelEdit = (ctx: FixContext, open: JsxOpenNode, targetAttr: JsxAttr, code: string): TextEdit | undefined => {
  const relAttr = findJsxAttr(ctx.ts, open, "rel")
  const line = lineAtOffset(ctx.sf, open.getStart(ctx.sf))
  if (relAttr !== undefined) return replaceRelAttrEdit(ctx, relAttr, line, code)
  const end = targetAttr.getEnd()
  return { start: end, end, replacement: ' rel="noopener noreferrer"', code, line }
}

const fixAnchorOpen = (ctx: FixContext, open: JsxOpenNode, code: string): TextEdit | undefined => {
  if (jsxTagText(ctx, open) !== "a") return undefined
  const targetAttr = findJsxAttr(ctx.ts, open, "target")
  const targetStatic = getStaticJsxAttr(ctx.ts, targetAttr)
  if (targetAttr === undefined || targetStatic?.value !== "_blank") return undefined
  return buildRelEdit(ctx, open, targetAttr, code)
}

/** Rule 3: `security/noopener` and `jsx-audit/target-blank` at a finding line. */
export const fixTargetBlankAtLine = (ctx: FixContext, line: number, code: string): TextEdit | undefined => {
  const opens = collectNodes(ctx.ts, ctx.sf, (n): n is JsxOpenNode => isJsxOpenNode(ctx.ts, n))
  const match = opens.find((open) => jsxTagText(ctx, open) === "a" && nodeCoversLine(ctx.sf, open, line))
  return match === undefined ? undefined : fixAnchorOpen(ctx, match, code)
}

/** Rule 3 (file scan): fix all `<a target="_blank">` missing/incomplete `rel` in JSX/TSX files. */
export const fixAllTargetBlank = (ctx: FixContext, code: string): TextEdit[] => {
  const opens = collectNodes(ctx.ts, ctx.sf, (n): n is JsxOpenNode => isJsxOpenNode(ctx.ts, n))
  const edits: TextEdit[] = []
  for (const open of opens) {
    const edit = fixAnchorOpen(ctx, open, code)
    if (edit !== undefined) edits.push(edit)
  }
  return edits
}

const isInsideFormJsx = (ctx: FixContext, node: TsNode): boolean =>
  findAncestor(node.parent, (cur): cur is import("typescript").JsxElement => ctx.ts.isJsxElement(cur) && cur.openingElement.tagName.getText(ctx.sf) === "form") !== undefined

const hasSpreadAttr = (ts: TsModule, open: JsxOpenNode): boolean => open.attributes.properties.some((p) => ts.isJsxSpreadAttribute(p))

const lacksBlockingButtonAttrs = (ctx: FixContext, open: JsxOpenNode): boolean =>
  [
    jsxTagText(ctx, open) === "button",
    findJsxAttr(ctx.ts, open, "type") === undefined,
    findJsxAttr(ctx.ts, open, "form") === undefined,
    !hasSpreadAttr(ctx.ts, open),
    !isInsideFormJsx(ctx, open),
  ].every(Boolean)

const canAddButtonType = (ctx: FixContext, open: JsxOpenNode): boolean => lacksBlockingButtonAttrs(ctx, open)

/** Rule 9: Safe `<button>` missing `type` -> add `type="button"` (skipped inside `<form>` or with spread/`form` attr). */
export const fixButtonTypeAtLine = (ctx: FixContext, line: number, code: string): TextEdit | undefined => {
  const opens = collectNodes(ctx.ts, ctx.sf, (n): n is JsxOpenNode => isJsxOpenNode(ctx.ts, n))
  const match = opens.find((open) => jsxTagText(ctx, open) === "button" && nodeCoversLine(ctx.sf, open, line))
  if (match === undefined || !canAddButtonType(ctx, match)) return undefined
  const insertAt = match.tagName.getEnd()
  return { start: insertAt, end: insertAt, replacement: ' type="button"', code, line: lineAtOffset(ctx.sf, match.getStart(ctx.sf)) }
}
