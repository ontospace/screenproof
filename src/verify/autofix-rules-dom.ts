// JSX repairs backed by the reported intrinsic and its exact attributes.
import type { JsxAttribute, JsxElement, JsxOpeningElement, JsxSelfClosingElement, Node, StringLiteral, NoSubstitutionTemplateLiteral } from "../lang/ts"
import {
  atSite,
  collectNodes,
  hasCommentsBetween,
  insert,
  isInlineFunction,
  isUnassignedBinding,
  newlineNear,
  only,
  uniqueAtSite,
  type FindingSite,
  type FixContext,
  type TextEdit,
} from "./autofix-ast"
import { unwrapExpr } from "./ast-utils"

export type JsxOpen = JsxOpeningElement | JsxSelfClosingElement
export const isJsxOpen = (ctx: FixContext, node: Node): node is JsxOpen => ctx.ts.isJsxOpeningElement(node) || ctx.ts.isJsxSelfClosingElement(node)

export const tagName = (ctx: FixContext, open: JsxOpen): string | undefined => (ctx.ts.isIdentifier(open.tagName) ? open.tagName.text : undefined)

const attrName = (ctx: FixContext, attr: JsxAttribute): string | undefined => (ctx.ts.isIdentifier(attr.name) ? attr.name.text : undefined)

export const jsxAttrs = (ctx: FixContext, open: JsxOpen): ReadonlyMap<string, JsxAttribute> | undefined => {
  const attrs = new Map<string, JsxAttribute>()
  for (const attr of open.attributes.properties) {
    if (!ctx.ts.isJsxAttribute(attr)) return undefined
    const name = attrName(ctx, attr)
    if (name === undefined || attrs.has(name)) return undefined
    attrs.set(name, attr)
  }
  return attrs
}

const jsxAncestor = (ctx: FixContext, open: JsxOpen, tags: ReadonlySet<string>): boolean => {
  for (let parent: Node | undefined = open.parent; parent !== undefined; parent = parent.parent) {
    if (ctx.ts.isJsxElement(parent) && tags.has(tagName(ctx, parent.openingElement) ?? "")) return true
  }
  return false
}

const nonHtml = new Set(["svg", "math"])

const staticAttr = (ctx: FixContext, attr: JsxAttribute): StringLiteral | NoSubstitutionTemplateLiteral | undefined => {
  const init = attr.initializer
  if (init === undefined) return undefined
  if (ctx.ts.isStringLiteral(init)) return init.text.includes("&") ? undefined : init
  if (!ctx.ts.isJsxExpression(init) || init.expression === undefined) return undefined
  return ctx.ts.isStringLiteral(init.expression) || ctx.ts.isNoSubstitutionTemplateLiteral(init.expression) ? init.expression : undefined
}

const uniqueTagAt = async (ctx: FixContext, site: FindingSite, name: string): Promise<JsxOpen | undefined> =>
  only(
    (await collectNodes(ctx, ctx.sf, (node): node is JsxOpen => isJsxOpen(ctx, node) && tagName(ctx, node) === name)).filter((open) => {
      if (atSite(ctx, open, site)) return true
      return open.attributes.properties.some((attr) => ctx.ts.isJsxAttribute(attr) && attrName(ctx, attr) === (name === "a" ? "target" : "type") && atSite(ctx, attr, site))
    })
  )

/** Prevent opener access without adding a new referrer policy. */
export const fixTargetBlank = async (ctx: FixContext, site: FindingSite): Promise<TextEdit[]> => {
  const open = await uniqueTagAt(ctx, site, "a")
  if (open === undefined || jsxAncestor(ctx, open, nonHtml)) return []
  const attrs = jsxAttrs(ctx, open)
  const target = attrs?.get("target")
  if (attrs === undefined || attrs.has("is") || target === undefined || !/^_[bB][lL][aA][nN][kK]$/.test(staticAttr(ctx, target)?.text ?? "")) return []
  const rel = attrs.get("rel")
  if (rel === undefined) return [insert(target.end, ' rel="noopener"')]
  const value = staticAttr(ctx, rel)
  if (value === undefined) return []
  const tokens = value.text.toLowerCase().split(/[ \t\r\n\f]+/)
  if (tokens.some((token) => token === "noopener" || token === "noreferrer" || token === "opener")) return []
  const prefix = value.text.length === 0 || /[ \t\r\n\f]$/.test(value.text) ? "" : " "
  return [insert(value.end - 1, `${prefix}noopener`)]
}

const specialButtonParents = new Set(["select", "svg", "math"])
const buttonCommands = ["type", "command", "commandfor", "commandFor", "popovertarget", "popoverTarget", "is"]

/** Make the default form behavior explicit without disabling submission. */
export const fixMissingButtonType = async (ctx: FixContext, site: FindingSite): Promise<TextEdit[]> => {
  const button = await uniqueTagAt(ctx, site, "button")
  if (button === undefined || jsxAncestor(ctx, button, specialButtonParents)) return []
  const element = ctx.ts.isJsxOpeningElement(button) ? button.parent : button
  const parent = element.parent
  if (!ctx.ts.isJsxElement(parent) || !tagName(ctx, parent.openingElement)?.match(/^[a-z]/)) return []
  const attrs = jsxAttrs(ctx, button)
  if (attrs === undefined || buttonCommands.some((name) => attrs.has(name))) return []
  return [insert(button.tagName.end, ' type="submit"')]
}

const attributeAt = async (ctx: FixContext, site: FindingSite, name: string): Promise<JsxAttribute | undefined> =>
  await uniqueAtSite(ctx, site, (node): node is JsxAttribute => ctx.ts.isJsxAttribute(node) && attrName(ctx, node) === name)

const parentOpen = (ctx: FixContext, attr: JsxAttribute): JsxOpen | undefined => (isJsxOpen(ctx, attr.parent.parent) ? attr.parent.parent : undefined)

const isTextContainer = (ctx: FixContext, open: JsxOpen): boolean => {
  const tag = tagName(ctx, open)
  return (tag === "div" || tag === "span") && !jsxAncestor(ctx, open, nonHtml)
}

const plainHtmlText = (ctx: FixContext, attr: JsxAttribute): StringLiteral | NoSubstitutionTemplateLiteral | undefined => {
  const init = attr.initializer
  if (!init || !ctx.ts.isJsxExpression(init) || !init.expression || !ctx.ts.isObjectLiteralExpression(init.expression)) return undefined
  const field = only(init.expression.properties)
  if (!field || !ctx.ts.isPropertyAssignment(field) || (!ctx.ts.isIdentifier(field.name) && !ctx.ts.isStringLiteral(field.name)) || field.name.text !== "__html") {
    return undefined
  }
  const value = field.initializer
  return (ctx.ts.isStringLiteral(value) || ctx.ts.isNoSubstitutionTemplateLiteral(value)) &&
    value.text.length > 0 &&
    !/[<&\r]/.test(value.text) &&
    !value.text.includes("\0") &&
    value.text.isWellFormed()
    ? value
    : undefined
}

const removeAttribute = (ctx: FixContext, attr: JsxAttribute): TextEdit => {
  let start = attr.getStart(ctx.sf)
  while (start > attr.pos && (ctx.sf.text[start - 1] === " " || ctx.sf.text[start - 1] === "\t")) start--
  return { start, end: attr.end, replacement: "" }
}

/** Render known plain text as a JSX child, preserving the decoded string and existing props. */
export const fixPlainTextHtml = async (ctx: FixContext, site: FindingSite): Promise<TextEdit[]> => {
  const attr = await attributeAt(ctx, site, "dangerouslySetInnerHTML")
  if (attr === undefined) return []
  const open = parentOpen(ctx, attr)
  if (open === undefined || !isTextContainer(ctx, open)) return []
  const attrs = jsxAttrs(ctx, open)
  if (!attrs || ["children", "contentEditable", "is"].some((name) => attrs.has(name))) return []
  const value = plainHtmlText(ctx, attr)
  if (!value || hasCommentsBetween(ctx, attr.getStart(ctx.sf), attr.end)) return []
  const child = `{${value.getText(ctx.sf)}}`
  if (ctx.ts.isJsxSelfClosingElement(open)) {
    const slash = open.getChildren(ctx.sf).find((node) => node.kind === ctx.ts.SyntaxKind.SlashToken)
    if (!slash) return []
    let start = slash.getStart(ctx.sf)
    while (ctx.sf.text[start - 1] === " " || ctx.sf.text[start - 1] === "\t") start--
    return [removeAttribute(ctx, attr), { start, end: slash.end, replacement: "" }, insert(open.end, `${child}</${open.tagName.getText(ctx.sf)}>`)]
  }
  const element = open.parent as JsxElement
  return element.children.length === 0 ? [removeAttribute(ctx, attr), insert(open.end, child)] : []
}

const keyboardControlAttrs = new Set(["onClick", "id", "className", "title", "aria-label", "aria-labelledby", "aria-describedby", "key"])
const enclosingControls = new Set(["a", "button", "label", "input", "select", "textarea", "option", "summary"])

const hasInteractiveAncestor = (ctx: FixContext, node: Node): boolean => {
  for (let parent: Node | undefined = node.parent; parent !== undefined; parent = parent.parent) {
    if (!ctx.ts.isJsxElement(parent)) continue
    const open = parent.openingElement
    const name = tagName(ctx, open)
    if (name === undefined || !/^[a-z][a-z0-9]*$/.test(name) || enclosingControls.has(name)) return true
    const attrs = jsxAttrs(ctx, open)
    if (!attrs || ["role", "contentEditable", "onClick", "aria-hidden", "hidden", "inert"].some((attr) => attrs.has(attr))) return true
  }
  return false
}

const clickWithoutEvent = async (ctx: FixContext, expression: import("../lang/ts").Expression): Promise<boolean> => {
  const { ts } = ctx
  let handler: Node = unwrapExpr(ts, expression)
  if (ts.isIdentifier(handler)) {
    const symbol = await ctx.program.checker.getSymbolAtLocation(handler)
    const decl = symbol?.valueDeclaration
    if (symbol !== undefined && decl !== undefined && ts.isFunctionDeclaration(decl) && (await isUnassignedBinding(ctx, symbol))) handler = decl
    else if (decl !== undefined && ts.isVariableDeclaration(decl) && (decl.parent.flags & ts.NodeFlags.Const) !== 0 && decl.initializer) {
      handler = unwrapExpr(ts, decl.initializer)
    }
  }
  if ((!ts.isFunctionDeclaration(handler) && !isInlineFunction(ts, handler)) || handler.parameters.length !== 0 || !handler.body) return false
  return !(await collectNodes(ctx, handler.body, ts.isIdentifier)).some((node) => node.text === "arguments" || node.text === "event")
}

const keyboardActivation = (ctx: FixContext, attr: JsxAttribute): string => {
  const { line } = ctx.sf.getLineAndCharacterOfPosition(attr.getStart(ctx.sf))
  const indentation = /^[ \t]*/.exec(ctx.sf.text.slice(ctx.sf.getLineStarts()[line]!))?.[0] ?? ""
  const newline = newlineNear(ctx, attr.end)
  const inside = indentation.includes("\t") ? `${indentation}\t` : `${indentation}  `
  return [
    ' role="button" tabIndex={0} onKeyDown={(event) => {',
    `${inside}if (event.defaultPrevented || event.altKey || event.ctrlKey || event.metaKey) return;`,
    `${inside}if (event.key !== "Enter" && event.key !== " ") return;`,
    `${inside}event.preventDefault();`,
    `${inside}if (!event.repeat) event.currentTarget.click();`,
    `${indentation}}}`,
  ].join(newline)
}

/** Give a text-only click control a focus stop and keyboard activation. */
export const fixNonControlClick = async (ctx: FixContext, site: FindingSite): Promise<TextEdit[]> => {
  const attr = await attributeAt(ctx, site, "onClick")
  if (attr === undefined || attr.initializer === undefined || !ctx.ts.isJsxExpression(attr.initializer) || attr.initializer.expression === undefined) return []
  const open = parentOpen(ctx, attr)
  if (!open || !ctx.ts.isJsxOpeningElement(open) || !isTextContainer(ctx, open)) return []
  if (!(await clickWithoutEvent(ctx, attr.initializer.expression)) || hasInteractiveAncestor(ctx, open.parent)) return []
  const attrs = jsxAttrs(ctx, open)
  if (!attrs || [...attrs.keys()].some((name) => !keyboardControlAttrs.has(name))) return []
  const children = open.parent.children
  if (children.length !== 1 || !ctx.ts.isJsxText(children[0]!) || children[0]!.getText(ctx.sf).trim() === "") return []
  return [insert(attr.end, keyboardActivation(ctx, attr))]
}
