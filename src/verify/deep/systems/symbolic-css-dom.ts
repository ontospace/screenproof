import { lineOf } from "../../ast-utils"
import { compareLayer } from "../../../extract/css/cascade"
import { compareSpecificity, type Specificity } from "../../../lang/css/specificity"
import { componentValues, cssText, isIdent, isSymbol, matchingEnd, topLevelIndex, trimCss, type CssToken } from "../../../lang/css/tokens"
import type { SelectorComponent } from "lightningcss"
import { TreeMatcher, type OuterRelation } from "./symbolic-css-match"
import { specificityOf, type SymbolicRule, type SymbolicSheet } from "./symbolic-css-rules"
import { applyCssProp, physicalDeclarations, getFixedTrapReasons, getStackingReasons, type StyleProps } from "./symbolic-css-style"

type TsModule = typeof import("../../../lang/ts")
type TsSourceFile = import("../../../lang/ts").SourceFile
type TsNode = import("../../../lang/ts").Node

export interface ElementSource {
  readonly tag: string
  readonly classes: readonly string[]
  readonly line: number
  readonly selector: string
  readonly index: number
  readonly parentIndex?: number
  readonly elemId?: string
  readonly role?: string
  readonly inline: ReadonlyMap<string, string>
  /** Attributes by their HTML name. An undefined value is an expression. */
  readonly attributes: ReadonlyMap<string, string | undefined>
  readonly dynamic: boolean
  /** An expression supplies more children. */
  readonly open: boolean
  /** The opening tag in the program. */
  readonly node?: import("../../../lang/ts").JsxOpeningElement | import("../../../lang/ts").JsxSelfClosingElement
}

export interface DomNode extends ElementSource {
  readonly style: StyleProps
  readonly parent?: DomNode
  readonly context: readonly string[]
  readonly fixedTrap: readonly string[]
  readonly visible: boolean
  /** The z-index applies to a positioned box and to a flex or grid item. */
  readonly leveled: boolean
  readonly vars: ReadonlyMap<string, string>
  /** The reason that a value from the page is open. */
  readonly openReason?: string
}

const literal = (ts: TsModule, value: import("../../../lang/ts").Expression): string | undefined => {
  if (ts.isStringLiteral(value) || ts.isNoSubstitutionTemplateLiteral(value) || ts.isNumericLiteral(value)) return value.text
  if (ts.isPrefixUnaryExpression(value) && value.operator === ts.SyntaxKind.MinusToken && ts.isNumericLiteral(value.operand)) return `-${value.operand.text}`
  return undefined
}

/** The JSX trees under `from`. JSX inside an attribute is not a child, so it is not in these trees. */
export const extractJsxTrees = (ts: TsModule, sf: TsSourceFile, from: TsNode = sf): readonly (readonly ElementSource[])[] => {
  const roots: ElementSource[][] = []
  const visit = (node: TsNode, tree: ElementSource[] | undefined, parentIndex: number | undefined, dynamic: boolean): void => {
    if (ts.isJsxElement(node) || ts.isJsxSelfClosingElement(node)) {
      const jsx = ts.isJsxElement(node) ? node.openingElement : node
      const tag = jsx.tagName.getText(sf)
      if (!tree) {
        tree = []
        roots.push(tree)
      }
      const attrs = new Map<string, string>()
      const inline = new Map<string, string>()
      const attributes = new Map<string, string | undefined>()
      let opaque = dynamic || !/^[a-z][a-z0-9-]*$/.test(tag) || tag.includes("-")
      for (const attr of jsx.attributes.properties) {
        if (!ts.isJsxAttribute(attr)) {
          opaque = true
          continue
        }
        const name = attr.name.getText(sf)
        const value = attr.initializer
        const expr = value && ts.isJsxExpression(value) ? value.expression : undefined
        const html = name === "className" ? "class" : name === "htmlFor" ? "for" : name.toLowerCase()
        attributes.set(html, value === undefined ? "" : ts.isStringLiteral(value) ? value.text : expr && ts.isStringLiteral(expr) ? expr.text : undefined)
        if (name === "style") {
          if (!expr || !ts.isObjectLiteralExpression(expr)) opaque = true
          else
            for (const p of expr.properties) {
              const key = ts.isPropertyAssignment(p) && (ts.isIdentifier(p.name) || ts.isStringLiteral(p.name)) ? p.name.text : undefined
              const text = ts.isPropertyAssignment(p) ? literal(ts, p.initializer) : undefined
              if (key === undefined || text === undefined) opaque = true
              else {
                const property = key.startsWith("--") ? key : key.replace(/[A-Z]/g, (c) => `-${c.toLowerCase()}`)
                const numeric = ts.isPropertyAssignment(p) && (ts.isNumericLiteral(p.initializer) || ts.isPrefixUnaryExpression(p.initializer))
                const length = /^(?:min-|max-)?(?:width|height)$|^(?:top|left|right|bottom)$/.test(property)
                inline.set(property, numeric && length ? `${text}px` : text)
              }
            }
        } else if (name === "dir") inline.set("direction", (value && ts.isStringLiteral(value) ? value.text : undefined) ?? "auto")
        else if (name === "className" || name === "class" || name === "id" || name === "role") {
          const text = value && ts.isStringLiteral(value) ? value.text : expr ? literal(ts, expr) : undefined
          if (text === undefined) opaque = true
          else attrs.set(name, text)
        }
      }
      const classes = (attrs.get("className") ?? attrs.get("class") ?? "").split(/\s+/).filter(Boolean)
      const elemId = attrs.get("id")
      const role = attrs.get("role")
      const selector =
        elemId === undefined
          ? tag +
            classes
              .slice(0, 2)
              .map((c) => `.${c.replace(/[^-a-zA-Z0-9_]/g, "\\$&")}`)
              .join("")
          : `${tag}#${elemId}`
      const index = tree.length
      tree.push({
        index,
        tag,
        classes,
        inline,
        attributes,
        selector,
        dynamic: opaque,
        open: ts.isJsxElement(node) && node.children.some((child) => ts.isJsxExpression(child) && child.expression !== undefined && !ts.isStringLiteral(child.expression)),
        line: lineOf(sf, jsx),
        node: jsx,
        ...(elemId !== undefined ? { elemId } : {}),
        ...(role !== undefined ? { role } : {}),
        ...(parentIndex !== undefined ? { parentIndex } : {}),
      })
      if (ts.isJsxElement(node)) for (const child of node.children) visit(child, tree, index, opaque)
      return
    }
    const uncertain = dynamic || (tree !== undefined && (ts.isJsxExpression(node) || ts.isCallExpression(node)))
    ts.forEachChild(node, (child) => visit(child, tree, parentIndex, uncertain))
  }
  visit(from, undefined, undefined, false)
  return roots
}

export const parentsOf = (n: DomNode): DomNode[] => {
  const out: DomNode[] = []
  for (let p = n.parent; p !== undefined; p = p.parent) out.unshift(p)
  return out
}

/** Substitute custom properties over component values. An unresolved or cyclic reference stays in the text. */
const substitute = (tokens: readonly CssToken[], vars: ReadonlyMap<string, string>, seen: ReadonlySet<string>): readonly CssToken[] => {
  const out: CssToken[] = []
  for (let at = 0; at < tokens.length; at += 1) {
    const end = isIdent(tokens[at], "var") && isSymbol(tokens[at + 1], "(") ? matchingEnd(tokens, at + 1) : -1
    if (end < 0) {
      out.push(tokens[at]!)
      continue
    }
    const body = trimCss(tokens.slice(at + 2, end))
    const name = body[0]?.value ?? ""
    const comma = topLevelIndex(body, 0, (token) => isSymbol(token, ","))
    const stored = vars.get(name)
    const found = stored === undefined ? (comma < 0 ? undefined : trimCss(body.slice(comma + 1))) : componentValues(stored)
    out.push(...(found === undefined || seen.has(name) ? tokens.slice(at, end + 1) : substitute(found, vars, new Set([...seen, name]))))
    at = end
  }
  return out
}

const resolveVariables = (value: string, vars: ReadonlyMap<string, string>): string => {
  const tokens = componentValues(value)
  return tokens === undefined ? value : cssText(substitute(tokens, vars, new Set()))
}

export const collectCssAtoms = (rules: readonly SymbolicRule[]): readonly string[] => [...new Set(rules.flatMap((rule) => rule.conditions))]

interface Winner {
  readonly value: string
  readonly important: boolean
  readonly spec: Specificity
  readonly layer: readonly number[]
  readonly order: number
}

const wins = (next: Winner, previous: Winner | undefined): boolean => {
  if (previous === undefined) return true
  if (next.important !== previous.important) return next.important
  return (compareLayer(next, previous, next.important) || compareSpecificity(next.spec, previous.spec) || next.order - previous.order) >= 0
}

const flowDirection = new Set(["writing-mode", "direction"])
/** Logical names map to physical ones only in the initial writing mode and direction. */
const hasInitialFlow = (tree: readonly ElementSource[], rules: readonly SymbolicRule[]): boolean =>
  !rules.some(({ decls }) => [...decls.keys()].some((name) => flowDirection.has(name))) && !tree.some(({ inline }) => [...inline.keys()].some((name) => flowDirection.has(name)))

/** A statement about the page around the root that decides whether rules apply. */
export interface OuterFact {
  readonly key: string
  /** The first selector that depends on the statement. */
  readonly selector: string
}
export type OuterFacts = ReadonlyMap<string, boolean>

const factKey = (relation: OuterRelation, selector: readonly SelectorComponent[]): string => JSON.stringify([relation, selector])

const variableNames = (value: string): readonly string[] => {
  const tokens = componentValues(value) ?? []
  return tokens.flatMap((token, at) => (isIdent(token, "var") && isSymbol(tokens[at + 1], "(") ? [trimCss(tokens.slice(at + 2))[0]?.value ?? ""] : []))
}

/** The custom properties that the tree can inherit from the page and that a modeled value reads. */
const inheritedNames = (tree: readonly ElementSource[], { rules, registered }: SymbolicSheet): ReadonlySet<string> => {
  const values = [...rules.flatMap(({ decls }) => [...decls.values()].map(({ value }) => value)), ...tree.flatMap(({ inline }) => [...inline.values()])]
  return new Set(values.flatMap(variableNames).filter((name) => registered.get(name)?.inherits !== false))
}

/** Find each statement about the page that can change the style of this tree. */
export const collectOuterFacts = (tree: readonly ElementSource[], sheet: SymbolicSheet): readonly OuterFact[] => {
  const facts = new Map<string, OuterFact>()
  const inherited = inheritedNames(tree, sheet)
  for (const rule of sheet.rules) {
    const matcher = new TreeMatcher(tree, (relation, components) => {
      const key = factKey(relation, components)
      if (!facts.has(key)) facts.set(key, { key, selector: rule.selector.text })
      return undefined
    })
    for (const element of tree) matcher.matches(rule.selector.components, element.index)
    if ([...rule.decls.keys()].some((name) => inherited.has(name))) matcher.around(rule.selector.components)
  }
  return [...facts.values()]
}

const isOpen = (name: string): string => `var(${name})`

/** The custom properties at the parent of the root. A reference to itself never resolves, so each use of an open value leaves its element undecided. */
const outerVariables = (
  rules: readonly SymbolicRule[],
  inherited: ReadonlySet<string>,
  matcher: TreeMatcher
): { readonly values: ReadonlyMap<string, string>; readonly deciding: ReadonlyMap<string, string> } => {
  const deciding = new Map<string, string>()
  const onHtml = new Map<string, Winner>()
  const onBody = new Map<string, Winner>()
  const elsewhere = new Map<string, Winner[]>()
  const open = new Set<string>()
  for (const rule of rules) {
    const names = [...rule.decls].filter(([name]) => inherited.has(name))
    if (names.length === 0) continue
    const reach = matcher.around(rule.selector.components)
    for (const [name, declaration] of names) {
      const next = { ...declaration, spec: specificityOf(rule), layer: rule.layer, order: rule.order }
      if (!reach.html && !reach.body && reach.other === false) continue
      if (rule.uncertain !== undefined || reach.other === undefined) open.add(name)
      if (reach.other !== false || rule.uncertain !== undefined) deciding.set(name, rule.selector.text)
      if (reach.html && wins(next, onHtml.get(name))) onHtml.set(name, next)
      if (reach.body && wins(next, onBody.get(name))) onBody.set(name, next)
      if (reach.other === true) elsewhere.set(name, [...(elsewhere.get(name) ?? []), next])
    }
  }
  const out = new Map<string, string>()
  for (const name of inherited) {
    const base = onBody.get(name) ?? onHtml.get(name)
    const others = elsewhere.get(name) ?? []
    // The matching element can be the root element, where the cascade decides, or a closer one, where inheritance decides.
    const hidden = others.some((item) => onBody.has(name) || !wins(item, onHtml.get(name)))
    const values = new Set([...(others.length === 0 || hidden ? [base] : []), ...others].map((item) => item?.value))
    const [value] = values
    if (open.has(name) || values.size > 1) out.set(name, isOpen(name))
    else if (value !== undefined) out.set(name, value)
  }
  return { values: out, deciding }
}

export const lowerStyleTree = (tree: readonly ElementSource[], sheet: SymbolicSheet, active: ReadonlySet<string>, facts: OuterFacts): DomNode[] => {
  const { rules, registered } = sheet
  const activeRules = rules.filter((r) => r.conditions.every((condition) => active.has(condition)))
  const matcher = new TreeMatcher(tree, (relation, components) => facts.get(factKey(relation, components)))
  const { values: globalVars, deciding } = outerVariables(activeRules, inheritedNames(tree, sheet), matcher)
  const initialFlow = hasInitialFlow(tree, rules)
  const nodes: DomNode[] = []
  for (const element of tree) {
    const parent = element.parentIndex !== undefined ? nodes[element.parentIndex] : undefined
    const style: StyleProps = {}
    let dynamic = element.dynamic || (parent?.dynamic ?? false)
    let openPaint = false
    let openReason = parent?.openReason
    const winners = new Map<string, Winner>()
    const setWinner = (raw: string, next: Winner): void => {
      for (const [prop, value] of physicalDeclarations(raw, next.value, initialFlow)) {
        const longhand = { ...next, value }
        if (wins(longhand, winners.get(prop))) winners.set(prop, longhand)
      }
    }
    for (const rule of activeRules) {
      const matched = matcher.matches(rule.selector.components, element.index)
      if (matched === undefined || (matched && rule.uncertain !== undefined)) {
        // An open background only leaves the paint of this element open.
        if ([...rule.decls.keys()].every((prop) => prop === "background" || prop === "background-color")) openPaint = true
        else dynamic = true
      }
      if (matched !== true) continue
      for (const [prop, d] of rule.decls) setWinner(prop, { ...d, spec: specificityOf(rule), layer: rule.layer, order: rule.order })
    }
    for (const [prop, value] of element.inline) setWinner(prop, { value, important: false, spec: [Number.MAX_SAFE_INTEGER, 0, 0], layer: [], order: Number.MAX_SAFE_INTEGER })
    const vars = new Map(parent?.vars ?? globalVars)
    for (const [name, { inherits, initial }] of registered) {
      if (inherits && vars.has(name)) continue
      if (initial === undefined) vars.delete(name)
      else vars.set(name, cssText(trimCss(initial)))
    }
    for (const [prop, d] of winners)
      if (prop.startsWith("--")) {
        const initial = d.value.trim().toLowerCase() === "initial" ? registered.get(prop)?.initial : undefined
        if (d.value.trim().toLowerCase() !== "initial") vars.set(prop, d.value)
        else if (initial === undefined) vars.delete(prop)
        else vars.set(prop, cssText(trimCss(initial)))
      }
    for (const [prop, d] of winners) {
      if (prop.startsWith("--")) continue
      const value = resolveVariables(d.value, vars)
      // Empty substitutions make the declaration invalid at computed-value time, and these properties do not inherit.
      if (value.trim() === "" && prop !== "visibility" && prop !== "direction") continue
      const unresolved = variableNames(value).find((name) => globalVars.get(name) === isOpen(name))
      if (unresolved !== undefined) openReason ??= `the page around this JSX root decides the value that '${deciding.get(unresolved)}' gives to '${unresolved}'`
      if (value.includes("var(") || /^(?:inherit|revert|revert-layer|unset)$/i.test(value)) dynamic = true
      applyCssProp(prop, value, style)
    }
    if (openPaint) style.background = "depends on an open condition"
    const visible = (parent?.visible ?? true) && style.display !== "none" && style.visibility !== "hidden" && style.opacity !== 0
    const item = ["flex", "inline-flex", "grid", "inline-grid"].includes(parent?.style.display ?? "")
    const leveled = item || (style.position ?? "static") !== "static"
    const context = getStackingReasons(style)
    if (item && typeof style.zIndex === "number" && context.length === 0) context.push(`${parent!.style.display} item; z-index: ${style.zIndex}`)
    nodes.push({
      ...element,
      style,
      ...(parent ? { parent } : {}),
      context,
      leveled,
      fixedTrap: getFixedTrapReasons(style),
      visible,
      dynamic,
      vars,
      ...(openReason === undefined ? {} : { openReason }),
    })
  }
  return nodes
}
