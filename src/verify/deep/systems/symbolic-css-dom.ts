import { lineOf } from "../../ast-utils"
import { compareSpecificity } from "../../../lang/css/specificity"
import { componentValues, cssText, cssWords, isIdent, isSymbol, matchingEnd, topLevelIndex, trimCss, type CssToken } from "../../../lang/css/tokens"
import { selectorMatches, specificityOf, type SymbolicRule } from "./symbolic-css-rules"
import { applyCssProp, getFixedTrapReasons, getStackingReasons, TW_PROP_MAP, type StyleProps } from "./symbolic-css-style"

type TsModule = typeof import("../../../lang/ts")
type TsSourceFile = import("../../../lang/ts").SourceFile
type TsNode = import("../../../lang/ts").Node

interface ElementSource {
  readonly tag: string
  readonly classes: readonly string[]
  readonly line: number
  readonly selector: string
  readonly index: number
  readonly parentIndex?: number
  readonly elemId?: string
  readonly role?: string
  readonly inline: ReadonlyMap<string, string>
  readonly dynamic: boolean
}

export interface DomNode extends ElementSource {
  readonly style: StyleProps
  readonly parent?: DomNode
  readonly context: readonly string[]
  readonly fixedTrap: readonly string[]
  readonly visible: boolean
  readonly vars: ReadonlyMap<string, string>
}

const literal = (ts: TsModule, value: import("../../../lang/ts").Expression): string | undefined => {
  if (ts.isStringLiteral(value) || ts.isNoSubstitutionTemplateLiteral(value) || ts.isNumericLiteral(value)) return value.text
  if (ts.isPrefixUnaryExpression(value) && value.operator === ts.SyntaxKind.MinusToken && ts.isNumericLiteral(value.operand)) return `-${value.operand.text}`
  return undefined
}

export const extractJsxTrees = (ts: TsModule, sf: TsSourceFile): readonly (readonly ElementSource[])[] => {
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
      let opaque = dynamic || !/^[a-z][a-z0-9-]*$/.test(tag) || tag.includes("-")
      for (const attr of jsx.attributes.properties) {
        if (!ts.isJsxAttribute(attr)) {
          opaque = true
          continue
        }
        const name = attr.name.getText(sf)
        const value = attr.initializer
        const expr = value && ts.isJsxExpression(value) ? value.expression : undefined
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
        } else if (name === "className" || name === "class" || name === "id" || name === "role") {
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
        selector,
        dynamic: opaque,
        line: lineOf(sf, jsx),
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
  visit(sf, undefined, undefined, false)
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

const BREAKPOINTS: Readonly<Record<string, number>> = { sm: 640, md: 768, lg: 1024, xl: 1280, "2xl": 1536 }

const utility = (raw: string) => {
  const prefix = /^([^:]+):/.exec(raw)?.[1]
  const simple = prefix ? raw.slice(prefix.length + 1) : raw
  const mapping = TW_PROP_MAP.find(([pattern]) => pattern.test(simple))
  if (mapping === undefined) return undefined
  const width = prefix !== undefined ? BREAKPOINTS[prefix] : undefined
  const condition = width !== undefined ? `(>= vw ${width})` : undefined
  return { mapping, className: simple, condition, unsupported: prefix !== undefined && condition === undefined }
}

export const collectCssAtoms = (tree: readonly ElementSource[], rules: readonly SymbolicRule[]): readonly string[] => [
  ...new Set([
    ...rules.flatMap((r) => r.conditions),
    ...tree.flatMap((node) =>
      node.classes.flatMap((cls) => {
        const condition = utility(cls)?.condition
        return condition !== undefined ? [condition] : []
      })
    ),
  ]),
]

export const lowerStyleTree = (tree: readonly ElementSource[], rules: readonly SymbolicRule[], active: ReadonlySet<string>): DomNode[] => {
  const globalVars = new Map<string, string>()
  const activeRules = rules.filter((r) => r.conditions.every((condition) => active.has(condition)))
  for (const rule of activeRules) if (rule.root) for (const [prop, d] of rule.decls) if (prop.startsWith("--")) globalVars.set(prop, d.value)
  const nodes: DomNode[] = []
  for (const element of tree) {
    const parent = element.parentIndex !== undefined ? nodes[element.parentIndex] : undefined
    const ancestry = parent ? [...parentsOf(parent), parent] : []
    const style: StyleProps = {}
    let dynamic = element.dynamic || (parent?.dynamic ?? false)
    const utilities = element.classes.flatMap((cls) => {
      const rule = utility(cls)
      return rule ? [rule] : []
    })
    utilities.sort((a, b) => Number(a.condition?.match(/\d+/)?.[0] ?? 0) - Number(b.condition?.match(/\d+/)?.[0] ?? 0))
    const utilityWinners = new Map<keyof StyleProps, string | undefined>()
    for (const rule of utilities) {
      if (rule.unsupported) dynamic = true
      if (rule.condition !== undefined && !active.has(rule.condition)) continue
      const [re, apply] = rule.mapping
      const patch: StyleProps = {}
      apply(re.exec(rule.className)!, patch)
      for (const key of Object.keys(patch) as (keyof StyleProps)[]) {
        if (utilityWinners.has(key) && utilityWinners.get(key) === rule.condition && style[key] !== patch[key] && key !== "transform" && key !== "filter") dynamic = true
        utilityWinners.set(key, rule.condition)
      }
      Object.assign(style, patch)
    }
    const winners = new Map<string, { value: string; important: boolean; spec: readonly [number, number, number]; order: number }>()
    const setWinner = (raw: string, next: { value: string; important: boolean; spec: readonly [number, number, number]; order: number }): void => {
      const selectors = raw === "overflow" ? ["overflow-x", "overflow-y"] : [raw]
      const values = raw === "overflow" ? cssWords(componentValues(next.value) ?? []).map(cssText) : [next.value]
      for (const [i, prop] of selectors.entries()) {
        const prev = winners.get(prop)
        const specificity = prev ? compareSpecificity(next.spec, prev.spec) : 1
        if (!prev || (next.important && !prev.important) || (next.important === prev.important && (specificity > 0 || (specificity === 0 && next.order >= prev.order))))
          winners.set(prop, { ...next, value: values[i] ?? values[0] ?? next.value })
      }
    }
    for (const rule of activeRules) {
      if (rule.root || !selectorMatches(rule.selector, element, ancestry)) continue
      for (const [prop, d] of rule.decls) setWinner(prop, { ...d, spec: specificityOf(rule), order: rule.order })
    }
    for (const [prop, value] of element.inline) setWinner(prop, { value, important: false, spec: [Number.MAX_SAFE_INTEGER, 0, 0], order: Number.MAX_SAFE_INTEGER })
    const vars = new Map(parent?.vars ?? globalVars)
    for (const [prop, d] of winners) if (prop.startsWith("--")) vars.set(prop, d.value)
    for (const [prop, d] of winners) {
      if (prop.startsWith("--")) continue
      const value = resolveVariables(d.value, vars)
      if (value.includes("var(") || /^(?:inherit|revert|revert-layer|unset)$/i.test(value)) dynamic = true
      applyCssProp(prop, value, style)
    }
    const visible = (parent?.visible ?? true) && style.display !== "none" && style.visibility !== "hidden" && style.opacity !== 0
    nodes.push({ ...element, style, ...(parent ? { parent } : {}), context: getStackingReasons(style), fixedTrap: getFixedTrapReasons(style), visible, dynamic, vars })
  }
  return nodes
}
