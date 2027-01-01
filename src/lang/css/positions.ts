// The authored structure of a stylesheet: exact declaration text and the location of every rule, from css-tree.
import { parse, type Atrule, type Block, type CssNode, type Declaration, type Rule } from "css-tree"
import { componentValues, type CssToken } from "./tokens"

export interface SourceDeclaration {
  readonly name: string
  readonly value: readonly CssToken[]
  readonly important: boolean
  readonly line: number
}

/** One authored rule. `prelude` is the text between its name, if any, and its block. */
export interface SourceRule {
  readonly kind: "rule" | "at-rule"
  readonly name: string
  readonly prelude: string
  readonly line: number
  /** The location as lightningcss reports it: a zero-based line and a one-based column. */
  readonly key: string
  /** Declarations that the CSS syntax keeps. The names or values of the others are malformed. */
  readonly declarations: readonly SourceDeclaration[]
  readonly rules: readonly SourceRule[]
}

interface Origin {
  readonly offset: number
  readonly line: number
  readonly column: number
}

const options = { positions: true, parseValue: false, parseCustomProperty: false, parseRulePrelude: false, parseAtrulePrelude: false } as const

const childNodes = (node: CssNode): readonly CssNode[] => ("children" in node && node.children !== null && typeof node.children === "object" ? node.children.toArray() : [])
const rawText = (node: CssNode | null): string => (node?.type === "Raw" ? node.value.trim() : "")

const hasBlock = (text: string): boolean => text.includes("{") && componentValues(text)?.some((token) => token.kind === "symbol" && token.value === "{") !== false

/** A name such as `*zoom` or a value such as `1px) x` makes a declaration invalid in every browser. */
const readDeclaration = (node: Declaration): SourceDeclaration | undefined => {
  const name = componentValues(node.property)
  if (name?.length !== 1 || name[0]!.kind !== "ident" || typeof node.important === "string") return undefined
  const value = componentValues(node.value.type === "Raw" ? node.value.value : "", node.value.loc?.start.line)
  return value === undefined ? undefined : { name: name[0]!.value, value, important: node.important, line: node.loc!.start.line }
}

/** A text in a block is a nested rule when it has a block and is not a custom property. css-tree reads `b:hover{}` as a declaration. */
const nestedRule = (node: CssNode): boolean =>
  node.type === "Raw" ? hasBlock(node.value) : node.type === "Declaration" && !node.property.startsWith("--") && node.value.type === "Raw" && hasBlock(node.value.value)

class Structure {
  readonly index = new Map<string, SourceRule>()

  constructor(private readonly source: string) {}

  private at(from: Origin, to: number, context: "declarationList" | "stylesheet"): readonly CssNode[] {
    return childNodes(parse(this.source.slice(from.offset, to), { ...options, context, offset: from.offset, line: from.line, column: from.column }))
  }

  /** css-tree reads some at-rules as lists of rules. Inside a style rule, their blocks also hold declarations. */
  private content(block: Block, nested: boolean, atRule: boolean): readonly CssNode[] {
    if (!nested || !atRule) return childNodes(block)
    const { start, end } = block.loc!
    const closed = this.source[end.offset - 1] === "}" ? 1 : 0
    return this.at({ offset: start.offset + 1, line: start.line, column: start.column + 1 }, end.offset - closed, "declarationList")
  }

  private rule(node: Rule | Atrule, nested: boolean): SourceRule {
    const { line, column } = node.loc!.start
    const declarations: SourceDeclaration[] = []
    const rules: SourceRule[] = []
    if (node.block !== null) this.read(this.content(node.block, nested, node.type === "Atrule"), declarations, rules, nested || node.type === "Rule")
    const own = { prelude: rawText(node.prelude), line, key: `${line - 1}:${column}`, declarations, rules }
    const found: SourceRule = node.type === "Rule" ? { kind: "rule", name: "", ...own } : { kind: "at-rule", name: node.name.toLowerCase(), ...own }
    this.index.set(found.key, found)
    return found
  }

  read(nodes: readonly CssNode[], declarations: SourceDeclaration[], rules: SourceRule[], nested: boolean): void {
    for (const node of nodes) {
      if (node.type === "Rule" || node.type === "Atrule") rules.push(this.rule(node, nested))
      else if (nestedRule(node)) this.nested(node.loc!.start, node.loc!.end.offset, declarations, rules)
      else if (node.type === "Declaration") {
        const declaration = readDeclaration(node)
        if (declaration !== undefined) declarations.push(declaration)
      }
    }
  }

  /** Read one rule at the start of a text, then the remaining block content. */
  private nested(from: Origin, to: number, declarations: SourceDeclaration[], rules: SourceRule[]): void {
    const rule = this.at(from, to, "stylesheet")[0]
    if (rule?.type !== "Rule") return
    rules.push(this.rule(rule, true))
    const end = rule.loc!.end
    if (end.offset > from.offset && end.offset < to) this.read(this.at(end, to, "declarationList"), declarations, rules, true)
  }
}

export interface SourceStructure {
  readonly rules: readonly SourceRule[]
  readonly find: (loc: { readonly line: number; readonly column: number }) => SourceRule | undefined
}

export const sourceStructure = (source: string): SourceStructure => {
  const structure = new Structure(source)
  const rules: SourceRule[] = []
  structure.read(childNodes(parse(source, options)), [], rules, false)
  return { rules, find: ({ line, column }) => structure.index.get(`${line}:${column}`) }
}

/** Whether the text follows the selector grammar of css-tree, which is wider than the one of lightningcss. */
export const readableSelector = (text: string): boolean => {
  if (text === "") return false
  try {
    parse(text, { context: "selectorList" })
    return true
  } catch {
    return false
  }
}
