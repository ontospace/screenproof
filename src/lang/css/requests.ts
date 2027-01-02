// The attribute selectors and the resource requests of a stylesheet, with exact source ranges from css-tree.
import { ident, parse, walk, type CssLocation, type CssNode } from "css-tree"
import { componentValues, type CssToken } from "./tokens"

export interface CssRange {
  readonly start: number
  readonly end: number
  readonly line: number
}

export interface CssAttribute extends CssRange {
  /** The local name, without a namespace prefix and with its escapes decoded. */
  readonly name: string
}

export interface CssRequest extends CssRange {
  /** The notation that requests the resource, such as `url` or `image-set`. */
  readonly notation: string
  /** The decoded URLs. */
  readonly targets: readonly string[]
  /** The notation takes a URL from a substitution function. */
  readonly dynamic: boolean
  /** The source hides the name of the notation with an escape. */
  readonly escaped: boolean
}

export interface CssFontSource extends CssRange {
  readonly requests: readonly CssRequest[]
  /** The font applies only to some characters, so its request shows that the page contains one of them. */
  readonly limited: boolean
}

export interface CssImport extends CssRange {
  /** Parsed target URL or bare package specifier, when statically present. */
  readonly target?: string
  /** True when written with `url(...)` notation rather than a bare string. */
  readonly isUrl: boolean
  /** True when the prelude contains a substitution function or escape in its target. */
  readonly dynamic: boolean
}

export interface CssRequests {
  readonly attributes: readonly CssAttribute[]
  readonly imports: readonly CssImport[]
  readonly fonts: readonly CssFontSource[]
  readonly requests: readonly CssRequest[]
  /** Text that the parser cannot read and that can hold a selector or a request. */
  readonly unread: readonly CssRange[]
}

const notations = new Set(["url", "src", "image", "image-set", "-webkit-image-set"])
const substitutions = new Set(["var", "env", "attr", "if", "inherit"])
/** Arguments of these functions are not URLs. */
const labels = new Set(["type", "format", "tech", "local"])

const options = { positions: true, parseCustomProperty: true } as const

const opensBlock = (token: CssToken): boolean => token.kind === "symbol" && token.value === "{"
const range = (node: CssNode): CssRange => ({ start: node.loc!.start.offset, end: node.loc!.end.offset, line: node.loc!.start.line })
const functionName = (node: CssNode): string | undefined => (node.type === "Function" ? ident.decode(node.name).toLowerCase() : undefined)

const hasBlock = (text: string): boolean => text.includes("{") && componentValues(text)?.some(opensBlock) !== false
/** css-tree reads a nested rule such as `b:hover{}` as a declaration, and `b > c{}` as unread text. */
const holdsRule = (node: CssNode): boolean =>
  node.type === "Raw" ? hasBlock(node.value) : node.type === "Declaration" && !node.property.startsWith("--") && node.value.type === "Raw" && hasBlock(node.value.value)

/** Text outside the grammar matters only when a browser can find a selector, a block or a request in it. */
const canRequest = (text: string): boolean => {
  const tokens: readonly CssToken[] | undefined = componentValues(text)
  if (tokens === undefined) return componentValues(text.replaceAll(";", " ").replaceAll("}", " ")) === undefined || /[[({@]/.test(text)
  return tokens.some(
    (token, index) => token.kind === "symbol" && (["[", "{", "@"].includes(token.value) || (token.value === "(" && notations.has(tokens[index - 1]?.value.toLowerCase() ?? "")))
  )
}

const readRequest = (source: string, node: CssNode): CssRequest | undefined => {
  const notation = node.type === "Url" ? "url" : functionName(node)
  if (notation === undefined || !notations.has(notation)) return undefined
  const at = range(node)
  const escaped = source.slice(at.start, source.indexOf("(", at.start)).includes("\\")
  if (node.type === "Url") return { ...at, notation, targets: [node.value], dynamic: false, escaped }
  const targets: string[] = []
  let dynamic = false
  walk(node, {
    enter(this: { readonly skip: symbol }, child: CssNode) {
      const name = functionName(child)
      if (name !== undefined && labels.has(name)) return this.skip
      if (name !== undefined && substitutions.has(name)) dynamic = true
      if (child.type === "String" || child.type === "Url") targets.push(child.value)
      return undefined
    },
  })
  return { ...at, notation, targets, dynamic, escaped }
}

/** Find each request of a stylesheet. An unclosed block or URL at the end of the text is complete, as in a browser. */
export const readCssRequests = (source: string): CssRequests => {
  const attributes: CssAttribute[] = []
  const imports: CssImport[] = []
  const fonts: CssFontSource[] = []
  const requests: CssRequest[] = []
  const unread: CssRange[] = []

  /** Read one rule at the start of a text, then the remaining block content. */
  const nested = (from: CssLocation["start"], to: number, into: CssRequest[]): void => {
    const at = (start: CssLocation["start"], context: "stylesheet" | "declarationList"): CssNode =>
      parse(source.slice(start.offset, to), { ...options, context, offset: start.offset, line: start.line, column: start.column })
    const sheet = at(from, "stylesheet")
    const rule = sheet.type === "StyleSheet" ? sheet.children.first : null
    if (rule?.type !== "Rule") return void unread.push({ start: from.offset, end: to, line: from.line })
    visit(rule, into)
    const { end } = rule.loc!
    if (end.offset > from.offset && end.offset < to) visit(at(end, "declarationList"), into)
  }

  const visit = (root: CssNode, into: CssRequest[]): void =>
    walk(root, {
      enter(this: { readonly skip: symbol }, node: CssNode) {
        if (node.type === "Atrule" && node !== root) {
          const name = ident.decode(node.name).toLowerCase()
          if (name === "import") {
            let target: string | undefined
            let isUrl = false
            let dynamic = false
            if (node.prelude !== null) {
              walk(node.prelude, {
                enter(child: CssNode) {
                  if (target === undefined && child.type === "String") {
                    target = child.value
                  } else if (target === undefined && child.type === "Url") {
                    target = child.value
                    isUrl = true
                  } else {
                    const fn = functionName(child)
                    if (fn !== undefined && substitutions.has(fn)) dynamic = true
                  }
                  return undefined
                },
              })
            }
            const base = range(node)
            const escaped = source.slice(base.start, base.end).includes("\\")
            imports.push({ ...base, ...(target !== undefined ? { target } : {}), isUrl, dynamic: dynamic || escaped })
            return this.skip
          }
          // A namespace is a name, and @-moz-document compares the address of the page.
          if (name === "namespace") return this.skip
          if (name === "-moz-document") {
            if (node.block !== null) visit(node.block, into)
            return this.skip
          }
          if (name === "font-face") {
            const own: CssRequest[] = []
            visit(node, own)
            const limited = node.block?.children.some((child) => child.type === "Declaration" && ident.decode(child.property).toLowerCase() === "unicode-range") === true
            fonts.push({ ...range(node), requests: own, limited })
            return this.skip
          }
        }
        if (holdsRule(node) && node !== root) {
          nested(node.loc!.start, node.loc!.end.offset, into)
          return this.skip
        }
        if (node.type === "AttributeSelector") attributes.push({ ...range(node), name: componentValues(node.name.name)?.at(-1)?.value ?? node.name.name })
        if (node.type === "Raw" && canRequest(node.value)) unread.push(range(node))
        const request = readRequest(source, node)
        if (request === undefined) return undefined
        into.push(request)
        return this.skip
      },
    })
  visit(parse(source, options), requests)
  return { attributes, imports, fonts, requests, unread }
}
