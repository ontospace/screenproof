// CSS component values from the css-tree tokenizer, with the exact authored text.
import { ident, parse, string, tokenize, tokenTypes, url } from "css-tree"

/** CSS component values preserve token boundaries, strings, escapes, and source lines. */
export interface CssToken {
  readonly kind: "ident" | "number" | "string" | "space" | "symbol"
  readonly text: string
  readonly gap?: true
  readonly value: string
  readonly line: number
}

const closers: Readonly<Record<string, string>> = { "(": ")", "[": "]", "{": "}" }
const closing = (token: CssToken): string | undefined => (token.kind === "symbol" ? closers[token.value] : undefined)

class TokenList {
  readonly out: CssToken[] = []
  /** The closing symbols of the blocks that are open. */
  readonly open: string[] = []
  valid = true
  private gap = false

  constructor(
    private readonly source: string,
    private readonly line: number
  ) {}

  private push(kind: CssToken["kind"], value: string, text = value): void {
    const gap = this.gap && kind !== "space"
    this.out.push({ kind, value, text: gap ? `/**/${text}` : text, line: this.line, ...(gap ? { gap: true as const } : {}) })
    this.gap = false
  }

  private symbol(value: string): void {
    const closer = closers[value]
    if (closer !== undefined) this.open.push(closer)
    else if (value === ")" || value === "]" || value === "}") this.valid &&= this.open.pop() === value
    else if (this.open.length === 0 && (value === ";" || value === "!")) this.valid = false
    this.push("symbol", value)
  }

  private ident(text: string): void {
    this.push("ident", ident.decode(text), text)
  }

  private dimension(text: string): void {
    const value = parse(text, { context: "value" })
    const node = value.type === "Value" ? value.children.first : null
    if (node?.type !== "Dimension") return void (this.valid = false)
    this.push("number", node.value)
    this.ident(node.unit)
  }

  /** An unclosed string at the end of the input is valid. Close it, so the text can be read again. */
  private string(text: string): void {
    const value = string.decode(text)
    const closed = text.length > 1 && text.endsWith(text[0]!) && string.decode(text.slice(0, -1)) === value
    this.push("string", value, closed ? text : string.encode(value))
  }

  private url(text: string): void {
    const value = url.decode(text)
    const open = text.indexOf("(")
    this.ident(text.slice(0, open))
    this.push("symbol", "(")
    this.push("string", value, string.encode(value))
    this.push("symbol", ")")
  }

  add(type: number, start: number, end: number): void {
    const text = this.source.slice(start, end)
    switch (type) {
      case tokenTypes.WhiteSpace:
        if (this.out.at(-1)?.kind !== "space") this.push("space", " ")
        this.gap = false
        return
      case tokenTypes.Comment:
        this.gap = true
        return
      case tokenTypes.Ident:
        return this.ident(text)
      case tokenTypes.Function:
        this.ident(text.slice(0, -1))
        return this.symbol("(")
      case tokenTypes.AtKeyword:
      case tokenTypes.Hash:
        this.symbol(text[0]!)
        return this.ident(text.slice(1))
      case tokenTypes.Number:
        return this.push("number", text)
      case tokenTypes.Percentage:
        this.push("number", text.slice(0, -1))
        return this.symbol("%")
      case tokenTypes.Dimension:
        return this.dimension(text)
      case tokenTypes.String:
        return this.string(text)
      case tokenTypes.Url:
        return this.url(text)
      case tokenTypes.BadString:
      case tokenTypes.BadUrl:
        this.valid = false
        return
      case tokenTypes.CDO:
      case tokenTypes.CDC:
        for (const char of text) this.push("symbol", char)
        return
      default:
        this.symbol(text)
    }
  }

  finish(): readonly CssToken[] {
    while (this.open.length > 0) this.symbol(this.open.at(-1)!)
    return trimCss(this.out)
  }
}

/** Read one value. An input that is not one declaration value, such as `a; b`, has no list. */
export const componentValues = (text: string, line = 1): readonly CssToken[] | undefined => {
  const list = new TokenList(text, line)
  tokenize(text, (type, start, end) => list.add(type, start, end))
  return list.valid ? list.finish() : undefined
}

/** Component values of a text. Unparseable text becomes one symbol, which no value reader accepts. */
export const tokenizeCss = (source: string, line = 1): readonly CssToken[] => componentValues(source, line) ?? [{ kind: "symbol", text: source, value: source, line }]

export const isSymbol = (token: CssToken | undefined, value: string): boolean => token?.kind === "symbol" && token.value === value
export const isIdent = (token: CssToken | undefined, value: string): boolean => token?.kind === "ident" && token.value.toLowerCase() === value
export const cssText = (tokens: readonly CssToken[]): string =>
  tokens
    .map((token) => token.text)
    .join("")
    .trim()

export const trimCss = (tokens: readonly CssToken[]): readonly CssToken[] => {
  let start = 0
  let end = tokens.length
  while (start < end && tokens[start]?.kind === "space") start += 1
  while (end > start && tokens[end - 1]?.kind === "space") end -= 1
  return tokens.slice(start, end)
}

/** The end of a block or function in a component-value list. */
export const matchingEnd = (tokens: readonly CssToken[], open: number): number => {
  const first = tokens[open]
  const ending = first === undefined ? undefined : closing(first)
  if (ending === undefined) return -1
  const stack = [ending]
  for (let i = open + 1; i < tokens.length; i += 1) {
    const token = tokens[i]!
    const next = closing(token)
    if (next !== undefined) stack.push(next)
    else if (isSymbol(token, stack.at(-1)!)) {
      stack.pop()
      if (stack.length === 0) return i
    }
  }
  return -1
}

export const topLevelIndex = (tokens: readonly CssToken[], from: number, accepts: (token: CssToken) => boolean): number => {
  for (let i = from; i < tokens.length; i += 1) {
    const token = tokens[i]!
    if (accepts(token)) return i
    if (closing(token) === undefined) continue
    i = matchingEnd(tokens, i)
    if (i < 0) return -1
  }
  return -1
}

/** Divide a component-value list at its top-level separators. */
export const splitCss = (tokens: readonly CssToken[], separator: (token: CssToken) => boolean): (readonly CssToken[])[] => {
  const parts: (readonly CssToken[])[] = []
  let start = 0
  while (start <= tokens.length) {
    const end = topLevelIndex(tokens, start, separator)
    parts.push(trimCss(tokens.slice(start, end < 0 ? tokens.length : end)))
    if (end < 0) break
    start = end + 1
  }
  return parts
}

export const cssWords = (tokens: readonly CssToken[]): (readonly CssToken[])[] => splitCss(tokens, (t) => t.kind === "space").filter((part) => part.length > 0)
