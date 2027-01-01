// CSS component values as lightningcss reports them, aligned with the authored text.
import type { TokenOrValue } from "lightningcss"
import { cssEngine, decodeCss, encodeCss, type TypedDeclaration } from "./engine"
import { percentAmount, shortestSingle, singlePrecisionSafe } from "./exact"

/** CSS component values preserve token boundaries, strings, escapes, and source lines. */
export interface CssToken {
  readonly kind: "ident" | "number" | "string" | "space" | "symbol"
  readonly text: string
  readonly gap?: true
  readonly value: string
  readonly line: number
}

// lightningcss converts a color in an untyped value to 8-bit channels. A reserved
// name keeps the function and its authored arguments in the component-value list.
const guard = "--spv3-"
const colorFunctions = /(?<![\w-])(rgba?|hsla?|hwb|lab|lch|oklab|oklch|color|color-mix|light-dark)\(/gi
const hexColor = /(?<![\w-])#([0-9a-f]{3,8})(?![\w-])/gi
const protect = (text: string): string => text.replace(colorFunctions, `${guard}$1(`).replace(hexColor, `${guard}hash-$1`)
const restore = (text: string): string => (text.includes(guard) ? text.replaceAll(`${guard}hash-`, "#").replaceAll(guard, "") : text)

const fixedTokens: Readonly<Record<string, string>> = {
  colon: ":",
  semicolon: ";",
  comma: ",",
  "include-match": "~=",
  "dash-match": "|=",
  "prefix-match": "^=",
  "suffix-match": "$=",
  "substring-match": "*=",
  cdo: "<!--",
  cdc: "-->",
  "parenthesis-block": "(",
  "square-bracket-block": "[",
  "curly-bracket-block": "{",
  "close-parenthesis": ")",
  "close-square-bracket": "]",
  "close-curly-bracket": "}",
}

const numeric = /[+-]?(?:\d*\.\d+|\d+)(?:e[+-]?\d+)?/iy
const blank = /(?:[\t\n\f\r ]+|\/\*[\s\S]*?\*\/)+/y

const timeUnits: Readonly<Record<string, string>> = { seconds: "s", milliseconds: "ms" }

/** Walk the typed values beside the authored text. The text supplies exact numbers and spelling. */
class Reader {
  readonly out: CssToken[] = []
  private at = 0
  private aligned = true
  private gap = false
  private readonly precise: boolean

  constructor(
    private readonly source: string,
    private readonly line: number
  ) {
    this.precise = singlePrecisionSafe(source)
  }

  private take(pattern: RegExp): string | undefined {
    if (!this.aligned) return undefined
    pattern.lastIndex = this.at
    const found = pattern.exec(this.source)?.[0]
    if (found !== undefined) this.at += found.length
    return found
  }

  private literal(text: string): string | undefined {
    if (!this.aligned) return undefined
    if (this.source.slice(this.at, this.at + text.length).toLowerCase() !== text.toLowerCase()) {
      this.take(blank)
      if (this.source.slice(this.at, this.at + text.length).toLowerCase() !== text.toLowerCase()) {
        this.aligned = false
        return undefined
      }
    }
    this.at += text.length
    return this.source.slice(this.at - text.length, this.at)
  }

  private push(kind: CssToken["kind"], value: string, text = value): void {
    const own = restore(value)
    const gap = this.gap && kind !== "space"
    this.out.push({ kind, value: own, text: `${gap ? "/**/" : ""}${restore(text)}`, line: this.line, ...(gap ? { gap: true as const } : {}) })
    this.gap = false
  }

  private symbols(text: string): void {
    this.literal(text)
    for (const char of text) this.push("symbol", char)
  }

  private number(value: number | null, unit: string, percent = false): void {
    let lexeme = this.take(numeric)
    if (lexeme === undefined && this.aligned) {
      this.take(blank)
      lexeme = this.take(numeric)
    }
    if (lexeme === undefined) this.aligned = false
    // Without the authored text, keep the number only when one 32-bit float identifies it.
    if (lexeme === undefined) lexeme = value !== null && this.precise ? String(percent ? percentAmount(value) : shortestSingle(value)) : "unrepresentable"
    this.push("number", lexeme)
    if (unit === "") return
    const authored = this.literal(unit) ?? unit
    if (percent) this.push("symbol", unit)
    else this.push("ident", authored)
  }

  private ident(name: string): void {
    if (name.startsWith(`${guard}hash-`)) {
      this.literal(name)
      this.push("symbol", "#")
      this.push("ident", name.slice(guard.length + 5))
      return
    }
    const plain = /^-?[A-Za-z_\u0080-\uFFFF-][\w\u0080-\uFFFF-]*$/.test(name)
    if (plain) this.push("ident", name, this.literal(name) ?? name)
    else {
      this.aligned = false
      this.push("ident", name, globalThis.CSS?.escape?.(name) ?? name.replace(/[^\w\u0080-\uFFFF-]/g, "\\$&").replace(/^(-?)(\d)/, "$1\\3$2 "))
    }
  }

  private string(value: string): void {
    const quote = this.aligned ? this.source[this.at] : undefined
    if (quote === '"' || quote === "'") {
      const authored = this.literal(`${quote}${value}${quote}`)
      if (authored !== undefined) return this.push("string", value, authored)
    }
    this.aligned = false
    this.push("string", value, JSON.stringify(value).replace(/\\n/g, "\\a "))
  }

  private call(name: string, body: () => void): void {
    this.ident(name)
    this.symbols("(")
    body()
    this.literal(")")
    this.push("symbol", ")")
  }

  read(values: readonly TokenOrValue[]): void {
    for (const item of values) this.one(item)
  }

  private one(item: TokenOrValue): void {
    switch (item.type) {
      case "token":
        return this.token(item.value)
      case "length":
        return this.number(item.value.value, item.value.unit)
      case "time":
        return this.number(item.value.value, timeUnits[item.value.type]!)
      case "angle":
      case "resolution":
        return this.number(item.value.value, item.value.type)
      case "dashed-ident":
        return this.ident(item.value)
      case "animation-name":
        return item.value.type === "none" ? this.ident("none") : item.value.type === "string" ? this.string(item.value.value) : this.ident(item.value.value)
      case "function":
        return this.call(item.value.name, () => this.read(item.value.arguments))
      case "var":
        return this.call("var", () => {
          this.ident(item.value.name.ident)
          if (item.value.fallback === null || item.value.fallback === undefined) return
          this.fallback(item.value.fallback)
        })
      case "env":
        return this.call("env", () => {
          this.ident(item.value.name.type === "ua" ? item.value.name.value : item.value.name.type === "custom" ? item.value.name.ident : item.value.name.value)
          this.aligned = false
          for (const index of item.value.indices ?? []) {
            this.push("space", " ")
            this.number(index, "")
          }
          if (item.value.fallback === null || item.value.fallback === undefined) return
          this.fallback(item.value.fallback)
        })
      case "url":
        return this.url(item.value.url)
      default:
        // Protected spellings keep colors out of this list. Anything else has no faithful text.
        this.aligned = false
        this.push("symbol", "unrepresentable")
    }
  }

  private fallback(values: readonly TokenOrValue[]): void {
    this.symbols(",")
    if (this.take(blank) !== undefined) this.push("space", " ")
    this.read(values)
  }

  private url(value: string): void {
    const name = this.literal("url") ?? "url"
    this.push("ident", name)
    this.symbols("(")
    this.take(blank)
    const quoted = this.aligned && ['"', "'"].includes(this.source[this.at]!)
    if (quoted) this.string(value)
    else {
      const raw = this.literal(value)
      this.push("string", value, raw ?? JSON.stringify(value))
    }
    this.literal(")")
    this.push("symbol", ")")
  }

  private token(token: Extract<TokenOrValue, { readonly type: "token" }>["value"]): void {
    switch (token.type) {
      case "white-space":
        this.take(blank)
        if (this.out.at(-1)?.kind !== "space") this.push("space", " ")
        this.gap = false
        return
      case "comment":
        this.take(blank)
        this.gap = true
        return
      case "ident":
        return this.ident(token.value)
      case "number":
        return this.number(token.value, "")
      case "percentage":
        return this.number(token.value, "%", true)
      case "dimension":
        return this.number(token.value, token.unit)
      case "string":
        return this.string(token.value)
      case "delim":
        return this.symbols(token.value)
      case "hash":
      case "id-hash":
        this.symbols("#")
        return this.ident(token.value)
      case "at-keyword":
        this.symbols("@")
        return this.ident(token.value)
      case "function":
        this.ident(token.value)
        return this.symbols("(")
      case "unquoted-url":
        return this.url(token.value)
      case "bad-url":
      case "bad-string":
        this.aligned = false
        return this.push("symbol", token.value)
      default:
        return this.symbols(fixedTokens[token.type] ?? "?")
    }
  }
}

const customValues = (declaration: TypedDeclaration): { readonly name: string; readonly value: readonly TokenOrValue[] } | undefined =>
  declaration.property === "custom" ? declaration.value : undefined

/** Read many balanced declaration values in one parser call. */
export const componentValueLists = (texts: readonly { readonly text: string; readonly line: number }[]): readonly (readonly CssToken[] | undefined)[] => {
  const engine = cssEngine()
  if (engine === undefined || texts.length === 0) return texts.map(() => undefined)
  const found = new Map<string, readonly TokenOrValue[]>()
  const sources = texts.map(({ text }) => protect(text))
  try {
    engine.transformStyleAttribute({
      filename: "values.css",
      code: encodeCss(sources.map((text, index) => `--v${index}:${text}`).join(";")),
      visitor: {
        Declaration(declaration) {
          const custom = customValues(declaration)
          if (custom !== undefined) found.set(custom.name, custom.value)
        },
      },
    })
  } catch {
    found.clear()
  }
  if (found.size !== texts.length) return texts.length === 1 ? [undefined] : texts.map((item) => componentValueLists([item])[0])
  return texts.map(({ line }, index) => {
    const reader = new Reader(sources[index]!, line)
    reader.read(found.get(`--v${index}`) ?? [])
    return trimCss(reader.out)
  })
}

/** Read one value. An input that is not one declaration value, such as `a; b`, has no list. */
export const componentValues = (text: string, line = 1): readonly CssToken[] | undefined => {
  const engine = cssEngine()
  if (engine === undefined) return undefined
  if (text.includes("!")) {
    try {
      const { code } = engine.transformStyleAttribute({ filename: "value.css", code: encodeCss(`--v:${text}`), visitor: {} })
      if (/!\s*important\s*$/i.test(decodeCss(code)) && /!\s*important\s*$/i.test(text)) return undefined
    } catch {
      return undefined
    }
  }
  return componentValueLists([{ text, line }])[0]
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

const closers: Readonly<Record<string, string>> = { "(": ")", "[": "]", "{": "}" }
const closing = (token: CssToken): string | undefined => (token.kind === "symbol" ? closers[token.value] : undefined)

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
