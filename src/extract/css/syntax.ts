import { resolveCssPath } from "./paths"

/** CSS component values preserve token boundaries, strings, escapes, and source lines. */
export interface CssToken {
  readonly kind: "ident" | "number" | "string" | "space" | "symbol"
  readonly text: string
  readonly gap?: true
  readonly value: string
  readonly line: number
}

export interface CssSource {
  readonly filePath: string
  readonly source: string
  readonly media?: string
}

export interface CssSite {
  readonly file: string
  readonly line: number
}

export interface Declaration extends CssSite {
  readonly property: string
  readonly value: readonly CssToken[]
  readonly important: boolean
  readonly order: number
}

export interface CssContext {
  readonly media: readonly (readonly CssToken[])[]
  readonly entry?: string
  readonly opaque: readonly string[]
  readonly layer: readonly number[]
}

export interface StyleRule extends CssSite, CssContext {
  readonly selector: readonly CssToken[]
  readonly declarations: readonly Declaration[]
}

export interface FontFaceRule extends CssSite, CssContext {
  readonly declarations: readonly Declaration[]
}

export interface AnimationFrame {
  readonly offsets: readonly string[]
  readonly declarations: readonly Declaration[]
}

export interface KeyframesRule extends CssSite, CssContext {
  readonly name: string
  readonly frames: readonly AnimationFrame[]
  readonly order: number
  readonly syntaxIssue?: string
}

export interface Stylesheets {
  readonly rules: readonly StyleRule[]
  readonly keyframes: readonly KeyframesRule[]
  readonly issues: readonly (CssSite & { readonly message: string })[]
  readonly registeredProperties: ReadonlySet<string>
  readonly fonts?: readonly FontFaceRule[]
}

const whitespace = /[\t\n\f\r ]/
const nameStart = /[A-Za-z_\u0080-\uFFFF]/
const nameChar = /[A-Za-z_0-9\u0080-\uFFFF-]/
const numberStart = /^[+-]?(?:\d*\.\d+|\d+)(?:[eE][+-]?\d+)?/
const escapeStart = /^([\da-fA-F]{1,6})(?:\r\n|[\t\n\f\r ])?/

const escape = (source: string, index: number): { value: string; end: number } => {
  const hex = escapeStart.exec(source.slice(index + 1))
  if (hex !== null) {
    const cp = Number.parseInt(hex[1]!, 16)
    return { value: cp === 0 || cp > 0x10ffff || (cp >= 0xd800 && cp <= 0xdfff) ? "\uFFFD" : String.fromCodePoint(cp), end: index + hex[0].length + 1 }
  }
  const value = source[index + 1] ?? "\uFFFD"
  return { value: value === "\n" ? "" : value, end: index + (index + 1 < source.length ? 2 : 1) }
}

const startsName = (source: string, i: number): boolean => {
  const c = source[i] ?? ""
  const next = source[i + 1] ?? ""
  return nameStart.test(c) || c === "\\" || (c === "-" && (next === "-" || next === "\\" || nameStart.test(next)))
}

export const tokenizeCss = (source: string, firstLine = 1): CssToken[] => {
  const out: CssToken[] = []
  let i = 0
  let line = firstLine
  let gap = false
  while (i < source.length) {
    const start = i
    const startLine = line
    const first = source[i]!
    let kind: CssToken["kind"] = "symbol"
    let value: string | undefined
    if (first === "/" && source[i + 1] === "*") {
      const close = source.indexOf("*/", i + 2)
      i = close === -1 ? source.length : close + 2
      gap = true
    } else if (whitespace.test(first)) {
      kind = "space"
      while (i < source.length && whitespace.test(source[i]!)) i += 1
      value = " "
    } else if (first === '"' || first === "'") {
      kind = "string"
      value = ""
      i += 1
      while (i < source.length && source[i] !== first && source[i] !== "\n" && source[i] !== "\r" && source[i] !== "\f") {
        if (source[i] === "\\") {
          const escaped = escape(source, i)
          value += escaped.value
          i = escaped.end
        } else {
          value += source[i]
          i += 1
        }
      }
      if (source[i] === first) i += 1
      else kind = "symbol"
    } else if (startsName(source, i)) {
      kind = "ident"
      value = ""
      while (i < source.length) {
        const c = source[i]!
        if (c === "\\") {
          const escaped = escape(source, i)
          value += escaped.value
          i = escaped.end
        } else if (nameChar.test(c)) {
          value += c
          i += 1
        } else break
      }
    } else {
      const n = "+-.0123456789".includes(first) ? numberStart.exec(source.slice(i))?.[0] : undefined
      kind = n === undefined ? "symbol" : "number"
      value = n ?? first
      i += value.length
    }
    const text = source.slice(start, i)
    line += (text.match(/\r\n|[\n\r\f]/g) ?? []).length
    if (value !== undefined) {
      out.push({ kind, text, value, line: startLine, ...(gap && kind !== "space" ? { gap: true } : {}) })
      gap = false
    }
  }
  return out
}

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

const closing = (token: CssToken): string | undefined => {
  if (token.kind !== "symbol") return undefined
  if (token.value === "(") return ")"
  if (token.value === "[") return "]"
  return token.value === "{" ? "}" : undefined
}

export const matchingEnd = (tokens: readonly CssToken[], open: number): number => {
  const first = tokens[open]
  const ending = first === undefined ? undefined : closing(first)
  if (ending === undefined) return -1
  const stack = [ending]
  for (let i = open + 1; i < tokens.length; i += 1) {
    const token = tokens[i]!
    const next = closing(token)
    if (next !== undefined) {
      stack.push(next)
    } else if (isSymbol(token, stack.at(-1)!)) {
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

interface Block {
  readonly header: readonly CssToken[]
  readonly body?: readonly CssToken[]
  readonly malformed?: boolean
}

const readBlocks = function* (tokens: readonly CssToken[]): Iterable<Block> {
  let start = 0
  while (start < tokens.length) {
    const split = topLevelIndex(tokens, start, (t) => isSymbol(t, "{") || isSymbol(t, ";"))
    if (split < 0) {
      const header = trimCss(tokens.slice(start))
      if (header.length > 0) yield { header, malformed: true }
      return
    }
    const header = trimCss(tokens.slice(start, split))
    if (isSymbol(tokens[split], ";")) {
      if (header.length > 0) yield { header }
      start = split + 1
      continue
    }
    const end = matchingEnd(tokens, split)
    if (end < 0) {
      yield { header, malformed: true }
      return
    }
    yield { header, body: tokens.slice(split + 1, end) }
    start = end + 1
  }
}

export const parseStylesheets = (sources: readonly CssSource[], available: readonly CssSource[] = sources): Stylesheets => {
  const byPath = new Map(available.map((source) => [source.filePath.replace(/^\.\//, ""), source]))
  const activeImports = new Set<string>()
  const rules: StyleRule[] = []
  const keyframes: KeyframesRule[] = []
  const fonts: FontFaceRule[] = []
  const issues: (CssSite & { readonly message: string })[] = []
  const registeredProperties = new Set<string>()
  const layers = new Map<string, Map<string, number>>()
  let order = 0

  const layerFor = (parent: readonly number[], name: string): readonly number[] => {
    let path = parent
    for (const part of name.split(".")) {
      const key = path.join(".")
      const siblings = layers.get(key) ?? new Map<string, number>()
      layers.set(key, siblings)
      const id = siblings.get(part) ?? siblings.size
      siblings.set(part, id)
      path = [...path, id]
    }
    return path
  }

  const declarations = (body: readonly CssToken[], file: string): readonly Declaration[] => {
    const out: Declaration[] = []
    for (const part of splitCss(body, (t) => isSymbol(t, ";"))) {
      const colon = topLevelIndex(part, 0, (t) => isSymbol(t, ":"))
      if (colon <= 0) continue
      const property = trimCss(part.slice(0, colon))
      const name = property.length === 1 && property[0]!.kind === "ident" ? property[0]! : undefined
      if (name === undefined) continue
      let value = trimCss(part.slice(colon + 1))
      const bang = topLevelIndex(value, 0, (t) => isSymbol(t, "!"))
      const last = bang < 0 ? [] : trimCss(value.slice(bang + 1))
      const important = last.length === 1 && isIdent(last[0], "important")
      if (important) value = trimCss(value.slice(0, bang))
      else if (bang >= 0) continue
      const custom = name.value.startsWith("--")
      if (value.length > 0 || custom) out.push({ property: custom ? name.value : name.value.toLowerCase(), value, important, order: order++, file, line: name.line })
    }
    return out
  }

  const read = (tokens: readonly CssToken[], file: string, context: CssContext, depth: number): void => {
    if (depth > 40) {
      issues.push({ file, line: tokens[0]?.line ?? 1, message: "CSS nesting exceeds 40 levels." })
      return
    }
    let canImport = depth === 0
    for (const { header, body, malformed } of readBlocks(tokens)) {
      const line = header[0]?.line ?? body?.[0]?.line ?? 1
      const at = isSymbol(header[0], "@") && header[1]?.kind === "ident" && header[1].gap !== true ? header[1].value.toLowerCase() : undefined
      const arg = trimCss(header.slice(2))
      const wasImportable = canImport
      if (at !== "import" && at !== "charset" && !(at === "layer" && body === undefined)) canImport = false
      if (malformed) {
        issues.push({ file, line, message: "Cannot lower an unterminated CSS rule or at-rule." })
      } else if (at === undefined && body !== undefined) {
        if (topLevelIndex(body, 0, (t) => isSymbol(t, "{")) >= 0)
          issues.push({ file, line, message: "Nested CSS rule or block-valued declaration requires additional cascade semantics." })
        rules.push({ ...context, file, line, selector: header, declarations: declarations(body, file) })
      } else if (at === "media" && body !== undefined) {
        read(body, file, { ...context, media: [...context.media, arg] }, depth + 1)
      } else if (at === "layer") {
        for (const name of splitCss(arg, (t) => isSymbol(t, ","))) {
          const layer = layerFor(context.layer, cssText(name) || `anonymous-${order++}`)
          if (body !== undefined) read(body, file, { ...context, layer }, depth + 1)
        }
      } else if ((at === "keyframes" || at === "-webkit-keyframes") && body !== undefined) {
        const name = arg[0]
        if (arg.length !== 1 || name === undefined || (name.kind !== "ident" && name.kind !== "string")) continue
        const frames: AnimationFrame[] = []
        let syntaxIssue: string | undefined
        for (const frame of readBlocks(body)) {
          if (frame.body === undefined || frame.malformed) {
            syntaxIssue = "Cannot parse a keyframe block."
            continue
          }
          const offsets = splitCss(frame.header, (token) => isSymbol(token, ",")).map(cssText)
          frames.push({ offsets, declarations: declarations(frame.body, file) })
        }
        keyframes.push({ ...context, file, line, name: name.value, frames, order: order++, ...(syntaxIssue === undefined ? {} : { syntaxIssue }) })
      } else if (at === "property" && arg.length === 1 && arg[0]?.kind === "ident") {
        registeredProperties.add(arg[0].value)
      } else if (at === "font-face" && arg.length === 0 && body !== undefined) {
        fonts.push({ ...context, file, line, declarations: declarations(body, file) })
      } else if (at === "container" || at === "supports" || at === "scope" || at === "starting-style" || at === "document") {
        if (body !== undefined) read(body, file, { ...context, opaque: [...context.opaque, cssText(header)] }, depth + 1)
      } else if (at === "import" && body === undefined && wasImportable) {
        const first = arg[0]
        const close = isIdent(first, "url") && arg[1]?.gap !== true && isSymbol(arg[1], "(") ? matchingEnd(arg, 1) : -1
        const contents = close < 0 ? [] : trimCss(arg.slice(2, close))
        const reference =
          first?.kind === "string" ? first.value : close > 0 ? (contents.length === 1 && contents[0]?.kind === "string" ? contents[0].value : cssText(contents)) : undefined
        const imported = reference === undefined ? undefined : resolveCssPath(file, reference)
        const source = imported === undefined ? undefined : byPath.get(imported)
        if (source === undefined || activeImports.has(source.filePath)) {
          issues.push({ file, line, message: `@import '${reference ?? ""}' is unresolved or circular in the supplied stylesheet snapshot.` })
          continue
        }
        let tail = trimCss(arg.slice(close < 0 ? 1 : close + 1))
        let next = context
        if (isIdent(tail[0], "layer")) {
          const stop = isSymbol(tail[1], "(") ? matchingEnd(tail, 1) : -1
          const name = stop > 0 ? cssText(tail.slice(2, stop)) : `anonymous-${order++}`
          next = { ...next, layer: layerFor(next.layer, name) }
          tail = trimCss(tail.slice(stop < 0 ? 1 : stop + 1))
        }
        if (isIdent(tail[0], "supports") && isSymbol(tail[1], "(")) {
          const stop = matchingEnd(tail, 1)
          if (stop < 0) {
            issues.push({ file, line, message: "@import has an unterminated supports condition." })
            continue
          }
          next = { ...next, opaque: [...next.opaque, cssText(tail.slice(0, stop + 1))] }
          tail = trimCss(tail.slice(stop + 1))
        }
        if (tail.length > 0) next = { ...next, media: [...next.media, tail] }
        readSource(source, next, activeImports.size)
      } else if (at === "namespace") {
        issues.push({ file, line, message: "@namespace requires namespace-aware selector matching." })
      }
    }
  }
  const readSource = (source: CssSource, context: CssContext, depth: number): void => {
    if (source.source.length > 4_000_000) {
      issues.push({ file: source.filePath, line: 1, message: "Stylesheet exceeds the four-million-character parsing limit." })
      return
    }
    if (depth > 30) {
      issues.push({ file: source.filePath, line: 1, message: "@import depth exceeds 30 stylesheets." })
      return
    }
    activeImports.add(source.filePath)
    const media = source.media === undefined ? context.media : [...context.media, tokenizeCss(source.media)]
    read(tokenizeCss(source.source), source.filePath, { ...context, media }, 0)
    activeImports.delete(source.filePath)
  }
  for (const file of sources) readSource(file, { media: [], opaque: [], layer: [], entry: file.filePath }, 0)
  return { rules, keyframes, issues, registeredProperties, ...(fonts.length === 0 ? {} : { fonts }) }
}
