// Lowers the ICU MessageFormat AST to the parts that the catalog checks compare. Selectors keep
// their submessages so each branch is checked. i18next and printf placeholders are not ICU syntax.
import { parse, type Content, type FunctionArg, type Octothorpe, type PlainArg, type Select } from "@messageformat/parser"

interface TextPart {
  readonly kind: "text"
  readonly text: string
}

interface ArgumentPart {
  readonly kind: "argument"
  readonly id: string
  readonly format: string
}

interface PrintfPart {
  readonly kind: "printf"
  readonly index?: number
  readonly format: string
}

export interface SelectorPart {
  readonly kind: "plural" | "selectordinal" | "select"
  readonly id: string
  readonly offset: number
  readonly cases: ReadonlyMap<string, readonly MessagePart[]>
}

export type MessagePart = TextPart | ArgumentPart | SelectorPart | PrintfPart
export const isSelector = (part: MessagePart): part is SelectorPart => part.kind === "plural" || part.kind === "selectordinal" || part.kind === "select"

interface ParsedMessage {
  readonly parts: readonly MessagePart[]
  readonly problem?: string
  /** The message can be valid, but this analysis does not model it. */
  readonly incomplete?: boolean
}

type Token = Content | PlainArg | FunctionArg | Select | Octothorpe

const MAX_DEPTH = 64
const NESTING = `Message nesting exceeds ${MAX_DEPTH} levels`
const OPEN_QUOTE = "Quotation without a closing apostrophe"
const simpleFormats = new Set(["number", "date", "time", "spellout", "ordinal", "duration"])
const printfSplit = /(%%|%(?:\d+\$)?[-+ 0#]*\d*(?:\.\d+)?[sdif])/
const printfToken = /^%(?:(\d+)\$)?[-+ 0#]*\d*(?:\.\d+)?([sdif])$/
const quoted = /'[{}#](?:[^']|'')*'(?!')|''/g

class MessageProblem extends Error {
  constructor(
    message: string,
    readonly incomplete: boolean
  ) {
    super(message)
  }
}
const at = (message: string, offset: number): string => `${message} at UTF-16 offset ${offset}`
const invalid = (message: string, offset: number): never => {
  throw new MessageProblem(at(message, offset), false)
}
const unsupported = (message: string, offset: number): never => {
  throw new MessageProblem(at(message, offset), true)
}

// ICU names cannot contain punctuation. i18next writes `{{- user.name, format}}`, and some libraries
// write `{user.name}`. Each such name becomes one ICU name of equal length, so offsets do not change.
// ASCII punctuation in the name moves to a private-use block and is restored from the AST.
const PRIVATE = 0xe000
const HIDDEN_BRACE = String.fromCharCode(PRIVATE + 123)
const interpolation = /\{(\{\s*-?\s*[\p{L}\p{N}_.-]+\s*(?:,[^{}]*)?\})\}/gu
const dottedName = /(\{\s*)([\p{L}\p{N}_]+(?:[.-]+[\p{L}\p{N}_]+)+)(?=\s*[,}])/gu
const interpolationBody = /^\{\s*(-?)\s*([\p{L}\p{N}_.-]+?)\s*(?:,\s*([\p{L}\p{N}_.-]*).*)?\}$/su
const hasPrivate = /[\ue000-\ue07f]/
const hide = (text: string): string => text.replace(/[^\p{L}\p{N}]/gu, (char) => (char.charCodeAt(0) < 128 ? String.fromCharCode(PRIVATE + char.charCodeAt(0)) : char))
const restore = (text: string): string => text.replace(/[\ue000-\ue07f]/g, (char) => String.fromCharCode(char.charCodeAt(0) - PRIVATE))

const hideDotted = (source: string): string => source.replace(dottedName, (_, open: string, name: string) => open + hide(name))
const hideInterpolations = (source: string, within: (offset: number) => boolean): string =>
  source.replace(interpolation, (match, body: string, offset: number) => (within(offset) ? `{${hide(body)}}` : match))

const textParts = (token: Content): MessagePart[] => {
  // An interpolation that the grammar read as text or as a branch body would lose its placeholder.
  if (token.value.includes(HIDDEN_BRACE)) unsupported("Interpolation inside a quoted or nested ICU message", token.ctx.offset)
  const value = restore(token.value)
  const parts: MessagePart[] = []
  let text = ""
  const flush = (): void => {
    if (text !== "") parts.push({ kind: "text", text })
    text = ""
  }
  const chunks = value.split(printfSplit)
  for (const [offset, chunk] of chunks.entries()) {
    if (offset % 2 === 0) {
      text += chunk
      continue
    }
    if (chunk === "%%") {
      text += "%"
      continue
    }
    const match = printfToken.exec(chunk)
    if (match === null) continue
    const index = match[1] === undefined ? undefined : Number(match[1])
    if (index !== undefined && (!Number.isSafeInteger(index) || index < 1)) invalid("Invalid printf position", token.ctx.offset + Math.max(0, token.ctx.text.indexOf(chunk)))
    flush()
    parts.push({ kind: "printf", ...(index === undefined ? {} : { index }), format: match[2] === "i" ? "d" : match[2]! })
  }
  flush()
  return parts
}

const argumentPart = (token: PlainArg): ArgumentPart => {
  const id = restore(token.arg)
  const body = interpolationBody.exec(id)
  if (body === null) return { kind: "argument", id, format: "value" }
  // i18next treats "{{- name}}" as an unescaped interpolation.
  const format = body[1] === "-" ? "unescaped" : "value"
  if (body[3] === "") invalid(`Missing format for "${body[2]}"`, token.ctx.offset)
  return { kind: "argument", id: body[2]!, format: body[3] === undefined ? format : `${format}:${body[3]}` }
}

const functionPart = (token: FunctionArg): ArgumentPart => {
  const id = restore(token.arg)
  if (!simpleFormats.has(token.key)) unsupported(`Unsupported format "${token.key}" for "${id}"`, token.ctx.offset)
  if (token.param?.some(({ type }) => type !== "content" && type !== "octothorpe")) unsupported(`Nested format style for "${id}"`, token.ctx.offset)
  return { kind: "argument", id, format: token.key }
}

const selectorPart = (token: Select, depth: number): SelectorPart => {
  const id = restore(token.arg)
  const cases = new Map<string, readonly MessagePart[]>()
  for (const { key, tokens, ctx } of token.cases) {
    const label = key.startsWith("=") ? `=${Number(key.slice(1))}` : key
    if (cases.has(label)) invalid(`Duplicate "${label}" branch for "${id}"`, ctx.offset)
    cases.set(label, lowerTokens(tokens, depth + 1))
  }
  if (!cases.has("other")) invalid(`Missing "other" branch for "${id}"`, token.ctx.offset)
  return { kind: token.type, id, offset: token.pluralOffset ?? 0, cases }
}

const lowerTokens = (tokens: readonly Token[], depth: number): readonly MessagePart[] => {
  if (depth > MAX_DEPTH) throw new MessageProblem(NESTING, true)
  const parts = tokens.flatMap((token, index): readonly MessagePart[] => {
    switch (token.type) {
      case "content": {
        // In ICU an apostrophe before a brace opens a quotation that can extend to the message end.
        const closesMessage = depth === 0 && index === tokens.length - 1
        const following = tokens[index + 1]
        const next = following?.type === "argument" && following.arg.startsWith(HIDDEN_BRACE) ? undefined : following?.type
        const literal = token.ctx.text.replace(quoted, "")
        if (/'[{}]/.test(literal) || (!closesMessage && literal.endsWith("'") && next !== "octothorpe")) unsupported(OPEN_QUOTE, token.ctx.offset)
        if (literal.endsWith("{") && next !== undefined && next !== "octothorpe") {
          if (depth === 0) invalid("Unclosed interpolation", token.ctx.offset + token.ctx.text.length - 1)
          unsupported("Interpolation inside an ICU branch", token.ctx.offset)
        }
        return textParts(token)
      }
      case "octothorpe":
        return [{ kind: "text", text: "#" }]
      case "argument":
        return [argumentPart(token)]
      case "function":
        return [functionPart(token)]
      default:
        return [selectorPart(token, depth)]
    }
  })
  return parts.reduce<MessagePart[]>((merged, part) => {
    const last = merged.at(-1)
    if (part.kind === "text" && last?.kind === "text") merged[merged.length - 1] = { kind: "text", text: last.text + part.text }
    else merged.push(part)
    return merged
  }, [])
}

/** Turn the parser's one-based line and column into an offset in the source. */
const syntaxProblem = (source: string, error: Error): MessageProblem => {
  const [summary = ""] = error.message.split("\n")
  const position = / at line (\d+) col (\d+):?$/.exec(summary)
  const description = position === null ? summary : summary.slice(0, position.index)
  const lines = source.split("\n").slice(0, Number(position?.[1] ?? 1) - 1)
  const offset = lines.reduce((total, line) => total + line.length + 1, 0) + Number(position?.[2] ?? 1) - 1
  // ICU also permits signed and decimal numbers, which the grammar of the parser does not have.
  const signedNumber = /(?:offset\s*:\s*|=)(?:[+-]\s*[\d.]|\d*\.\d)/.test(source)
  if (/'[{}]/.test(source.replace(quoted, ""))) return new MessageProblem(at(OPEN_QUOTE, offset), true)
  const incomplete = signedNumber || description.startsWith("Unsupported escape pattern")
  return new MessageProblem(at(`${signedNumber ? "Unsupported signed or decimal plural number: " : ""}${restore(description)}`, offset), incomplete)
}

const tokensOf = (source: string): readonly Token[] => {
  try {
    return parse(source, { strictPluralKeys: false })
  } catch (error) {
    if (error instanceof RangeError) throw new MessageProblem(NESTING, true)
    if (error instanceof Error) throw syntaxProblem(source, error)
    throw error
  }
}

const isSelect = (token: Token): token is Select => token.type === "plural" || token.type === "select" || token.type === "selectordinal"

const readTokens = (source: string): readonly Token[] => {
  if (hasPrivate.test(source)) return tokensOf(source)
  const icu = hideDotted(source)
  if (source.search(interpolation) < 0) return tokensOf(icu)
  // `other {{name}}` is a branch with one ICU argument. Only text outside selectors can hold an interpolation.
  let tokens: readonly Token[] | undefined
  try {
    tokens = tokensOf(icu)
  } catch (error) {
    if (!(error instanceof MessageProblem)) throw error
  }
  const isText = (offset: number): boolean => {
    const owner = tokens?.findLast(({ ctx }) => ctx.offset <= offset)
    return owner === undefined || !isSelect(owner)
  }
  return tokensOf(hideDotted(hideInterpolations(source, isText)))
}

export const parseMessage = (source: string): ParsedMessage => {
  try {
    return { parts: lowerTokens(readTokens(source), 0) }
  } catch (error) {
    if (!(error instanceof MessageProblem)) throw error
    return { parts: [], problem: error.message, ...(error.incomplete ? { incomplete: true } : {}) }
  }
}
