// Small MessageFormat parser. Selectors carry their submessages so each branch is checked.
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

const word = /[\p{L}\p{N}_.-]+/uy
const selector = /(?:=[+-]?(?:\d+(?:\.\d*)?|\.\d+)|[\p{L}\p{N}_.-]+)/uy
const numeric = /[+-]?(?:\d+(?:\.\d*)?|\.\d+)/y
const printf = /%(?:(\d+)\$)?[-+ 0#]*(?:\d+)?(?:\.\d+)?([sdif])/y
const spaces = /\s*/y
const simpleFormats = new Set(["number", "date", "time", "spellout", "ordinal", "duration"])

interface ParsedMessage {
  readonly parts: readonly MessagePart[]
  readonly problem?: string
}

class MessageParser {
  private offset = 0
  private failure: string | undefined

  constructor(private readonly source: string) {}

  private current(): string {
    return this.source[this.offset] ?? ""
  }

  private scan(pattern: RegExp): RegExpExecArray | undefined {
    pattern.lastIndex = this.offset
    const result = pattern.exec(this.source)
    if (!result) return undefined
    this.offset = pattern.lastIndex
    return result
  }

  private skipSpace(): void {
    this.scan(spaces)
  }

  private consume(text: string): boolean {
    if (!this.source.startsWith(text, this.offset)) return false
    this.offset += text.length
    return true
  }

  private invalid(message: string): undefined {
    this.failure ??= `${message} at UTF-16 offset ${this.offset}`
    return undefined
  }

  private argument(depth: number): MessagePart | undefined {
    const start = this.offset
    this.offset++
    const doubled = this.consume("{")
    this.skipSpace()
    // i18next treats "{{- name}}" as an unescaped interpolation.
    const format = doubled && this.consume("-") ? "unescaped" : "value"
    this.skipSpace()
    const name = this.scan(word)?.[0]
    if (!name) {
      this.offset = start
      return undefined
    }
    this.skipSpace()
    if (this.consume(doubled ? "}}" : "}")) return { kind: "argument", id: name, format }
    if (!this.consume(",")) return this.invalid(`Malformed argument "${name}"`)
    this.skipSpace()
    const explicitFormat = this.scan(word)?.[0]
    if (!explicitFormat) return this.invalid(`Missing format for "${name}"`)
    if (doubled) {
      while (this.current() !== "" && !this.source.startsWith("}}", this.offset)) this.offset++
      if (!this.consume("}}")) return this.invalid(`Unclosed interpolation "${name}"`)
      return { kind: "argument", id: name, format: `${format}:${explicitFormat}` }
    }
    this.skipSpace()
    if (explicitFormat === "plural" || explicitFormat === "selectordinal" || explicitFormat === "select") {
      if (!this.consume(",")) return this.invalid(`Missing alternatives for "${name}"`)
      return this.alternatives(name, explicitFormat, depth)
    }
    if (!simpleFormats.has(explicitFormat)) return this.invalid(`Unsupported format "${explicitFormat}" for "${name}"`)
    if (this.consume(",")) {
      while (this.current() !== "" && this.current() !== "}") {
        if (this.current() === "{") return this.invalid(`Nested format style for "${name}"`)
        this.offset++
      }
    }
    if (!this.consume("}")) return this.invalid(`Unclosed formatted argument "${name}"`)
    return { kind: "argument", id: name, format: explicitFormat }
  }

  private alternatives(id: string, kind: SelectorPart["kind"], depth: number): SelectorPart | undefined {
    this.skipSpace()
    let offset = 0
    if (kind !== "select" && this.consume("offset:")) {
      this.skipSpace()
      const raw = this.scan(numeric)?.[0]
      if (raw === undefined || !Number.isFinite(Number(raw))) return this.invalid(`Invalid plural offset for "${id}"`)
      offset = Number(raw)
    }
    const cases = new Map<string, readonly MessagePart[]>()
    while (this.current() !== "" && !this.failure) {
      this.skipSpace()
      if (this.consume("}")) {
        if (!cases.has("other")) return this.invalid(`Missing "other" branch for "${id}"`)
        return { kind, id, offset, cases }
      }
      const raw = this.scan(selector)?.[0]
      if (!raw) return this.invalid(`Invalid branch for "${id}"`)
      const exact = raw.startsWith("=") && kind !== "select" ? Number(raw.slice(1)) : undefined
      if (exact !== undefined && !Number.isFinite(exact)) return this.invalid(`Invalid exact plural branch "${raw}"`)
      const label = exact === undefined ? raw : `=${exact}`
      if (cases.has(label)) return this.invalid(`Duplicate "${label}" branch for "${id}"`)
      this.skipSpace()
      if (!this.consume("{")) return this.invalid(`Missing message for branch "${label}"`)
      cases.set(label, this.parts(true, depth + 1, kind !== "select"))
      if (!this.consume("}")) return this.invalid(`Unclosed branch "${label}"`)
    }
    return this.invalid(`Unclosed selector "${id}"`)
  }

  private quote(plural: boolean): string {
    this.offset++
    if (this.consume("'")) return "'"
    if (this.current() !== "{" && this.current() !== "}" && !(plural && this.current() === "#")) return "'"
    let text = ""
    while (this.current() !== "") {
      if (this.consume("'")) {
        if (!this.consume("'")) break
        text += "'"
      } else text += this.source[this.offset++]
    }
    return text
  }

  private parts(nested: boolean, depth: number, plural: boolean): MessagePart[] {
    const result: MessagePart[] = []
    let text = ""
    const flush = (): void => {
      if (text !== "") result.push({ kind: "text", text })
      text = ""
    }
    if (depth > 64) {
      this.invalid("Message nesting exceeds 64 levels")
      return result
    }
    while (this.current() !== "" && !this.failure) {
      const char = this.current()
      if (char === "}" && nested) break
      if (char === "{") {
        const part = this.argument(depth)
        if (part) {
          flush()
          result.push(part)
          continue
        }
      }
      if (char === "'") {
        text += this.quote(plural)
        continue
      }
      if (char === "%") {
        if (this.consume("%%")) {
          text += "%"
          continue
        }
        const matched = this.scan(printf)
        if (matched) {
          const position = matched[1] === undefined ? undefined : Number(matched[1])
          if (position !== undefined && (!Number.isSafeInteger(position) || position < 1)) this.invalid("Invalid printf position")
          flush()
          result.push({ kind: "printf", ...(position === undefined ? {} : { index: position }), format: matched[2] === "i" ? "d" : matched[2]! })
          continue
        }
      }
      if (!this.failure) text += this.source[this.offset++]
    }
    flush()
    return result
  }

  parse(): ParsedMessage {
    const parts = this.parts(false, 0, false)
    return this.failure ? { parts, problem: this.failure } : { parts }
  }
}

export const parseMessage = (source: string): ParsedMessage => new MessageParser(source).parse()
