import type { DocumentElement } from "../document"
import { LayoutUnsupported, minus, plus, scale, sum, zero, type Dimension } from "./geometry"
import type { ElementStyles, TextStyle } from "./styles"

export interface TextInput {
  readonly kind: "text"
  readonly node: DocumentElement
  readonly value: string
}

export interface BreakInput {
  readonly kind: "hard-break" | "soft-break"
}

export interface AtomInput<T> {
  readonly kind: "atom"
  readonly node: DocumentElement
  readonly width: Dimension
  readonly height: Dimension
  readonly baseline: Dimension
  readonly value: T
}

export type InlineInput<T> = TextInput | BreakInput | AtomInput<T>
export type InlinePiece<T> = { readonly kind: "text"; readonly node: DocumentElement; readonly value: string; readonly width: Dimension } | AtomInput<T>

type Gap = { readonly width: Dimension; readonly breaks: boolean }
interface Item<T> {
  readonly parts: readonly InlinePiece<T>[]
  readonly before?: Gap
  readonly looseWrap?: boolean
  readonly intrinsicWrap?: boolean
}

type Segment<T> = Item<T> | { readonly hardBreak: true }

interface PlacedPiece<T> {
  readonly part: InlinePiece<T>
  readonly x: Dimension
  readonly y: Dimension
  readonly height: Dimension
  readonly line: number
}

export interface InlineGeometry<T> {
  readonly pieces: readonly PlacedPiece<T>[]
  readonly lines: readonly { readonly top: Dimension; readonly bottom: Dimension }[]
  readonly height: Dimension
  readonly lastBaseline: Dimension
}

const nbsp = "\u00a0"
const namedEntities: Readonly<Record<string, string>> = { amp: "&", lt: "<", gt: ">", quot: '"', apos: "'", nbsp, euro: "€", pound: "£", cent: "¢", yen: "¥" }
const digits = "0123456789abcdef"
const asciiLetter = (char: string): boolean => (char >= "a" && char <= "z") || (char >= "A" && char <= "Z")
const space = (char: string): boolean => char === " " || char === "\t" || char === "\n" || char === "\f" || char === "\r"

const decode = (node: DocumentElement, raw: string): string => {
  let output = ""
  for (let i = 0; i < raw.length; i += 1) {
    const char = raw[i]!
    if (char === "\r") {
      output += "\n"
      if (raw[i + 1] === "\n") i += 1
    } else if (char === "\0") {
      throw new LayoutUnsupported(node, "An HTML null character needs tokenizer error recovery.")
    } else if (char !== "&" || (raw[i + 1] !== "#" && !asciiLetter(raw[i + 1] ?? ""))) output += char
    else {
      const end = raw.indexOf(";", i + 1)
      if (end < 0 || end - i > 32) throw new LayoutUnsupported(node, "An HTML character reference needs entity decoding.")
      const ref = raw.slice(i + 1, end)
      let resolved = Object.hasOwn(namedEntities, ref) ? namedEntities[ref] : undefined
      if (ref.startsWith("#")) {
        const hex = ref[1]?.toLowerCase() === "x"
        const body = ref.slice(hex ? 2 : 1)
        const radix = hex ? 16 : 10
        if (body.length > 0 && body.length < 9 && [...body.toLowerCase()].every((digit) => digits.indexOf(digit) >= 0 && digits.indexOf(digit) < radix)) {
          const codePoint = Number.parseInt(body, radix)
          if (codePoint > 0 && codePoint <= 0x10ffff && !(codePoint >= 0x80 && codePoint <= 0x9f) && !(codePoint >= 0xd800 && codePoint <= 0xdfff))
            resolved = String.fromCodePoint(codePoint)
        }
      }
      if (resolved === undefined) throw new LayoutUnsupported(node, `HTML reference '&${ref};' needs the complete named-entity or compatibility mapping.`)
      output += resolved
      i = end
    }
  }
  return output
}

export class TextGeometry {
  readonly #growth = new Map<Dimension, Dimension>()
  constructor(
    readonly styles: ElementStyles,
    readonly expansionFactor: number,
    readonly textIsDecoded = false
  ) {}

  private expanded(advance: Dimension): Dimension {
    if (this.expansionFactor === 1 || (advance.kind === "const" && advance.value === 0)) return advance
    const prior = this.#growth.get(advance)
    if (prior !== undefined) return prior
    const next = this.styles.g.expand(advance, this.expansionFactor)
    this.#growth.set(advance, next)
    return next
  }

  private measure(node: DocumentElement, value: string, text: TextStyle): Dimension {
    if (this.styles.g.lessThan(text.letterSpacing, zero) || this.styles.g.lessThan(text.wordSpacing, zero))
      throw new LayoutUnsupported(node, "Negative text spacing requires per-glyph overlap and ink placement.")
    const count = [...value].length
    const asciiMono = text.monospace && [...value].every((char) => (char >= " " && char <= "~") || char === nbsp)
    const advances = text.authoredFont === undefined ? undefined : [...value].map((char) => this.styles.glyphAdvance(text, char))
    const glyph = !text.hasFontSize
      ? zero
      : asciiMono
        ? scale(count, this.expanded(text.zeroAdvance))
        : advances?.every((advance) => advance !== undefined) === true
          ? sum(advances.map((advance) => this.expanded(advance)))
          : this.expanded(this.styles.metric(node, text.fontKey, "run:" + value, false))
    const spaced = plus(glyph, scale(count, text.letterSpacing))
    const spaces = [...value].filter((char) => char === " " || char === nbsp).length
    return plus(spaced, scale(spaces, text.wordSpacing))
  }

  segments<T>(inputs: readonly InlineInput<T>[], container: DocumentElement): readonly Segment<T>[] {
    const out: Segment<T>[] = []
    let parts: InlinePiece<T>[] = []
    let before: Gap | undefined
    let looseWrap = false
    let intrinsicWrap = false
    const flush = (): void => {
      if (parts.length === 0) return
      out.push({ parts, ...(before === undefined ? {} : { before }), ...(looseWrap ? { looseWrap } : {}), ...(intrinsicWrap ? { intrinsicWrap } : {}) })
      parts = []
      before = undefined
      looseWrap = false
      intrinsicWrap = false
    }
    const gap = (breaks: boolean, width = zero): void => {
      flush()
      before = { width, breaks }
    }

    for (const input of inputs) {
      if (input.kind === "hard-break") {
        flush()
        before = undefined
        out.push({ hardBreak: true })
        continue
      }
      if (input.kind === "soft-break") {
        gap(true)
        continue
      }
      if (input.kind === "atom") {
        const whiteSpace = this.styles.text(container).whiteSpace
        const wraps = whiteSpace !== "pre" && whiteSpace !== "nowrap"
        if (wraps && parts.length > 0) gap(true)
        parts.push(input)
        if (wraps) gap(true)
        continue
      }
      if (input.kind !== "text") continue
      const { node } = input
      const text = this.styles.text(node)
      const value = this.textIsDecoded ? input.value.replaceAll("\r\n", "\n").replaceAll("\r", "\n") : decode(node, input.value)
      if (value.length === 0) continue
      const multiline = text.whiteSpace !== "nowrap" && text.whiteSpace !== "pre"
      const preserve = text.whiteSpace === "pre" || text.whiteSpace === "pre-wrap" || text.whiteSpace === "break-spaces"
      const explicitBreak = preserve || text.whiteSpace === "pre-line"
      if (text.whiteSpace === "pre-wrap") throw new LayoutUnsupported(node, "pre-wrap hangs end-of-line spaces, which needs a hanging advance model.")
      const wordBreak = text.wordBreak
      const breakAll = multiline && wordBreak === "break-all"
      const loose = multiline && (text.breakWords !== "normal" || wordBreak === "break-word")
      const fitsIntrinsic = multiline && (text.breakWords === "anywhere" || wordBreak === "break-word")
      if (text.hyphens === "auto") throw new LayoutUnsupported(node, "Automatic hyphenation needs a language dictionary and shaping data.")
      for (const property of ["text-wrap", "text-wrap-style", "unicode-bidi"]) {
        const selected = this.styles.slot(node, property)
        if (selected !== undefined && !["normal", "wrap", "nowrap", "auto", "initial", "unset"].includes(selected.map((token) => token.value).join("")))
          throw new LayoutUnsupported(node, `CSS '${property}' needs a different line breaking or bidi algorithm.`)
      }
      if (!preserve && value.trim().length === 0 && ![...value].some((char) => !space(char))) {
        if (value.includes("\n") && explicitBreak) {
          flush()
          before = undefined
          for (const char of value) if (char === "\n") out.push({ hardBreak: true })
        } else if (before === undefined) gap(multiline, this.measure(node, " ", text))
        continue
      }
      if (text.transform !== "none" && [...value].some((char) => char.charCodeAt(0) > 127))
        throw new LayoutUnsupported(node, "Locale-sensitive case conversion needs the rendered shaping result.")
      const transformed = text.transform === "uppercase" ? value.toUpperCase() : text.transform === "lowercase" ? value.toLowerCase() : value
      let run = ""
      const append = (raw: string): void => {
        if (raw.length === 0) return
        if (parts.length > 0 && (looseWrap !== loose || intrinsicWrap !== fitsIntrinsic))
          throw new LayoutUnsupported(node, "Mixed emergency line-breaking modes within one text run need fragment-level break positions.")
        parts.push({ kind: "text", node, value: raw, width: this.measure(node, raw, text) })
        looseWrap ||= loose
        intrinsicWrap ||= fitsIntrinsic
      }
      for (const [index, char] of [...transformed].entries()) {
        if (space(char)) {
          append(run)
          run = ""
          if (char === "\n" && explicitBreak) {
            flush()
            before = undefined
            out.push({ hardBreak: true })
          } else if (preserve) {
            if (char === "\t") throw new LayoutUnsupported(node, "A preserved tab needs a tab-stop position model.")
            append(" ")
            if (text.whiteSpace === "break-spaces") gap(true)
          } else if (before === undefined || parts.length > 0) gap(multiline, this.measure(node, " ", text))
          continue
        }
        const ascii = char >= "!" && char <= "~"
        const currency = ["€", "£", "¢", "¥"].includes(char)
        if (multiline && !ascii && char !== nbsp && !currency) throw new LayoutUnsupported(node, "This text needs Unicode line-breaking and shaping evidence.")
        if (breakAll && ((!text.monospace && this.styles.glyphAdvance(text, char) === undefined) || (!ascii && char !== nbsp)))
          throw new LayoutUnsupported(node, "Character-by-character line breaking needs resolved glyph advances.")
        if (breakAll && char !== nbsp) {
          append(char)
          gap(true)
        } else {
          run += char
          if (multiline && char === "-" && asciiLetter(transformed[index - 1] ?? "") && asciiLetter(transformed[index + 1] ?? "")) {
            append(run)
            run = ""
            gap(true)
          }
        }
      }
      append(run)
    }
    flush()
    return out
  }

  intrinsic<T>(segments: readonly Segment<T>[]): { readonly min: Dimension; readonly max: Dimension } {
    const g = this.styles.g
    let min = zero
    let max = zero
    let line = zero
    let unbroken = zero
    let lineHasContent = false
    for (const item of segments) {
      if ("hardBreak" in item) {
        max = g.max(line, max)
        min = g.max(unbroken, min)
        line = zero
        unbroken = zero
        lineHasContent = false
        continue
      }
      const itemWidth = sum(item.parts.map(({ width }) => width))
      const gap = lineHasContent ? (item.before?.width ?? zero) : zero
      if (item.before?.breaks === true) {
        min = g.max(unbroken, min)
        unbroken = zero
      } else unbroken = plus(unbroken, gap)
      if (item.intrinsicWrap === true) {
        min = g.max(min, unbroken)
        for (const part of this.split(item)) min = g.max(min, part.width)
        unbroken = zero
      } else unbroken = plus(unbroken, itemWidth)
      line = plus(plus(line, gap), itemWidth)
      lineHasContent = true
    }
    return { min: g.max(unbroken, min), max: g.max(line, max) }
  }

  private split<T>(item: Item<T>): readonly InlinePiece<T>[] {
    const pieces: InlinePiece<T>[] = []
    for (const part of item.parts) {
      if (part.kind === "atom") {
        pieces.push(part)
        continue
      }
      const text = this.styles.text(part.node)
      if (!text.monospace && text.authoredFont === undefined) throw new LayoutUnsupported(part.node, "Emergency word wrapping needs resolved character advances.")
      for (const char of part.value) {
        if (char === nbsp || char.charCodeAt(0) > 127) throw new LayoutUnsupported(part.node, "An emergency line break needs Unicode or font metrics.")
        pieces.push({ ...part, value: char, width: this.measure(part.node, char, text) })
      }
    }
    return pieces
  }

  layout<T>(node: DocumentElement, segments: readonly Segment<T>[], available: Dimension, vertical: boolean, firstLine: boolean): InlineGeometry<T> {
    const style = this.styles.text(node)
    const g = this.styles.g
    const placed: PlacedPiece<T>[] = []
    const lines: { top: Dimension; bottom: Dimension }[] = []
    let row: { part: InlinePiece<T>; x: Dimension }[] = []
    let used = zero
    let y = zero
    let lastBaseline = zero
    const indent = firstLine ? this.styles.indent(node, available) : zero
    const room = (): Dimension => (lines.length === 0 ? minus(available, indent) : available)
    const strut = (text: TextStyle, owner: DocumentElement): Dimension =>
      vertical ? plus(scale(0.5, text.lineHeight), this.styles.metric(owner, text.fontKey, "baseline-from-line-center", "unbounded")) : zero

    const finish = (force: boolean): void => {
      if (row.length === 0 && !force) return
      let top = strut(style, node)
      let bottom = vertical ? minus(style.lineHeight, top) : zero
      const heights = row.map(({ part }) => {
        if (!vertical) return { height: zero, baseline: zero }
        if (part.kind === "atom") return { height: part.height, baseline: part.baseline }
        const text = this.styles.text(part.node)
        return { height: text.lineHeight, baseline: strut(text, part.node) }
      })
      for (const { height, baseline } of heights) {
        top = g.max(top, baseline)
        bottom = g.max(bottom, minus(height, baseline))
      }
      const align = style.align === "start" ? (style.direction === "ltr" ? "left" : "right") : style.align === "end" ? (style.direction === "ltr" ? "right" : "left") : style.align
      const spaceLeft = minus(room(), used)
      const left = lines.length === 0 && style.direction === "ltr" ? indent : zero
      const origin = plus(left, align === "left" ? zero : align === "center" ? scale(0.5, spaceLeft) : spaceLeft)
      for (const [{ part, x }, { height, baseline }] of row.map((part, index) => [part, heights[index]!] as const))
        placed.push({ part, x: plus(x, origin), y: plus(y, minus(top, baseline)), height, line: lines.length })
      lastBaseline = plus(y, top)
      lines.push({ top: y, bottom: plus(plus(y, top), bottom) })
      y = plus(plus(y, top), bottom)
      used = zero
      row = []
    }
    const append = (part: InlinePiece<T>): void => {
      row.push({ part, x: used })
      used = plus(used, part.width)
    }
    for (const item of segments) {
      g.spend()
      if ("hardBreak" in item) {
        finish(true)
        continue
      }
      const width = sum(item.parts.map((part) => part.width))
      const before = (): Dimension => (row.length !== 0 ? (item.before?.width ?? zero) : zero)
      if (item.before?.breaks === true && row.length !== 0 && g.lessThan(room(), plus(plus(used, before()), width))) finish(false)
      used = plus(used, before())
      if (item.looseWrap === true && g.lessThan(room(), plus(used, width))) {
        for (const part of this.split(item)) {
          if (row.length !== 0 && g.lessThan(room(), plus(used, part.width))) finish(false)
          append(part)
        }
      } else for (const part of item.parts) append(part)
    }
    finish(false)
    return { pieces: placed, lines, height: y, lastBaseline }
  }
}

export const textControlValue = (node: DocumentElement): string | undefined => {
  if (node.tag !== "input") return undefined
  const type = node.attributes.get("type")?.toLowerCase()
  if (type === "button" || type === "reset" || type === "submit") return node.attributes.get("value") ?? (type === "submit" ? "Submit" : type === "reset" ? "Reset" : "")
  return undefined
}
