import { asciiLower, isAsciiSpace } from "./languages"

export interface Attribute {
  readonly value: string
  readonly offset: number
  readonly unresolvedAt?: number
}

export interface HtmlElement {
  readonly tag: string
  readonly offset: number
  readonly attributes: ReadonlyMap<string, Attribute>
  readonly inHead: boolean
  readonly namespace: "html" | "svg" | "math"
  readonly raw?: { readonly from: number; readonly to: number }
}

export interface HtmlModel {
  readonly elements: readonly HtmlElement[]
  readonly gap?: { readonly offset: number; readonly reason: string }
}

const equalsAscii = (source: string, i: number, lower: string): boolean => {
  for (let j = 0; j < lower.length; j++) if (asciiLower(source.charCodeAt(i + j)) !== lower.charCodeAt(j)) return false
  return true
}
const firstNameChar = (ch: number): boolean => asciiLower(ch) >= 97 && asciiLower(ch) <= 122
const integerDigit = (ch: number, base: number): number => {
  if (ch >= 48 && ch <= 57) return ch - 48
  if (base === 16 && asciiLower(ch) >= 97 && asciiLower(ch) <= 102) return asciiLower(ch) - 87
  return -1
}

const NAMED: ReadonlyMap<string, string> = new Map([
  ["amp", "&"],
  ["AMP", "&"],
  ["apos", "'"],
  ["quot", '"'],
  ["QUOT", '"'],
  ["lt", "<"],
  ["LT", "<"],
  ["gt", ">"],
  ["GT", ">"],
  ["Tab", "\t"],
  ["NewLine", "\n"],
  ["colon", ":"],
  ["semi", ";"],
  ["sol", "/"],
  ["period", "."],
  ["nbsp", "\u00a0"],
])
const LEGACY_NAMED = ["amp", "AMP", "quot", "QUOT", "lt", "LT", "gt", "GT", "nbsp"]

const decodeAttribute = (text: string, offset: number): Attribute => {
  let value = ""
  let unresolvedAt: number | undefined
  for (let i = 0; i < text.length;) {
    if (text.charCodeAt(i) !== 38) {
      const ch = text.charCodeAt(i)
      if (ch === 13 && text.charCodeAt(i + 1) === 10) i++
      value += ch === 13 ? "\n" : ch === 0 ? "\ufffd" : text[i]
      i++
      continue
    }
    if (text.charCodeAt(i + 1) === 35) {
      let from = i + 2
      const base = asciiLower(text.charCodeAt(from)) === 120 ? 16 : 10
      if (base === 16) from++
      let stop = from
      let unit = 0
      while (integerDigit(text.charCodeAt(stop), base) >= 0) {
        unit = unit * base + integerDigit(text.charCodeAt(stop++), base)
      }
      if (stop > from) {
        // The HTML replacements for U+0080–U+009F are also non-ASCII.
        if (unit === 0 || unit > 0x10ffff || (unit >= 0xd800 && unit <= 0xdfff)) unit = 0xfffd
        value += String.fromCodePoint(unit)
        i = stop + Number(text.charCodeAt(stop) === 59)
        continue
      }
    } else if (firstNameChar(text.charCodeAt(i + 1))) {
      let end = i + 1
      while (firstNameChar(text.charCodeAt(end)) || integerDigit(text.charCodeAt(end), 10) >= 0) end++
      const name = text.slice(i + 1, end)
      const semicolon = text.charCodeAt(end) === 59
      if (semicolon) {
        const decoded = NAMED.get(name)
        if (decoded === undefined && unresolvedAt === undefined) unresolvedAt = value.length
        value += decoded ?? text.slice(i, end + 1)
        i = end + 1
        continue
      }
      if (LEGACY_NAMED.includes(name) && text.charCodeAt(end) !== 61) {
        value += NAMED.get(name)
        i = end
        continue
      }
    }
    value += "&"
    i++
  }
  return { value, offset, ...(unresolvedAt === undefined ? {} : { unresolvedAt }) }
}

interface Tag extends Omit<HtmlElement, "inHead" | "namespace" | "raw"> {
  readonly closing: boolean
  readonly selfClosing: boolean
  readonly next: number
}

const nameEnds = (ch: number): boolean => isAsciiSpace(ch) || ch === 47 || ch === 62
const attrNameEnds = (ch: number): boolean => nameEnds(ch) || ch === 61
const skipSpaces = (source: string, i: number): number => {
  while (isAsciiSpace(source.charCodeAt(i))) i++
  return i
}

const parseTag = (source: string, offset: number): Tag | undefined => {
  const closing = source.charCodeAt(offset + 1) === 47
  const name = offset + (closing ? 2 : 1)
  let i = name
  while (i < source.length && !nameEnds(source.charCodeAt(i))) i++
  const tag = source.slice(name, i).toLowerCase()
  const attributes = new Map<string, Attribute>()
  while (i < source.length) {
    i = skipSpaces(source, i)
    const ch = source.charCodeAt(i)
    if (ch === 62 || (ch === 47 && source.charCodeAt(i + 1) === 62)) {
      return { tag, offset, attributes, closing, selfClosing: ch === 47, next: i + (ch === 62 ? 1 : 2) }
    }
    if (i >= source.length) break
    if (ch === 47) {
      i++
      continue
    }
    const start = i++
    while (i < source.length && !attrNameEnds(source.charCodeAt(i))) i++
    const attr = source.slice(start, i).toLowerCase()
    i = skipSpaces(source, i)
    let value = ""
    if (source.charCodeAt(i) === 61) {
      i = skipSpaces(source, i + 1)
      const quote = source.charCodeAt(i)
      if (quote === 34 || quote === 39) {
        const end = source.indexOf(source[i]!, i + 1)
        if (end < 0) return undefined
        value = source.slice(i + 1, end)
        i = end + 1
      } else {
        const from = i
        while (i < source.length && !isAsciiSpace(source.charCodeAt(i)) && source.charCodeAt(i) !== 62) i++
        value = source.slice(from, i)
      }
    }
    // HTML drops later repetitions of an attribute, even when its case differs.
    if (!attributes.has(attr)) attributes.set(attr, decodeAttribute(value, start))
  }
  return undefined
}

const HEAD_TAGS = new Set(["base", "basefont", "bgsound", "link", "meta", "noframes", "noscript", "script", "style", "template", "title"])
const AFTER_HEAD_TAGS = new Set(["base", "basefont", "bgsound", "link", "meta", "noframes", "script", "style", "template"])
const RAW_TAGS = new Set(["iframe", "noembed", "noframes", "noscript", "script", "style", "textarea", "title", "xmp"])

const commentEnd = (source: string, from: number): number => {
  if (source.charCodeAt(from) === 62) return from + 1
  if (source.startsWith("->", from)) return from + 2
  let i = source.indexOf("--", from)
  while (i >= 0) {
    if (source.charCodeAt(i + 2) === 62) return i + 3
    if (source.startsWith("!>", i + 2)) return i + 4
    i = source.indexOf("--", i + 1)
  }
  return source.length
}

const rawEnd = (source: string, start: number, tag: string): { readonly to: number; readonly next: number } => {
  const script = tag === "script"
  let escape: "data" | "escaped" | "double-escaped" = "data"
  for (let i = start; i < source.length; i++) {
    if (script && escape !== "data" && source.startsWith("-->", i)) {
      escape = "data"
      i += 2
      continue
    }
    if (source.charCodeAt(i) !== 60) continue
    if (script && escape === "data" && source.startsWith("<!--", i)) {
      escape = "escaped"
      // Leave the two dashes visible to the escaped dash-dash transition.
      i += 1
      continue
    }
    const endTag = source.charCodeAt(i + 1) === 47 && equalsAscii(source, i + 2, tag) && nameEnds(source.charCodeAt(i + tag.length + 2))
    if (endTag) {
      if (escape !== "double-escaped") return { to: i, next: parseTag(source, i)?.next ?? source.length }
      escape = "escaped"
      i += tag.length + 1
    } else if (script && escape === "escaped" && equalsAscii(source, i + 1, tag) && nameEnds(source.charCodeAt(i + tag.length + 1))) {
      escape = "double-escaped"
      i += tag.length
    }
  }
  return { to: source.length, next: source.length }
}

/** Lower a document token stream to active start tags and effective attributes. */
export const lowerHtml = (source: string): HtmlModel => {
  const elements: HtmlElement[] = []
  const namespaces: { readonly tag: string; readonly namespace: HtmlElement["namespace"] }[] = []
  let templates = 0
  let phase: "before-head" | "head" | "after-head" | "body" = "before-head"
  let i = 0
  while (i < source.length) {
    const current = namespaces.at(-1)?.namespace ?? "html"
    const offset = i
    const ch = source.charCodeAt(i++)
    if (ch !== 60) {
      if (!templates && !isAsciiSpace(ch) && !(ch === 0xfeff && offset === 0)) phase = "body"
      continue
    }
    if (source.startsWith("<!--", offset)) {
      i = commentEnd(source, offset + 4)
      continue
    }
    if (current !== "html" && source.startsWith("<![CDATA[", offset)) {
      const end = source.indexOf("]]>", offset + 9)
      i = end < 0 ? source.length : end + 3
      continue
    }
    if (source.charCodeAt(i) === 33 || source.charCodeAt(i) === 63) {
      const end = source.indexOf(">", i + 1)
      i = end < 0 ? source.length : end + 1
      continue
    }
    const first = source.charCodeAt(i + Number(source.charCodeAt(i) === 47))
    if (!firstNameChar(first)) {
      if (!templates) phase = "body"
      continue
    }
    const token = parseTag(source, offset)
    if (!token) break // EOF in a tag drops that tag.
    const { tag, closing } = token
    i = token.next
    if (closing) {
      if (namespaces.at(-1)?.tag === tag) namespaces.pop()
      if (current === "html" && tag === "template" && templates) templates--
      if (tag === "head" && !templates && phase !== "body") phase = "after-head"
      continue
    }
    if (tag === "frameset" && !templates) return { elements, gap: { offset, reason: "Frameset insertion and its subsequent document context are outside the asset model." } }
    const namespace = tag === "svg" || tag === "math" ? tag : current
    if (namespace !== "html" && tag === "script") return { elements, gap: { offset, reason: "SVG or MathML script handling is outside the HTML script data model." } }
    if (namespace !== "html" && !token.selfClosing) {
      if (tag === "svg" || tag === "math") namespaces.push({ tag, namespace })
      else if (namespace === "svg" && (tag === "foreignobject" || tag === "desc" || tag === "title")) namespaces.push({ tag, namespace: "html" })
    }
    const raw = namespace === "html" && RAW_TAGS.has(tag) ? rawEnd(source, i, tag) : undefined
    if (!templates) {
      if (tag === "head" && phase === "before-head") phase = "head"
      else if (tag !== "html" && tag !== "head" && !HEAD_TAGS.has(tag)) phase = "body"
      else if (phase === "after-head" && HEAD_TAGS.has(tag) && !AFTER_HEAD_TAGS.has(tag)) phase = "body"
      else if (HEAD_TAGS.has(tag) && phase === "before-head") phase = "head"
      elements.push({ ...token, namespace, inHead: namespace === "html" && (phase === "head" || phase === "after-head"), ...(raw ? { raw: { from: i, to: raw.to } } : {}) })
    }
    if (namespace === "html") {
      if (tag === "template") templates++
      else if (tag === "plaintext") break
      else if (raw) i = raw.next
    }
  }
  return { elements }
}
