import { asciiLower, isAsciiSpace } from "./languages"

export interface AssetUrl {
  readonly value: string
  readonly offset: number
}

const hexDigit = (ch: number): number => {
  if (ch >= 48 && ch <= 57) return ch - 48
  return asciiLower(ch) >= 97 && asciiLower(ch) <= 102 ? asciiLower(ch) - 87 : -1
}
const isNewline = (ch: number): boolean => ch === 10 || ch === 12 || ch === 13
const afterNewline = (text: string, i: number): number => i + (text.charCodeAt(i) === 13 && text.charCodeAt(i + 1) === 10 ? 2 : 1)

const escape = (text: string, start: number): { readonly value: string; readonly next: number } => {
  let next = start + 1
  let unit = 0
  while (next - start <= 6 && hexDigit(text.charCodeAt(next)) >= 0) unit = unit * 16 + hexDigit(text.charCodeAt(next++))
  if (next === start + 1) return { value: text[next] ?? "\ufffd", next: next + 1 }
  if (isAsciiSpace(text.charCodeAt(next))) next = afterNewline(text, next)
  if (unit === 0 || unit > 0x10ffff || (unit >= 0xd800 && unit <= 0xdfff)) unit = 0xfffd
  return { value: String.fromCodePoint(unit), next }
}

const nameChar = (ch: number): boolean => {
  const lower = asciiLower(ch)
  return (lower >= 97 && lower <= 122) || (ch >= 48 && ch <= 57) || ch === 45 || ch === 95 || ch >= 128
}

const ws = (text: string, i: number): number => {
  while (isAsciiSpace(text.charCodeAt(i))) i++
  return i
}

const ident = (text: string, start: number): { readonly value: string; readonly next: number } => {
  let next = start
  let value = ""
  while (next < text.length) {
    const ch = text.charCodeAt(next)
    if (nameChar(ch)) value += text[next++]
    else if (ch === 92 && !isNewline(text.charCodeAt(next + 1))) {
      const entry = escape(text, next)
      next = entry.next
      value += entry.value
    } else break
  }
  return { value, next }
}

const string = (text: string, start: number): { readonly value: string; readonly next: number; readonly valid: boolean } => {
  const quote = text.charCodeAt(start)
  let value = ""
  let next = start + 1
  while (next < text.length) {
    const ch = text.charCodeAt(next)
    if (ch === quote) return { value, next: next + 1, valid: true }
    if (isNewline(ch)) return { value, next: afterNewline(text, next), valid: false }
    if (ch === 92) {
      if (isNewline(text.charCodeAt(next + 1))) next = afterNewline(text, next + 1)
      else {
        const entry = escape(text, next)
        value += entry.value
        next = entry.next
      }
    } else value += text[next++]
  }
  return { value, next, valid: false }
}

const consumeUrl = (text: string, start: number): { readonly value?: string; readonly next: number } => {
  const first = ws(text, start)
  if (text[first] === '"' || text[first] === "'") {
    const marked = string(text, first)
    const after = ws(text, marked.next)
    if (marked.valid && text[after] === ")") return { value: marked.value, next: after + 1 }
    return { next: after }
  }
  let i = first
  let value = ""
  while (i < text.length) {
    const ch = text.charCodeAt(i)
    if (ch === 41) return { value, next: i + 1 }
    if (isAsciiSpace(ch)) {
      const end = ws(text, i + 1)
      if (text[end] === ")" || end === text.length) return { value, next: Math.min(end + 1, text.length) }
      break
    }
    if (ch === 34 || ch === 39 || ch === 40 || ch <= 8 || (ch >= 14 && ch <= 31) || ch === 127) break
    if (ch === 92) {
      if (isNewline(text.charCodeAt(i + 1))) break
      const item = escape(text, i)
      value += item.value
      i = item.next
    } else value += text[i++]
  }
  if (i === text.length) return { value, next: i }
  // A bad-url token consumes its remaining input up to the next unescaped `)`.
  while (i < text.length && text[i] !== ")") i = text[i] === "\\" && !isNewline(text.charCodeAt(i + 1)) ? escape(text, i).next : i + 1
  return { next: Math.min(i + 1, text.length) }
}

/** Tokenize CSS url() and @import string operands, including CSS escapes. */
export const cssUrls = (text: string): readonly AssetUrl[] => {
  const urls: AssetUrl[] = []
  let importing = false
  let i = 0
  while (i < text.length) {
    i = ws(text, i)
    if (text.startsWith("/*", i)) {
      const end = text.indexOf("*/", i + 2)
      i = end < 0 ? text.length : end + 2
      continue
    }
    const offset = i
    if (text[i] === '"' || text[i] === "'") {
      const entry = string(text, i)
      if (importing && entry.valid) urls.push({ offset, value: entry.value })
      i = entry.next
      importing = false
      continue
    }
    const prefix = text[i] === "@" || text[i] === "#" ? text[i++] : undefined
    const name = ident(text, i)
    if (name.next > i) {
      i = name.next
      if (prefix === undefined && name.value.toLowerCase() === "url" && text[i] === "(") {
        const url = consumeUrl(text, i + 1)
        if (url.value !== undefined) urls.push({ offset, value: url.value })
        i = url.next
      }
      importing = prefix === "@" && name.value.toLowerCase() === "import"
    } else {
      i = Math.max(offset + 1, i)
      importing = false
    }
  }
  return urls
}
