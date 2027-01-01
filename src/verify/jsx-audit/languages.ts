import { encode, literal } from "../hydration/terms"

const LOWER_SHIFT = 0x20
const JS_SCHEME = "javascript:"

export const asciiLower = (ch: number): number => (ch >= 65 && ch <= 90 ? ch + LOWER_SHIFT : ch)
export const isAsciiSpace = (ch: number): boolean => ch === 9 || ch === 10 || ch === 12 || ch === 13 || ch === 32
const ignoredUrlChar = (ch: number): boolean => ch === 9 || ch === 10 || ch === 13

/** Scheme-entry DFA for the URL parser's C0 trimming, tab/newline removal and ASCII case folding. */
export const javascriptSchemePrefix = (value: string): "accept" | "reject" | "prefix" => {
  let offset = 0
  while (value.charCodeAt(offset) <= 0x20) offset++
  for (let state = 0; state < JS_SCHEME.length; state++) {
    while (ignoredUrlChar(value.charCodeAt(offset))) offset++
    if (offset >= value.length) return "prefix"
    if (asciiLower(value.charCodeAt(offset++)) !== JS_SCHEME.charCodeAt(state)) return "reject"
  }
  return "accept"
}

export const hasJavascriptScheme = (value: string): boolean => javascriptSchemePrefix(value) === "accept"

const smtStr = (value: string): string => encode(literal(value))
const smtCharacter = (ch: string): string => `(str.to_re ${smtStr(ch)})`
export const SMT_UTF16 = `(re.* (re.range ${smtStr("\u0000")} ${smtStr("\uffff")}))`

/** The same accepted language as the DFA, over JavaScript UTF-16 code units. */
export const javascriptSchemeRegex = (): string => {
  const leading = `(re.* (re.range ${smtStr("\u0000")} " "))`
  const ignored = `(re.* (re.union ${["\t", "\n", "\r"].map(smtCharacter).join(" ")}))`
  const scheme = Array.from(JS_SCHEME, (ch) => (ch === ":" ? smtCharacter(ch) : `(re.union ${smtCharacter(ch)} ${smtCharacter(ch.toUpperCase())})`))
  return `(re.++ ${leading} ${scheme.join(` ${ignored} `)} ${SMT_UTF16})`
}

const SECRET_LANGUAGES: readonly { readonly name: string; readonly pattern: RegExp }[] = [
  { name: "AWS access key", pattern: /\bAKIA[A-Z0-9]{16}\b/ },
  { name: "OpenAI-style secret key", pattern: /\bsk-[A-Za-z0-9]{20,}\b/ },
  { name: "Private key block", pattern: /-----BEGIN (?:(?:RSA|EC|OPENSSH) )?PRIVATE KEY-----/ },
]

/** Find the first token of each configured language, in source order. Never return the matching text. */
export const findSecretTokens = (source: string): readonly { readonly name: string; readonly offset: number }[] =>
  SECRET_LANGUAGES.flatMap(({ name, pattern }) => {
    const offset = source.search(pattern)
    return offset < 0 ? [] : [{ name, offset }]
  }).sort((a, b) => a.offset - b.offset)
