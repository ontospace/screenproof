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

const digit = (code: number): boolean => code >= 48 && code <= 57
const upper = (code: number): boolean => code >= 65 && code <= 90
const alphanumeric = (code: number): boolean => digit(code) || upper(code) || (code >= 97 && code <= 122)
const word = (code: number): boolean => alphanumeric(code) || code === 95

interface TokenLanguage {
  readonly name: string
  readonly prefix: readonly string[]
  readonly size?: number
  readonly tail?: (code: number) => boolean
  readonly fixed?: boolean
}

const SECRET_LANGUAGES: readonly TokenLanguage[] = [
  { name: "AWS access key", prefix: ["AKIA"], size: 16, fixed: true, tail: (ch) => upper(ch) || digit(ch) },
  { name: "OpenAI-style secret key", prefix: ["sk-"], size: 20, tail: alphanumeric },
  {
    name: "Private key block",
    prefix: ["-----BEGIN PRIVATE KEY-----", "-----BEGIN RSA PRIVATE KEY-----", "-----BEGIN EC PRIVATE KEY-----", "-----BEGIN OPENSSH PRIVATE KEY-----"],
  },
]

const acceptToken = (source: string, offset: number, language: TokenLanguage): boolean => {
  const { tail, size } = language
  if (tail && word(source.charCodeAt(offset - 1))) return false
  for (const prefix of language.prefix) {
    if (!source.startsWith(prefix, offset)) continue
    if (!tail || size === undefined) return true
    let end = offset + prefix.length
    const minimum = end + size
    while (end < minimum && tail(source.charCodeAt(end))) end++
    if (end !== minimum) continue
    if (!language.fixed) while (tail(source.charCodeAt(end))) end++
    if (!word(source.charCodeAt(end))) return true
  }
  return false
}

/** Recognize the configured token languages. Never return their matching text. */
export const findSecretTokens = (source: string): readonly { readonly name: string; readonly offset: number }[] => {
  const seen = new Set<TokenLanguage>()
  const matches: { name: string; offset: number }[] = []
  for (let offset = 0; offset < source.length && seen.size < SECRET_LANGUAGES.length; offset++) {
    for (const language of SECRET_LANGUAGES) {
      if (seen.has(language) || !acceptToken(source, offset, language)) continue
      seen.add(language)
      matches.push({ name: language.name, offset })
    }
  }
  return matches
}
