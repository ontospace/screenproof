// lemmascript-exempt(test-harness): Zero-dep UTF-8 and base64url codec for sp1 replay tokens.

/** Versioned replay payload encoded into compact `sp1_...` tokens. */
export interface ReplayPayload {
  readonly v: 1
  readonly kind: "fuzz" | "race"
  readonly seed: number
  readonly runs?: number
  readonly maxSteps?: number
  readonly runIndex?: number
  readonly messages?: readonly unknown[]
  readonly trace?: readonly unknown[]
  readonly meta?: Readonly<Record<string, unknown>>
}

const TOKEN_PREFIX = "sp1_"
const B64_ALPHABET = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_"

const encodeUtf8 = (input: string): Uint8Array => {
  const bytes: number[] = []
  for (let i = 0; i < input.length; i++) {
    let code = input.charCodeAt(i)
    if (code >= 0xd800 && code <= 0xdbff && i + 1 < input.length) {
      const low = input.charCodeAt(i + 1)
      if (low >= 0xdc00 && low <= 0xdfff) {
        code = 0x10000 + ((code - 0xd800) << 10) + (low - 0xdc00)
        i += 1
      }
    }
    if (code <= 0x7f) {
      bytes.push(code)
    } else if (code <= 0x7ff) {
      bytes.push(0xc0 | (code >> 6), 0x80 | (code & 0x3f))
    } else if (code <= 0xffff) {
      bytes.push(0xe0 | (code >> 12), 0x80 | ((code >> 6) & 0x3f), 0x80 | (code & 0x3f))
    } else {
      bytes.push(
        0xf0 | (code >> 18),
        0x80 | ((code >> 12) & 0x3f),
        0x80 | ((code >> 6) & 0x3f),
        0x80 | (code & 0x3f)
      )
    }
  }
  return new Uint8Array(bytes)
}

const decodeUtf8 = (bytes: Uint8Array): string => {
  let out = ""
  let i = 0
  while (i < bytes.length) {
    const b0 = bytes[i] ?? 0
    if (b0 < 0x80) {
      out += String.fromCharCode(b0)
      i += 1
    } else if ((b0 & 0xe0) === 0xc0 && i + 1 < bytes.length) {
      const b1 = bytes[i + 1] ?? 0
      out += String.fromCharCode(((b0 & 0x1f) << 6) | (b1 & 0x3f))
      i += 2
    } else if ((b0 & 0xf0) === 0xe0 && i + 2 < bytes.length) {
      const b1 = bytes[i + 1] ?? 0
      const b2 = bytes[i + 2] ?? 0
      out += String.fromCharCode(((b0 & 0x0f) << 12) | ((b1 & 0x3f) << 6) | (b2 & 0x3f))
      i += 3
    } else if ((b0 & 0xf8) === 0xf0 && i + 3 < bytes.length) {
      const b1 = bytes[i + 1] ?? 0
      const b2 = bytes[i + 2] ?? 0
      const b3 = bytes[i + 3] ?? 0
      const cp = ((b0 & 0x07) << 18) | ((b1 & 0x3f) << 12) | ((b2 & 0x3f) << 6) | (b3 & 0x3f)
      const adj = cp - 0x10000
      out += String.fromCharCode(0xd800 + (adj >> 10), 0xdc00 + (adj & 0x3ff))
      i += 4
    } else {
      throw new Error("Invalid UTF-8 byte sequence in replay token.")
    }
  }
  return out
}

const base64UrlEncode = (bytes: Uint8Array): string => {
  let out = ""
  for (let i = 0; i < bytes.length; i += 3) {
    const a = bytes[i] ?? 0
    const b = i + 1 < bytes.length ? (bytes[i + 1] ?? 0) : 0
    const c = i + 2 < bytes.length ? (bytes[i + 2] ?? 0) : 0
    const triplet = (a << 16) | (b << 8) | c
    out += B64_ALPHABET[(triplet >> 18) & 63] ?? ""
    out += B64_ALPHABET[(triplet >> 12) & 63] ?? ""
    if (i + 1 < bytes.length) out += B64_ALPHABET[(triplet >> 6) & 63] ?? ""
    if (i + 2 < bytes.length) out += B64_ALPHABET[triplet & 63] ?? ""
  }
  return out
}

const base64UrlDecode = (encoded: string): Uint8Array => {
  if (encoded.length === 0) return new Uint8Array(0)
  if (encoded.length % 4 === 1) throw new Error("Invalid replay token base64url length.")
  const bytes: number[] = []
  let buffer = 0
  let bits = 0
  for (let i = 0; i < encoded.length; i++) {
    const ch = encoded[i] ?? ""
    const val = B64_ALPHABET.indexOf(ch)
    if (val < 0) throw new Error(`Invalid character "${ch}" in replay token.`)
    buffer = (buffer << 6) | val
    bits += 6
    if (bits >= 8) {
      bits -= 8
      bytes.push((buffer >> bits) & 0xff)
    }
  }
  return new Uint8Array(bytes)
}

/** Encode a replay payload into a compact, portable `sp1_...` token. */
export const encodeReplayToken = (payload: ReplayPayload): string => {
  const json = JSON.stringify(payload)
  return `${TOKEN_PREFIX}${base64UrlEncode(encodeUtf8(json))}`
}

/** Decode and validate a `sp1_...` replay token. */
export const decodeReplayToken = (token: string): ReplayPayload => {
  if (!token.startsWith(TOKEN_PREFIX)) {
    throw new Error(`Invalid replay token: expected prefix "${TOKEN_PREFIX}".`)
  }
  const body = token.slice(TOKEN_PREFIX.length)
  const decoded = decodeUtf8(base64UrlDecode(body))
  const parsed: unknown = JSON.parse(decoded)
  if (typeof parsed !== "object" || parsed === null || Array.isArray(parsed)) {
    throw new Error("Invalid replay token: payload must be an object.")
  }
  const rec = parsed as Record<string, unknown>
  if (rec["v"] !== 1) throw new Error("Invalid replay token: unsupported version.")
  if (rec["kind"] !== "fuzz" && rec["kind"] !== "race") {
    throw new Error("Invalid replay token: unknown kind.")
  }
  if (typeof rec["seed"] !== "number" || !Number.isFinite(rec["seed"])) {
    throw new Error("Invalid replay token: missing numeric seed.")
  }
  return parsed as ReplayPayload
}
