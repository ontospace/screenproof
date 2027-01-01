// Built-in UTF-8 and base64url codec for sp1 replay tokens.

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
// `Uint8Array.fromBase64` is not available in every supported runtime (Node 22, older browsers).
interface NativeBase64 {
  readonly fromBase64?: (text: string, options: { readonly alphabet: "base64url" }) => Uint8Array
}
type NativeBytes = Uint8Array & { readonly toBase64?: (options: { readonly alphabet: "base64url"; readonly omitPadding: true }) => string }

const base64UrlEncode = (bytes: NativeBytes): string => {
  if (bytes.toBase64 !== undefined) return bytes.toBase64({ alphabet: "base64url", omitPadding: true })
  let binary = ""
  // A spread of a large payload exceeds the argument limit.
  for (let i = 0; i < bytes.length; i += 8192) binary += String.fromCharCode(...bytes.subarray(i, i + 8192))
  return btoa(binary).replaceAll("+", "-").replaceAll("/", "_").replaceAll("=", "")
}

const base64UrlDecode = (encoded: string): Uint8Array => {
  // The built-in decoders ignore white space and accept padding. A token has neither.
  const invalid = /[^A-Za-z0-9_-]/.exec(encoded)
  if (encoded.length % 4 === 1) throw new Error("Invalid replay token base64url length.")
  if (invalid !== null) throw new Error(`Invalid character "${invalid[0]}" in replay token.`)
  const native = (Uint8Array as NativeBase64).fromBase64
  if (native !== undefined) return native.call(Uint8Array, encoded, { alphabet: "base64url" })
  return Uint8Array.from(atob(encoded.replaceAll("-", "+").replaceAll("_", "/")), (char) => char.charCodeAt(0))
}

const decodeUtf8 = (bytes: Uint8Array): string => {
  try {
    return new TextDecoder("utf-8", { fatal: true, ignoreBOM: true }).decode(bytes)
  } catch {
    throw new Error("Invalid UTF-8 byte sequence in replay token.")
  }
}

/** Encode a replay payload into a compact, portable `sp1_...` token. */
export const encodeReplayToken = (payload: ReplayPayload): string => {
  const json = JSON.stringify(payload)
  return `${TOKEN_PREFIX}${base64UrlEncode(new TextEncoder().encode(json))}`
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
