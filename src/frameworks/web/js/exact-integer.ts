const digit = (ch: string | undefined): number => (ch === undefined ? -1 : "0123456789abcdefghijklmnopqrstuvwxyz".indexOf(ch.toLowerCase()))

const signed = (raw: string): { readonly body: string; readonly sign: bigint } =>
  raw[0] === "-" ? { body: raw.slice(1), sign: -1n } : raw[0] === "+" ? { body: raw.slice(1), sign: 1n } : { body: raw, sign: 1n }

const digits = (raw: string, radix: number, offset = 0): { readonly value: bigint; readonly end: number } => {
  let position = offset
  let value = 0n
  for (; position < raw.length; position++) {
    const n = digit(raw[position])
    if (n < 0 || n >= radix) break
    value = value * BigInt(radix) + BigInt(n)
  }
  return { value, end: position }
}

export const exactIntegerText = (source: string, mode: "Number" | "parseFloat" | "parseInt", radix?: number): bigint | undefined => {
  const raw = source.trim()
  if (raw.length > 1200 || raw.length === 0) return undefined
  const { body, sign } = signed(raw)
  if (mode === "parseInt") {
    let base = radix === undefined ? 0 : radix | 0
    let start = 0
    if ((base === 0 || base === 16) && body.slice(0, 2).toLowerCase() === "0x") {
      start = 2
      base = 16
    }
    if (base === 0) base = 10
    if (base < 2 || base > 36) return undefined
    const read = digits(body, base, start)
    return read.end === start ? undefined : sign * read.value
  }
  if (mode === "Number" && body === raw) {
    const base = { x: 16, b: 2, o: 8 }[body[1]?.toLowerCase() ?? ""]
    if (body[0] === "0" && base !== undefined) {
      const read = digits(body, base, 2)
      return read.end === body.length && read.end > 2 ? read.value : undefined
    }
  }
  const before = digits(body, 10)
  const decimal = body[before.end] === "."
  const after = decimal ? digits(body, 10, before.end + 1) : { value: 0n, end: before.end }
  const places = decimal ? after.end - before.end - 1 : 0
  if (before.end + places === 0) return undefined
  let scale = -places
  let end = after.end
  if (body[end] === "E" || body[end] === "e") {
    const exponent = signed(body.slice(end + 1))
    const literal = digits(exponent.body, 10)
    if (literal.end > 0) {
      const magnitude = Number(literal.value)
      if (magnitude > 1200) return undefined
      scale += Number(exponent.sign) * magnitude
      end = body.length - exponent.body.length + literal.end
    }
  }
  if (mode === "Number" && end !== body.length) return undefined
  const whole = before.value * 10n ** BigInt(places) + after.value
  if (scale >= 0) return sign * whole * 10n ** BigInt(scale)
  const divisor = 10n ** BigInt(-scale)
  return whole % divisor === 0n ? (sign * whole) / divisor : undefined
}
