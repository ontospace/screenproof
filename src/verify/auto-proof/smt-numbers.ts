// SMT-LIB2 numeric literal formatting (never scientific notation) and 32-bit shift encodings.

/** Expand a finite JavaScript number string (including scientific notation) to plain decimal without `e+`/`e-`. */
const expandDecimalString = (raw: string): string | undefined => {
  const m = /^(-?)(\d+)(?:\.(\d+))?[eE]([+-]?\d+)$/.exec(raw)
  if (m === null) return /^-?\d+(?:\.\d+)?$/.test(raw) ? raw : undefined
  const sign = m[1] ?? ""
  const intPart = m[2] ?? "0"
  const fracPart = m[3] ?? ""
  const exp = Number(m[4])
  if (!Number.isInteger(exp) || Math.abs(exp) > 400) return undefined
  const digits = intPart + fracPart
  const dotPos = intPart.length + exp
  if (dotPos >= digits.length) {
    const out = digits + "0".repeat(dotPos - digits.length)
    return sign + (out.replace(/^0+(?=\d)/, "") || "0")
  }
  if (dotPos <= 0) {
    const out = `0.${"0".repeat(-dotPos)}${digits}`.replace(/0+$/, "").replace(/\.$/, "")
    return out === "0" ? "0" : sign + out
  }
  const left = digits.slice(0, dotPos).replace(/^0+(?=\d)/, "") || "0"
  const right = digits.slice(dotPos).replace(/0+$/, "")
  return right.length > 0 ? `${sign}${left}.${right}` : `${sign}${left}`
}

/** Format a finite integer as a valid SMT-LIB2 Int literal without scientific notation. */
export const formatIntLit = (n: number): string | undefined => {
  if (!Number.isFinite(n) || !Number.isInteger(n)) return undefined
  if (n === 0) return "0"
  // BigInt prints the exact integer value of the double in plain decimal, so 1e300 never becomes "1e+300".
  const absDec = BigInt(Math.abs(n)).toString()
  return n < 0 ? `(- ${absDec})` : absDec
}

/** Format a finite number as a valid SMT-LIB2 Real literal without scientific notation. */
export const formatRealLit = (n: number): string | undefined => {
  if (!Number.isFinite(n)) return undefined
  if (Object.is(n, -0) || n === 0) return "0.0"
  const absDec = expandDecimalString(String(Math.abs(n)))
  if (absDec === undefined) return undefined
  const realStr = absDec.includes(".") ? absDec : `${absDec}.0`
  return n < 0 ? `(- ${realStr})` : realStr
}

/** Extract constant integer shift encoding for `>>` (signed32) and `>>>` (unsigned32). */
export const encodeBitShiftSmt = (nSmt: string, shift: number, unsigned: boolean, bounds?: { readonly min?: number; readonly max?: number }): string => {
  const denom = formatIntLit(2 ** shift) ?? String(2 ** shift)
  if (unsigned) {
    const provenUint32 = bounds?.min !== undefined && bounds.min >= 0 && bounds.max !== undefined && bounds.max <= 0xffffffff
    const u32 = provenUint32 ? nSmt : `(mod ${nSmt} 4294967296)`
    return `(div ${u32} ${denom})`
  }
  const provenSigned32 = bounds?.min !== undefined && bounds.min >= -2147483648 && bounds.max !== undefined && bounds.max <= 2147483647
  const i32 = provenSigned32 ? nSmt : `(- (mod (+ ${nSmt} 2147483648) 4294967296) 2147483648)`
  return `(div ${i32} ${denom})`
}
