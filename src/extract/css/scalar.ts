import { compareRat, decimalRational, parseRat, type Rational } from "../../check/layout/rational"

/** Interpret a complete CSS number token as an exact decimal with a bounded exponent. */
export const cssDecimal = (raw: string, shift = 0): Rational | undefined => {
  const parsed = /^([+-]?)(\d*)(?:\.(\d+))?(?:e([+-]?\d+))?$/i.exec(raw)
  if (parsed === null || parsed[0] !== raw || parsed[2]!.length + (parsed[3]?.length ?? 0) === 0 || raw.length > 80) return undefined
  const [, sign, whole, fraction = "", exponent] = parsed
  const exp = Number(exponent ?? 0) - fraction.length + shift
  if (!Number.isSafeInteger(exp) || Math.abs(exp) > 90) return undefined
  const digits = BigInt(`${sign === "-" ? "-" : ""}${whole}${fraction}`)
  return exp >= 0 ? [digits * 10n ** BigInt(exp), 1n] : parseRat(`${digits}/${10n ** BigInt(-exp)}`)
}

/** Convert only when the model number still spells the same CSS decimal. */
export const cssExactNumber = (raw: string, shift = 0, limit = 1e12): number | undefined => {
  const exact = cssDecimal(raw, shift)
  if (exact === undefined) return undefined
  const approximate = Number(exact[0]) / Number(exact[1])
  if (!Number.isFinite(approximate) || Math.abs(approximate) > limit) return undefined
  if (compareRat(decimalRational(approximate), exact) === 0) return approximate
  // Parse the exact decimal in a single rounding step when division introduced a second rounding.
  const [mantissa, exponent] = raw.toLowerCase().split("e")
  const single = Number(`${mantissa}e${Number(exponent ?? 0) + shift}`)
  return Number.isFinite(single) && Math.abs(single) <= limit && compareRat(decimalRational(single), exact) === 0 ? single : undefined
}
