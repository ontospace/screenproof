// Exact real arithmetic for the decimal numbers in declarative layout models.
export type Rational = readonly [numerator: bigint, denominator: bigint]

export const ZERO: Rational = [0n, 1n]
export const ONE: Rational = [1n, 1n]
export const TWO: Rational = [2n, 1n]

const abs = (value: bigint): bigint => (value < 0n ? -value : value)

const gcd = (left: bigint, right: bigint): bigint => {
  let divisor = abs(left)
  let remainder = abs(right)
  while (remainder !== 0n) {
    const next = divisor % remainder
    divisor = remainder
    remainder = next
  }
  return divisor
}

const fraction = (numerator: bigint, denominator: bigint): Rational => {
  if (denominator === 0n) throw new RangeError("Zero rational denominator")
  if (numerator === 0n) return ZERO
  if (denominator < 0n) return fraction(-numerator, -denominator)
  const common = gcd(numerator, denominator)
  return [numerator / common, denominator / common]
}

/** A number on the model boundary denotes its round-tripping decimal spelling. */
export const decimalRational = (value: number): Rational => {
  if (!Number.isFinite(value)) throw new RangeError(`Non-finite number ${String(value)}`)
  const [mantissa, exponent] = String(value).split("e")
  const [integral, fractional = ""] = mantissa!.split(".")
  const digits = BigInt(integral + fractional)
  const shift = Number(exponent ?? 0) - fractional.length
  return shift < 0 ? fraction(digits, 10n ** BigInt(-shift)) : [digits * 10n ** BigInt(shift), 1n]
}

export const addRat = ([n, d]: Rational, [m, e]: Rational): Rational => {
  if (n === 0n) return [m, e]
  if (m === 0n) return [n, d]
  return fraction(n * e + m * d, d * e)
}

export const negateRat = ([n, d]: Rational): Rational => [-n, d]
export const subRat = (a: Rational, b: Rational): Rational => addRat(a, negateRat(b))

export const mulRat = ([n, d]: Rational, [m, e]: Rational): Rational => {
  if (n === 0n || m === 0n) return ZERO
  const g = gcd(n, e)
  const h = gcd(m, d)
  return [(n / g) * (m / h), (d / h) * (e / g)]
}

export const divRat = ([n, d]: Rational, [m, e]: Rational): Rational => fraction(n * e, d * m)

export const compareRat = ([n, d]: Rational, [m, e]: Rational): -1 | 0 | 1 => {
  const left = n * e
  const right = m * d
  return left === right ? 0 : left < right ? -1 : 1
}

/** Expand terminating fractions without scientific notation, as required by SMT-LIB and Dafny. */
export const terminatingDecimal = ([n, d]: Rational): string | undefined => {
  if (d === 1n) return `${n}.0`
  let rest = d
  let twos = 0
  let fives = 0
  while (rest % 2n === 0n) {
    rest /= 2n
    twos += 1
  }
  while (rest % 5n === 0n) {
    rest /= 5n
    fives += 1
  }
  if (rest !== 1n) return undefined
  const digits = Math.max(twos, fives)
  const magnitude = String(abs(n) * 2n ** BigInt(digits - twos) * 5n ** BigInt(digits - fives)).padStart(digits + 1, "0")
  return `${n < 0n ? "-" : ""}${magnitude.slice(0, -digits)}.${magnitude.slice(-digits)}`
}

/** Exact witness value, including non-terminating rational values. */
export const formatRat = (value: Rational): string => {
  const [n, d] = value
  return d === 1n ? String(n) : (terminatingDecimal(value) ?? `${n}/${d}`)
}

export const parseRat = (value: string): Rational | undefined => {
  const match = /^(-?)(\d+)(?:\.(\d+)|\/(\d+))?$/.exec(value)
  if (match === null) return undefined
  const [, sign, whole, decimal, denominator] = match
  const divisor = denominator === undefined ? 10n ** BigInt(decimal?.length ?? 0) : BigInt(denominator)
  return divisor === 0n ? undefined : fraction(BigInt(`${sign}${whole}${decimal ?? ""}`), divisor)
}

/** Numeric display of a terminating decimal; proof calculations retain the rational. */
export const approximateDecimal = (value: Rational): number => Number(terminatingDecimal(value))
