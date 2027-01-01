// lightningcss stores numbers as 32-bit floats. These helpers recover the authored decimal, or report that it is lost.
import { tokenizeCss } from "./tokens"

/** The shortest decimal that rounds to this 32-bit float. It equals any authored decimal of six digits or fewer. */
export const shortestSingle = (value: number): number => {
  if (!Number.isFinite(value) || value === 0) return value
  for (let digits = 1; digits <= 9; digits += 1) {
    const candidate = Number(value.toPrecision(digits))
    if (Math.fround(candidate) === Math.fround(value)) return candidate
  }
  return value
}

/** One 32-bit float identifies each number in the text, so a typed value keeps the authored decimals. */
export const singlePrecisionSafe = (text: string): boolean => tokenizeCss(text).every(({ kind, value }) => kind !== "number" || shortestSingle(Number(value)) === Number(value))
