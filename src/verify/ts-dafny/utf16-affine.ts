/** An affine expression over integer-valued runtime observations. */
export interface Affine {
  readonly terms: ReadonlyMap<string, bigint>
  readonly constant: bigint
}

export type Range = readonly [low: bigint, high: bigint]

export const symbol = (key: string): Affine => ({ terms: new Map([[key, 1n]]), constant: 0n })
export const constant = (value: bigint): Affine => ({ terms: new Map(), constant: value })

export const addAffine = (left: Affine, right: Affine, scale = 1n): Affine => {
  const terms = new Map(left.terms)
  for (const [name, factor] of right.terms) {
    const value = (terms.get(name) ?? 0n) + factor * scale
    if (value === 0n) terms.delete(name)
    else terms.set(name, value)
  }
  return { terms, constant: left.constant + right.constant * scale }
}

export const affineKey = (affine: Affine): string =>
  [...affine.terms]
    .sort(([a], [b]) => (a < b ? -1 : a > b ? 1 : 0))
    .map(([name, factor]) => `${name}:${factor}`)
    .join(",")

const intervalUpperBound = (affine: Affine, atomRange: (key: string) => Range): bigint => {
  let high = affine.constant
  for (const [name, scale] of affine.terms) {
    const range = atomRange(name)
    high += scale * range[scale > 0n ? 1 : 0]
  }
  return high
}

/** If C <= 0, then E <= E - k*C for any positive k. Cancel shared
 * observations using that rule, then bound the remaining coefficients
 * with intervals. Keep the best bound after each finite projection step.
 */
const upperBound = (initial: Affine, atomRange: (key: string) => Range, comparisons: Iterable<Affine>): bigint => {
  let expression = initial
  let upper = intervalUpperBound(initial, atomRange)
  for (let pass = 0; pass < 3; pass++) {
    let best = expression
    for (const constraint of comparisons) {
      if (constraint.terms.size > expression.terms.size + 1) continue
      for (const [name, factor] of constraint.terms) {
        const coefficient = expression.terms.get(name)
        if (coefficient === undefined || coefficient % factor !== 0n) continue
        const scale = coefficient / factor
        if (scale <= 0n) continue
        const projected = addAffine(expression, constraint, -scale)
        const candidate = intervalUpperBound(projected, atomRange)
        if (candidate < upper) {
          upper = candidate
          best = projected
        }
      }
    }
    if (best === expression) break
    expression = best
  }
  return upper
}

export const affineRange = (affine: Affine, atomRange: (key: string) => Range, comparisons: Iterable<Affine>): Range => [
  -upperBound(addAffine(constant(0n), affine, -1n), atomRange, comparisons),
  upperBound(affine, atomRange, comparisons),
]
