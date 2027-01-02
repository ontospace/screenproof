export interface SiblingIndex {
  readonly step: number
  readonly offset: number
  readonly ofType: boolean
}

const bounded = (value: number): boolean => Number.isSafeInteger(value) && Math.abs(value) <= 1_000_000_000

/** The typed An+B value of a sibling pseudo-class, within the arithmetic bound of the model. */
export const siblingIndex = (step: number, offset: number, ofType: boolean): SiblingIndex | undefined => (bounded(step) && bounded(offset) ? { step, offset, ofType } : undefined)

export const matchesSiblingIndex = (index: number, expression: SiblingIndex): boolean => {
  const { step, offset } = expression
  if (step === 0) return index === offset
  const difference = index - offset
  return difference % step === 0 && difference / step >= 0
}
