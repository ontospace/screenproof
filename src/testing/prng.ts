/**
 * Pure LemmaScript-proved deterministic PRNG helpers for reproducible fuzzing.
 * Uses a simple linear congruential generator avoiding bitwise ops for Bayleaf clarity.
 */

/** Return a non-zero initial PRNG seed. */
export const normalizeSeed = (seed: number): number => {
  //@ ensures \result >= 1 && \result <= 2147483646
  if (!(seed >= 1)) return 1
  if (seed >= 2147483647) {
    const mod = (seed % 2147483646) + 1
    return mod >= 1 && mod <= 2147483646 ? mod : 1
  }
  return seed
}

/** Advance a Lehmer Park-Miller LCG state (`1 <= state <= 2147483646`). */
export const nextPrngState = (state: number): number => {
  //@ requires state >= 1 && state <= 2147483646
  //@ ensures \result >= 1 && \result <= 2147483646
  const next = (state * 48271) % 2147483647
  return next <= 0 ? 1 : next
}

/** Map a PRNG state onto `[0, bound)`. */
export const prngIndex = (state: number, bound: number): number => {
  //@ requires state >= 0 && bound > 0
  //@ ensures 0 <= \result && \result < bound
  return state % bound
}
