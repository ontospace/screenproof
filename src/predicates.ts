/**
 * Zero-Dafny composable invariant predicates proved by Bayleaf.
 * All postconditions are fully quantified with no vacuous length guards.
 */

/** Return true when `value` lies inclusively within `[min, max]`. */
export const inRange = (value: number, min: number, max: number): boolean => {
  //@ ensures \result == (min <= max && value >= min && value <= max)
  return min <= max && value >= min && value <= max
}

/** Return true when two flags are never simultaneously true. */
export const mutuallyExclusive = (a: boolean, b: boolean): boolean => {
  //@ ensures \result == !(a && b)
  return !(a && b)
}

/** Logical implication: whenever `condition` holds, `consequent` must also hold. */
export const implies = (condition: boolean, consequent: boolean): boolean => {
  //@ ensures \result == (!condition || consequent)
  return !condition || consequent
}

/** Return true when text contains at least one non-whitespace character. */
export const isNonEmptyText = (value: string): boolean => {
  //@ ensures \result == (value.trim().length > 0)
  return value.trim().length > 0
}

/** Return true when a numeric array is sorted in non-decreasing order. */
export const isSortedAsc = (items: readonly number[]): boolean => {
  //@ ensures \result == forall(k, (1 <= k && k < items.length) ==> items[k - 1] <= items[k])
  if (items.length <= 1) return true
  for (let i = 1; i < items.length; i += 1) {
    //@ invariant 1 <= i && i <= items.length
    //@ invariant forall(k, (1 <= k && k < i) ==> items[k - 1] <= items[k])
    if (!(items[i - 1]! <= items[i]!)) return false
  }
  return true
}

/** Return true when all strings in `items` are pairwise distinct. */
export const allUniqueStrings = (items: readonly string[]): boolean => {
  //@ ensures \result == forall(a, forall(b, (0 <= a && a < b && b < items.length) ==> items[a] !== items[b]))
  for (let i = 0; i < items.length; i += 1) {
    //@ invariant 0 <= i && i <= items.length
    //@ invariant forall(a, forall(b, (0 <= a && a < i && a < b && b < items.length) ==> items[a] !== items[b]))
    for (let j = i + 1; j < items.length; j += 1) {
      //@ invariant i + 1 <= j && j <= items.length
      //@ invariant forall(b, (i + 1 <= b && b < j) ==> items[i] !== items[b])
      if (items[i] === items[j]) return false
    }
  }
  return true
}

/** Return true when every string in `sub` also appears in `sup`. */
export const isSubsetStrings = (sub: readonly string[], sup: readonly string[]): boolean => {
  //@ ensures \result == forall(k, (0 <= k && k < sub.length) ==> sub[k] in sup)
  for (let i = 0; i < sub.length; i += 1) {
    //@ invariant 0 <= i && i <= sub.length
    //@ invariant forall(k, (0 <= k && k < i) ==> sub[k] in sup)
    if (!sup.includes(sub[i]!)) return false
  }
  return true
}
