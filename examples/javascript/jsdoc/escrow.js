/**
 * Contracts in JavaScript. JSDoc gives the types, and `//@` gives the property.
 */

/** @typedef {{ size: number }} Parcel */

//@ requires cents >= 0 && cents <= 1000000
//@ ensures result >= cents
/**
 * Bug: the fee is subtracted, so the charge is less than the amount.
 * @param {number} cents
 * @returns {number}
 */
export function chargeWithFee(cents) {
  return cents - 1
}

//@ requires cents >= 0 && cents <= 1000000
//@ ensures result >= cents
/**
 * @param {number} cents
 * @returns {number}
 */
export function safeChargeWithFee(cents) {
  return cents + 1
}

//@ requires typeof cents === "number" && cents >= 0 && cents <= 1000000
//@ ensures result >= 0
export function refund(cents) {
  // No JSDoc type is necessary. The precondition states the type.
  return cents
}

/**
 * Bug: an empty list divides by zero.
 * @param {Parcel[]} parcels
 * @param {number} sum
 */
export function averageSize(parcels, sum) {
  return sum / parcels.length
}

/**
 * @param {Parcel[]} parcels
 * @param {number} sum
 */
export function safeAverageSize(parcels, sum) {
  return parcels.length === 0 ? 0 : sum / parcels.length
}

/**
 * Bug: an empty list has no first item.
 * @param {number[]} sizes
 * @returns {number}
 */
export function firstSize(sizes) {
  return sizes[0]
}

/**
 * @param {number[]} sizes
 * @returns {number}
 */
export function safeFirstSize(sizes) {
  return sizes.length === 0 ? 0 : sizes[0]
}
