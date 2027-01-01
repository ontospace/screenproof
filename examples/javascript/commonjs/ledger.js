/**
 * @param {number} total
 * @param {number} count
 */
function share(total, count) {
  return total / count
}

/**
 * @param {number} cents
 * @returns {number}
 */
function addFee(cents) {
  return cents + 1
}

module.exports = { share, addFee }
