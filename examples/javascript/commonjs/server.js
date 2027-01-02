/**
 * The bug is in the call across a `require` edge. ledger.js exports `share`,
 * and this file passes a count of zero.
 */
const { share, addFee } = require("./ledger") // oxlint-disable-line typescript/no-require-imports

exports.emptyShare = function emptyShare() {
  return share(100, 0)
}

exports.safeShare = function safeShare() {
  return share(100, 4)
}

//@ requires cents >= 0 && cents <= 1000000
//@ ensures result >= cents + 2
/**
 * Bug: the fee is 1 cent, not 2.
 * @param {number} cents
 * @returns {number}
 */
function invoice(cents) {
  return addFee(cents)
}

//@ requires cents >= 0 && cents <= 1000000
//@ ensures result >= cents + 1
/**
 * @param {number} cents
 * @returns {number}
 */
function safeInvoice(cents) {
  return addFee(cents)
}

exports.invoice = invoice
exports.safeInvoice = safeInvoice
