// Shared legibility assertions for React contract and conformance verification tests.
import { expect } from "bun:test"
import type { VerificationReceipt } from "../../src/receipt"
import type { ReactTreeCheckResult } from "../../src/verify/deep/react-tree"

export const GIBBERISH_RE = /DafnyDt!|poly!|\bv_\d+__|_module\.|\(define-fun|\$Is_|\$Heap|!val!|http:cmd\d|(?<!\.)\.\.(?!\.|\/)/
const SMT_NOISE_RE = /\(declare-|smt2|UNSAT|SAT\b|∀|∃|λ/i

export const assertLegibleFinding = (finding: { readonly message: string; readonly counterexample?: string }): void => {
  expect(finding.message.length).toBeGreaterThan(15)
  expect(finding.counterexample).toBeDefined()
  expect(finding.counterexample!.length).toBeGreaterThan(15)
  expect(finding.message).not.toMatch(SMT_NOISE_RE)
  expect(finding.counterexample!).not.toMatch(SMT_NOISE_RE)
}

export const assertLegibleResult = (res: ReactTreeCheckResult): void => {
  for (const f of res.findings) {
    expect(f.message.trim().length).toBeGreaterThan(10)
    expect(f.message).not.toMatch(GIBBERISH_RE)
    if (f.counterexample !== undefined) {
      expect(f.counterexample.trim().length).toBeGreaterThan(10)
      expect(f.counterexample).not.toMatch(GIBBERISH_RE)
    }
  }
}

export const assertLegibleReceipt = (receipt: VerificationReceipt): void => {
  for (const f of receipt.findings) {
    expect(f.message.trim().length).toBeGreaterThan(10)
    expect(f.message).not.toMatch(GIBBERISH_RE)
    if (f.counterexample !== undefined) {
      expect(f.counterexample.trim().length).toBeGreaterThan(10)
      expect(f.counterexample).not.toMatch(GIBBERISH_RE)
    }
  }
}
