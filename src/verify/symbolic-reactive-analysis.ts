// Node adapter for the portable reactive interpreter.
import { runZ3Smt2 } from "./smt"
import * as portable from "./symbolic-reactive-evidence"
export * from "./symbolic-reactive-evidence"

export const decideReactiveObligation: typeof portable.decideReactiveObligation = async (obligation, id, options) =>
  portable.decideReactiveObligation(obligation, id, { solve: runZ3Smt2, ...options })

export const decideReactiveEvidence: typeof portable.decideReactiveEvidence = (evidence, id, options, property) =>
  portable.decideReactiveEvidence(evidence, id, { solve: runZ3Smt2, ...options }, property)
