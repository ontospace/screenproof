// lemmascript-exempt(test-harness): Compatibility barrel forwarding to fuzzer and witnesses modules.
export { decodeReplayToken, encodeReplayToken, fuzzUiMachine } from "./fuzzer"
export type { FuzzFailure, FuzzOptions, FuzzReport, MessageGenerator, ReplayPayload } from "./fuzzer"
export { checkInvariantStrength, generateBoundaryValues, generateBoundaryWitnesses } from "./witnesses"
export type {
  BoundaryCategory,
  BoundaryInputOptions,
  BoundaryValueWitness,
  BoundaryWitness,
  GenerateBoundaryWitnessesFn,
  InvariantStrengthOptions,
  InvariantStrengthReport,
} from "./witnesses"
