// lemmascript-exempt(test-harness): Zero-dep portable testing barrel exporting fuzzer, DPOR race explorer, fault doubles, witnesses, projection oracle, and matchers.
export {
  DroppedReplyError,
  InjectedStatusError,
  StorageQuotaError,
  createFaultClock,
  createFaultStorage,
  createFaultTransport,
  createFaultWebSocket,
} from "./fault-doubles"
export type {
  FaultClock,
  FaultClockEvent,
  FaultClockOptions,
  FaultEvent,
  FaultSpec,
  FaultStorage,
  FaultStorageEvent,
  FaultStorageOptions,
  FaultTransport,
  FaultTransportOptions,
  FaultWebSocket,
  FaultWebSocketEvent,
  FaultWebSocketOptions,
  TransportAdapter,
} from "./fault-doubles"
export { decodeReplayToken, encodeReplayToken, fuzzUiMachine } from "./fuzzer"
export type { FuzzFailure, FuzzOptions, FuzzReport, MessageGenerator, ReplayPayload } from "./fuzzer"
export {
  CounterexampleError,
  expectAgentPolicy,
  expectAlgebra,
  expectCompliance,
  expectContrast,
  expectFocusGraph,
  expectHeaders,
  expectI18n,
  expectLayout,
  expectLens,
  expectMachine,
  expectPage,
  expectProtocol,
  expectRoutes,
  expectSignals,
  expectStatechart,
  expectStream,
  expectView,
} from "./matchers"
export type { CheckOutcome, ContrastInput, PageReport } from "./matchers"
export { nextPrngState, normalizeSeed, prngIndex } from "./prng"
export { checkStateProjections } from "./projection-oracle"
export type { ProjectedView, ProjectionIssue, ProjectionOracleOptions, ProjectionReport } from "./projection-oracle"
export { exploreRaces } from "./race-explorer"
export type { RaceCapKind, RaceChannel, RaceExplorerOptions, RaceOperation, RaceReport, RaceTraceStep } from "./race-explorer"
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
