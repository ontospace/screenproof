// lemmascript-exempt(test-harness): Prototype module kept or replaced in Waves 2-5.
export { DroppedReplyError, InjectedStatusError, StorageQuotaError, createFaultTransport } from "./fault-transport"
export type { FaultEvent, FaultSpec, FaultTransport, TransportAdapter } from "./fault-transport"
export { checkStateProjections } from "./projection-oracle"
export type { ProjectedView, ProjectionIssue, ProjectionOracleOptions, ProjectionReport } from "./projection-oracle"
export { fuzzUiMachine, generateBoundaryWitnesses } from "./property"
export type { BoundaryWitness, FuzzFailure, FuzzOptions, FuzzReport, MessageGenerator } from "./property"
