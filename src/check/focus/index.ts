// Barrel export for P4/P16a focus-trap and Focus-Cliff verifier.
export { checkFocusCliffs, verifyFocusGraph } from "./verify"
export type { FocusEdge, FocusEdgeKind, FocusFinding, FocusFindingCode, FocusGraph, FocusNode, FocusNodeKind, FocusReport, UnmountTransition } from "./types"
export type { FocusLifecycleEvidence, FocusLifecycleModel, FocusLifecycleState, FocusLifecycleStep, FocusOverlayState, FocusTraceStep } from "./lifecycle"
