// lemmascript-exempt(io-adapter): Barrel exporting Screenproof layout constraint IR, P2/P12/P17/P18b/P18c, and P13a/P13b/P15 checks.
export {
  NonlinearConstraintError,
  emitLayoutDafny,
  emitLayoutSmt2,
  evaluateLinearConstraint,
  evaluateLinearExpr,
  lAdd,
  lConst,
  lMul,
  lScale,
  lSub,
  lVar,
  linearConstraint,
  mintLayoutIntervalReceipt,
  normalizeLinearExpr,
  validateLinearSpec,
} from "./constraints"
export type { AffineForm, LinearConstraint, LinearExpr, LinearOp, LinearSpec, LinearVar } from "./constraints"
export { INTENTIONAL_OVERLAY_ROLES, checkLayoutGeometry, checkTroikaContracts, isIntentionalOverlay } from "./geometry"
export type { LayoutBox, LayoutCheckResult, TroikaComponentContract, ViewportRange } from "./geometry"
export { checkClsZero, checkCriticalFieldNonClipping, checkRtlMirror } from "./reflow"
export type { ClsBoxPair, CriticalFieldSpec, RtlMirrorPair } from "./reflow"
export {
  interval,
  intervalAbsDiff,
  intervalAdd,
  intervalClamp,
  intervalDiv,
  intervalHull,
  intervalMul,
  intervalPowNonNeg,
  intervalProduct,
  intervalScale,
  intervalSqrt,
  intervalSub,
  isFiniteInterval,
  nextDown,
  nextUp,
  pointInterval,
} from "./interval"
export type { Interval } from "./interval"
export { checkFocusNotObscured, checkInContextClickjacking, checkVisualFocusOrder } from "./stacking"
export type { ClickjackingSpec, FocusNotObscuredSpec, FocusTarget, SensitiveActionNode, StackingOverlay, VisualOrderItem } from "./stacking"
