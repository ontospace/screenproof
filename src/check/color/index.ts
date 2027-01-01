// Barrel exporting P14 WCAG contrast, opt-in APCA, and Machado CVD non-dependence checks.
export {
  apcaContrastInterval,
  checkContrast,
  checkCvdNonDependence,
  compositeOverInterval,
  linearizeInterval,
  parseColor,
  relativeLuminanceInterval,
  simulateCvdInterval,
  wcagContrastInterval,
} from "./contrast"
export type { ColorInput, ContrastCheckResult, CvdKind, CvdStatePair, RgbaColor, RgbaInterval } from "./contrast"

export { loadCssParser } from "../../lang/css/engine"
