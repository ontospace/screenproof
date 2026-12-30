// lemmascript-exempt(io-adapter): Barrel export for P10 weak bisimulation plasticity verifier.
export { checkMultiSurfacePlasticity, checkPlasticityEquivalence, checkWeakBisimulation, statechartToPlasticityLts } from "./verify"
export type {
  MultiSurfacePlasticityReport,
  PlasticityLts,
  PlasticityOptions,
  PlasticityReport,
  PlasticityTransition,
} from "./types"
