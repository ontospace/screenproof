import { finiteOperations } from "./finite-operations"
import { checkDarkPatterns, type DarkPatternSpec } from "../check/compliance/index"
// The runner calls the engines itself. A plugin supplies a model, never a verdict.
import { analyzeMotionFlash } from "../check/motion/flash"
import { verifyAriaLiveAutomaton, verifyAriaLiveTrace } from "../check/aria-live/index"
import { checkContrast, checkCvdNonDependence } from "../check/color/index"
import { verifyFocusGraph } from "../check/focus/index"
import {
  checkClsZero,
  checkCriticalFieldNonClipping,
  checkFocusNotObscured,
  checkInContextClickjacking,
  checkLayoutGeometry,
  checkRtlMirror,
  checkVisualFocusOrder,
  type LayoutCheckResult,
  type LinearSpec,
} from "../check/layout/index"
import { finishLayoutProof, type LayoutGoal } from "../check/layout/proof-result"
import { checkPlasticityEquivalence } from "../check/plasticity/index"
import { verifySessionProtocol } from "../check/protocol/index"
import { checkDeclaredChart } from "../check/statechart/report"
import { verifySseAbortFsm } from "../check/stream/index"
import { verifyTimedAutomaton } from "../check/timing/index"
import type { EngineReceipt } from "../receipt"
import { exploreModel, type ModelState, type TransitionSystem } from "./explore"

type Engine = "model-checker" | "interval"
type Status = "verified" | "refuted" | "inconclusive"
type RecordResult = (engine: Engine, status: Status, input: unknown, count: number) => EngineReceipt
type Result = { readonly ok: boolean; readonly inconclusive?: boolean }
const outcome = (r: Result): Status => (r.inconclusive ? "inconclusive" : r.ok ? "verified" : "refuted")

const linear = (spec: LinearSpec): LayoutCheckResult => {
  const failure = { ruleId: "screenproof/linear", location: spec.name, message: "Affine obligation is false." }
  const properties = [...(spec.properties ?? []), ...(spec.property ? [spec.property] : [])]
  const goals: LayoutGoal[] = properties.map((constraint) => ({ obligation: { kind: "atom", constraint }, failure: { ...failure, location: constraint.id } }))
  for (const obligation of spec.obligations ?? []) {
    const location = obligation.kind === "or" ? obligation.id : obligation.constraint.id
    goals.push({ obligation, failure: { ...failure, location } })
  }
  return finishLayoutProof({ ...spec, ruleId: failure.ruleId, goals })
}

export const createOperations = (record: RecordResult, maxStates: number, maxZones: number, signal?: AbortSignal) => {
  const finish = <T>(engine: Engine, status: Status, model: unknown, count: number, result: T) => {
    const receipt = record(engine, count > 0 ? status : "inconclusive", model, count)
    return { result, receipt }
  }
  const model = <T extends Result>(input: unknown, report: T, count: number) => finish("model-checker", outcome(report), input, count, report)
  const layout =
    <A extends unknown[], T extends Pick<LayoutCheckResult, "status" | "checkedCount">>(fn: (...args: A) => T) =>
    (...args: A) => {
      const r = fn(...args)
      return finish("interval", r.status === "proved" ? "verified" : r.status === "refuted" ? "refuted" : "inconclusive", [args, r], r.checkedCount, r)
    }
  return {
    ...finiteOperations(model),
    explore: <S extends ModelState>(system: TransitionSystem<S>) => {
      const r = exploreModel(system, maxStates, signal)
      return finish("model-checker", r.status, ["reachability", maxStates, system.initial, r], r.states, r)
    },
    statechart: (chart: Parameters<typeof checkDeclaredChart>[0]) => {
      const r = checkDeclaredChart(chart, maxStates)
      return model(["chart", chart, maxStates], r, r.configurationCount + (r.temporal?.checkedCount ?? 0))
    },
    protocol: (first: Parameters<typeof verifySessionProtocol>[0], second: Parameters<typeof verifySessionProtocol>[1]) => {
      const r = verifySessionProtocol(first, second, { maxProductStates: maxStates })
      return model(["protocol", first, second, maxStates], r, r.exploredStates)
    },
    equivalence: (first: Parameters<typeof checkPlasticityEquivalence>[0], second: Parameters<typeof checkPlasticityEquivalence>[1]) => {
      const r = checkPlasticityEquivalence(first, second, { maxConfigurations: maxStates })
      return model(["equivalence", first, second, maxStates], r, r.exploredStates ?? 0)
    },
    focus: (graph: Parameters<typeof verifyFocusGraph>[0]) => {
      const result = verifyFocusGraph(graph)
      return model(["focus", graph], result, result.evidence?.checked ?? graph.nodes.length)
    },
    motion: (input: Parameters<typeof analyzeMotionFlash>[0]) => {
      const result = analyzeMotionFlash(input)
      const status = result.status === "proved" ? "verified" : result.status === "refuted" ? "refuted" : "inconclusive"
      return finish("interval", status, ["motion", input, result.general, result.red], result.checkedCount, result)
    },
    ariaLive: (...args: Parameters<typeof verifyAriaLiveTrace>) => {
      const r = verifyAriaLiveTrace(...args)
      return model(["aria-live", ...args], r, r.checkedEvents)
    },
    ariaLiveAutomaton: (graph: Parameters<typeof verifyAriaLiveAutomaton>[0], regionId?: string, policy?: Parameters<typeof verifyAriaLiveAutomaton>[2]) => {
      const r = verifyAriaLiveAutomaton(graph, regionId, policy, { maxStates, ...(signal ? { signal } : {}) })
      return model(["aria-live-automaton", graph, regionId, policy, maxStates], r, r.checkedEvents)
    },
    stream: (spec: Parameters<typeof verifySseAbortFsm>[0]) => {
      const r = verifySseAbortFsm(spec)
      return model(["stream", spec], r, spec.isReverseProxy ? 0 : spec.transitions.length)
    },
    timed: (machine: Parameters<typeof verifyTimedAutomaton>[0], properties: Parameters<typeof verifyTimedAutomaton>[1]) => {
      const r = verifyTimedAutomaton(machine, properties, { maxZones })
      return model(["timed", machine, properties, maxZones], r, r.zoneCount)
    },
    consent: (spec: Pick<DarkPatternSpec, "consentFsm" | "cancelFsm" | "preConsentRequests" | "preConsentCookies" | "toggles">) => {
      const { consentFsm, cancelFsm, preConsentRequests, preConsentCookies, toggles } = spec
      const input = { consentFsm, cancelFsm, preConsentRequests, preConsentCookies, toggles }
      const r = checkDarkPatterns(input)
      return model(["consent", input], r, r.checkedCount)
    },
    prominence: (pair: NonNullable<DarkPatternSpec["prominencePair"]>) => {
      const r = checkDarkPatterns({ prominencePair: pair })
      return finish("interval", outcome(r), ["prominence", pair], r.checkedCount, r)
    },
    pricing: (pricing: NonNullable<DarkPatternSpec["pricing"]>) => {
      const r = checkDarkPatterns({ pricing })
      return finish("interval", outcome(r), ["pricing", pricing], r.checkedCount, r)
    },
    contrast: (input: Parameters<typeof checkContrast>[0]) => {
      const r = checkContrast(input)
      const status = r.status === "proved" ? "verified" : r.status === "failed" ? "refuted" : "inconclusive"
      return finish("interval", status, ["contrast", input], r.receipt?.assertionCount ?? (r.status === "failed" ? r.diagnostics.length : 0), r)
    },
    cvd: (...args: Parameters<typeof checkCvdNonDependence>) => {
      const r = checkCvdNonDependence(...args)
      const open = r.diagnostics.some((d) => d.severity === "inconclusive")
      return finish("interval", open ? "inconclusive" : outcome(r), ["cvd", ...args], r.receipt?.assertionCount ?? r.diagnostics.length, r)
    },
    linear: layout(linear),
    geometry: layout(checkLayoutGeometry),
    cls: layout(checkClsZero),
    criticalFields: layout(checkCriticalFieldNonClipping),
    focusObscured: layout(checkFocusNotObscured),
    focusOrder: layout(checkVisualFocusOrder),
    clickjacking: layout(checkInContextClickjacking),
    rtlMirror: layout(checkRtlMirror),
  }
}
export type ProofOperations = ReturnType<typeof createOperations>
