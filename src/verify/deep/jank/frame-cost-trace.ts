import { nodeLine, siteId, type UiRun } from "./browser-schedule"
import type { Effect, Value } from "./execution-values"
import { DOM_MUT_METHODS, DOM_MUT_PROPS } from "./layout-thrash-smt"
import { pipelineFlushes } from "./layout-thrash"
import type { FrameBudgetHotspot, FrameCostModel } from "./frame-budget-model"

export const COST_KEYS = [
  "baseScriptMs",
  "loopIterationMs",
  "nestedLoopIterationMs",
  "layoutReflowMs",
  "paintPerMutationMs",
  "jsonParseMs",
  "storageAccessMs",
  "querySelectorAllMs",
  "setStateMs",
] as const satisfies readonly (keyof FrameCostModel)[]

export type Counts = Record<(typeof COST_KEYS)[number], number>

export interface FramePath {
  readonly name: string
  readonly key: string
  readonly kind: FrameBudgetHotspot["kind"]
  readonly line: number
  readonly counts: Counts
  readonly blockers: readonly string[]
  readonly nested: readonly string[]
  readonly issues: readonly string[]
  readonly itemInvariant: boolean
}

const INITIAL_COUNTS: Counts = {
  baseScriptMs: 1,
  loopIterationMs: 0,
  nestedLoopIterationMs: 0,
  layoutReflowMs: 0,
  paintPerMutationMs: 0,
  jsonParseMs: 0,
  storageAccessMs: 0,
  querySelectorAllMs: 0,
  setStateMs: 0,
}

const styleChanged = (key: string, value: Value, prior: Value): boolean => key !== "transform" && key !== "opacity" && key !== "translate" && value !== prior
const isPaintWrite = (effect: Effect): boolean => {
  if (effect.kind === "write") {
    if (effect.receiver.kind === "style") return styleChanged(effect.key, effect.value, effect.prior)
    return (effect.receiver.kind === "external" || effect.receiver.kind === "dom") && (DOM_MUT_PROPS.has(effect.key) || effect.key === "className")
  }
  if (effect.kind !== "call") return effect.kind === "jsx" && effect.property === ""
  const api = effect.api
  return (
    api.startsWith("classList.") ||
    (api === "style.setProperty" && typeof effect.args[0] === "string" && styleChanged(effect.args[0], effect.args[1], undefined)) ||
    (api.startsWith("dom.") && (DOM_MUT_METHODS.has(api.slice(4)) || ["dom.setAttribute", "dom.removeAttribute", "dom.remove"].includes(api)))
  )
}

export const frameTrace = (run: UiRun): FramePath | undefined => {
  const { origin, kind, name } = run
  if (!origin || kind === "function" || kind === "task") return undefined
  const counts: Counts = { ...INITIAL_COUNTS, baseScriptMs: run.baseCount ?? 1 }
  const nested = new Set<string>()
  const blockers = new Set<string>()
  const effects = run.state.effects
  // Awaited continuations can resume in the same rendering opportunity. Keep their costs in the model.
  counts.layoutReflowMs = pipelineFlushes(effects).length
  for (const effect of effects) {
    if (effect.kind === "iteration") {
      if (effect.loops.length <= 1) counts.loopIterationMs++
      else {
        counts.nestedLoopIterationMs++
        const loops = effect.loops.map((loop) => `${nodeLine(loop.node)}[${loop.index}]`)
        nested.add(`loop stack ${loops.join(" -> ")}`)
      }
    }
    if (isPaintWrite(effect)) counts.paintPerMutationMs++
    if (effect.kind !== "call") continue
    const api = effect.api
    let blocker = true
    if (api === "JSON.parse" || api === "JSON.stringify") counts.jsonParseMs++
    else if (api.startsWith("localStorage.") || api.startsWith("sessionStorage.")) counts.storageAccessMs++
    else if (api === "dom.querySelectorAll") counts.querySelectorAllMs++
    else if (api === "React.dispatch") {
      counts.setStateMs++
      blocker = false
    } else if (api === "alert" || api === "confirm" || api === "prompt" || (api === "xhr.send" && effect.receiver && effect.heap.get(effect.receiver.id)?.get("async") === false)) {
      counts.storageAccessMs++
    } else blocker = false
    if (blocker && kind !== "useLayoutEffect") blockers.add(`${api} at line ${nodeLine(effect.node)}`)
  }
  return {
    name,
    key: `${name}:${kind}:${siteId(origin)}`,
    kind,
    line: nodeLine(origin),
    counts,
    blockers: [...blockers],
    nested: [...nested],
    itemInvariant: !run.state.cardinality && run.state.issues.length === 0,
    issues: run.state.issues.filter((reason) => !reason.includes("controls a branch across iterations")),
  }
}

const decimal = (value: number): { digits: bigint; places: number } => {
  const [mantissa = "0", exp = "0"] = value.toString().toLowerCase().split("e")
  const [whole = "0", fraction = ""] = mantissa.split(".")
  return { digits: BigInt(whole + fraction), places: fraction.length - Number(exp) }
}
interface ExactWeights {
  readonly weights: Record<keyof FrameCostModel, bigint>
  readonly budget: bigint
  readonly scale: bigint
}

export const exactWeights = (model: FrameCostModel, budgetMs: number): ExactWeights => {
  const terms = COST_KEYS.map((key) => ({ key, ...decimal(model[key]) }))
  const limit = decimal(budgetMs)
  const places = Math.max(0, limit.places, ...terms.map((term) => term.places))
  const scaled = (digits: bigint, ownPlaces: number): bigint => digits * 10n ** BigInt(places - ownPlaces)
  const weights = Object.fromEntries(terms.map((term) => [term.key, scaled(term.digits, term.places)])) as ExactWeights["weights"]
  return { weights, budget: scaled(limit.digits, limit.places), scale: 10n ** BigInt(places) }
}

export const frameTotal = (weights: ExactWeights, counts: Counts): bigint => COST_KEYS.reduce((sum, key) => sum + weights.weights[key] * BigInt(counts[key]), 0n)
export const frameMs = (value: bigint, scale: bigint): number => Number(`${value}e-${scale.toString().length - 1}`)
export const breakdown = (weights: ExactWeights, counts: Counts): { scriptMs: number; paintMs: number; reflowMs: number } => ({
  paintMs: frameMs(weights.weights.paintPerMutationMs * BigInt(counts.paintPerMutationMs), weights.scale),
  reflowMs: frameMs(weights.weights.layoutReflowMs * BigInt(counts.layoutReflowMs), weights.scale),
  scriptMs: frameMs(
    frameTotal(weights, counts) - weights.weights.paintPerMutationMs * BigInt(counts.paintPerMutationMs) - weights.weights.layoutReflowMs * BigInt(counts.layoutReflowMs),
    weights.scale
  ),
})

export interface FramePoint {
  readonly lower: number
  readonly upper: number
  readonly path: FramePath
}

export const frameQuery = (points: readonly FramePoint[], weights: ExactWeights, subjectDigest: string, cutoff: number): string => {
  const headers = ["(set-logic QF_LRA)", `; source ${subjectDigest}`, "(declare-const N Real)", "(declare-const path Real)"]
  const terms = COST_KEYS.map((key) => `(declare-const ${key} Real)`)
  const rows = points.map(
    ({ lower, upper, path }, i) =>
      `(and (= path ${i}) ${lower === upper ? `(= N ${lower})` : `(>= N ${lower}) (<= N ${upper})`} ${COST_KEYS.map((key) => `(= ${key} ${path.counts[key]})`).join(" ")})`
  )
  const expr = `(+ ${COST_KEYS.map((key) => `(* ${weights.weights[key]} ${key})`).join(" ")})`
  return [...headers, ...terms, `(assert (or ${rows.join("\n")}))`, `(assert (<= N ${cutoff}))`, `(assert (> ${expr} ${weights.budget}))`, "(check-sat)", "(get-model)"].join("\n")
}
