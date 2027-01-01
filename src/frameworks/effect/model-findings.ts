import type { ReceiptClaim, ReceiptFinding } from "../../receipt"
import { visitEffectSteps, type EffectPipeline } from "./ir"
import type { EffectModelReport } from "./machine"
import type { EffectWitness } from "./machine"

export const EFFECT_LAYER_RULE = "effect/missing-layer-dependency"
export const EFFECT_STREAM_GUARD_RULE = "effect/unguarded-stream"
export const pipelineRule = (kind: EffectPipeline["kind"]): string => `screenproof/effect-kernel-pipeline-${kind === "stream" ? "stream" : "effect"}`

export const traceText = (witness: EffectWitness): string => {
  const inputs = Object.entries(witness.payload).map(([name, value]) => `${name.split(":").at(-1)}=${value}`)
  return [...(inputs.length > 0 ? [inputs.join(", ")] : []), ...witness.trace].join(" → ")
}

export const recordModel = (
  pipeline: EffectPipeline,
  report: EffectModelReport
): {
  readonly findings: readonly ReceiptFinding[]
  readonly proved: readonly ReceiptClaim[]
} => {
  const findings: ReceiptFinding[] = []
  const proved: ReceiptClaim[] = []
  const code = pipelineRule(pipeline.kind)
  let layerCandidate = false
  visitEffectSteps(pipeline.steps, (step) => {
    layerCandidate ||= step.kind === "serviceRequire"
  })
  const hasLayerCheck = pipeline.hasRunBoundary && report.checks.includes("services-provided")
  const incompleteLayer = pipeline.hasRunBoundary && layerCandidate
  const hasStreamCheck = report.checks.includes("stream-guard")
  const subject = `${pipeline.file}:${pipeline.line} ${pipeline.id}`
  const location = `${pipeline.file}:${pipeline.line}`
  const witnessMeta = (witness: EffectWitness) => ({ subject: pipeline.id, check: witness.check, modelDigest: report.digest, visitedStates: report.states })
  for (const witness of report.counterexamples) {
    const witnessLocation = `${witness.file ?? pipeline.file}:${witness.line}`
    const specific =
      witness.check === "services-provided"
        ? EFFECT_LAYER_RULE
        : hasStreamCheck && (witness.check === "resource-release" || witness.check === "errors-handled")
          ? EFFECT_STREAM_GUARD_RULE
          : undefined
    const counterexample = traceText(witness)
    findings.push({ code, severity: "error", location: witnessLocation, message: witness.message, level: "bounded-model-checked", counterexample, meta: witnessMeta(witness) })
    if (specific !== undefined)
      findings.push({
        code: specific,
        severity: "warning",
        location: witnessLocation,
        message: witness.message,
        level: "bounded-model-checked",
        counterexample,
        meta: witnessMeta(witness),
      })
  }
  for (const reason of report.incomplete) {
    findings.push({ code, severity: "inconclusive", location, message: reason })
    if (incompleteLayer) findings.push({ code: EFFECT_LAYER_RULE, severity: "inconclusive", location, message: reason })
    if (hasStreamCheck) findings.push({ code: EFFECT_STREAM_GUARD_RULE, severity: "inconclusive", location, message: reason })
  }
  if (report.incomplete.length === 0) {
    const detail = `Explored ${report.states} states of the extracted Effect program. Model ${report.digest}.`
    if (report.checks.length > 0 && report.counterexamples.length === 0) {
      proved.push({ ruleId: code, subject, property: `Effect safety checks (${report.checks.join(", ")})`, level: "bounded-model-checked", detail })
    }
    if (hasLayerCheck && report.counterexamples.length === 0)
      proved.push({
        ruleId: EFFECT_LAYER_RULE,
        subject,
        property: "Runtime service lookups have a provider in their active environment",
        level: "bounded-model-checked",
        detail,
      })
    if (hasStreamCheck && report.counterexamples.length === 0)
      proved.push({
        ruleId: EFFECT_STREAM_GUARD_RULE,
        subject,
        property: "Modeled stream consumption handles typed failures and releases owned resources on exit and modeled cancellation",
        level: "bounded-model-checked",
        detail,
      })
  }
  return { findings, proved }
}
