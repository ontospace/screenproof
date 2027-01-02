import type { TsSourceFile } from "../../verify/ast-utils"
import { decideReactiveEvidence, modeledArguments, type ReactiveDecisionOptions, type ReactivePathEvidence } from "../../verify/symbolic-reactive-analysis"
import type { CycleDecision } from "../../verify/symbolic-reactive-cycle"
import { copyPath, type Flow, type PathEvent } from "../../verify/symbolic-reactive-path-state"
import { createPathModel, initializePath, invokePath } from "../../verify/symbolic-reactive-paths"
import { pathValue, unknown } from "../../verify/symbolic-reactive-path-values"
import type { ReactiveProgram } from "../../verify/symbolic-reactive-program"
import type { AngularObligation } from "./extract"
import { containsOp, lifecycleSites } from "./reactive-lifecycle"

type Subscribe = Extract<PathEvent, { kind: "subscription" }>
interface FlattenPlan {
  readonly evidence: ReactivePathEvidence
  readonly serial: boolean
}
const plans = new WeakMap<AngularObligation, FlattenPlan>()

const writesIn = (events: readonly PathEvent[]): ReadonlySet<string> => new Set(events.flatMap((e) => (e.kind === "write" || e.kind === "state-write" ? [e.target] : [])))

export const angularFlattenChecks = async (program: ReactiveProgram, sf: TsSourceFile, file: string): Promise<readonly AngularObligation[]> =>
  (await lifecycleSites(program)).flatMap(({ node, label, check }) => {
    const model = createPathModel(program)
    model.angularOwner = true
    const initial = initializePath(model)
    const pre =
      check.ownerPrefix !== undefined
        ? invokePath(model, initial, check.ownerPrefix, modeledArguments(model, check.ownerPrefix))
        : [{ state: initial, value: pathValue(undefined) }]
    model.angularOwner = check.ownerEntry === true
    const entry = pre.flatMap((p) => ("completion" in p && p.completion !== undefined ? [p] : invokePath(model, p.state, check.fn, modeledArguments(model, check.fn))))
    const subscribes = entry.flatMap((path) => path.state.events.flatMap((event) => (event.kind === "subscription" && event.stream.flatten !== undefined ? [{ path, event }] : [])))
    if (subscribes.length === 0) {
      const known = ["mergeMap", "switchMap", "concatMap", "exhaustMap"].some((name) => containsOp(check.fn.body, name))
      const incomplete = entry.flatMap(({ state }) => state.unknown.map((message) => ({ facts: state.facts, message })))
      if (!known || incomplete.length === 0) return []
      const ob: AngularObligation = {
        kind: "flatten",
        ruleId: "angular/unbounded-mergemap-state-race",
        file,
        line: sf.getLineAndCharacterOfPosition(node.getStart()).line + 1,
        symbol: label,
        safe: false,
        detail: "The bound RxJS flatten operator cannot be instantiated in the modeled subscription path.",
      }
      plans.set(ob, { evidence: { paths: entry, violations: [], incomplete }, serial: false })
      return [ob]
    }
    return subscribes.map(({ path, event }): AngularObligation => {
      const flatten = event.stream.flatten!
      const handler = handlerOf(event)
      let serial = false
      const evidence: {
        paths: Flow[]
        violations: ReactivePathEvidence["violations"][number][]
        incomplete: ReactivePathEvidence["incomplete"][number][]
      } = { paths: [path], violations: [], incomplete: [] }
      path.state.unknown.forEach((message) => evidence.incomplete.push({ facts: path.state.facts, message }))

      if (handler !== undefined) {
        const project = flatten.project
        const projected = invokePath(model, copyPath(path.state), project.fn, modeledArguments(model, project.fn), project.frame)
        serial = projected.length > 0 && projected.every((p) => p.completion === undefined && p.value.kind === "observable" && p.value.synchronous)
        if (!serial && flatten.op === "MergeMap" && projected.some((p) => p.completion !== undefined || p.value.kind !== "observable" || p.value.synchronous)) {
          evidence.incomplete.push({ facts: path.state.facts, message: "The inner observable's ability to complete out of order is unresolved." })
        }
        // Fixed-delay RxJS timers scheduled in registration order do not
        // supply a witness for reversed completions. Only model arbitrary
        // completion order for open inner observables supplied by a source.
        if (!serial && flatten.op === "MergeMap" && project.fn.params.every((_, i) => project.fn.paramTypes?.[i] !== "observable")) {
          evidence.incomplete.push({ facts: path.state.facts, message: "The project callback does not expose an independently scheduled inner observable." })
        }
        const first = invokePath(model, copyPath(path.state), handler.fn, modeledArguments(model, handler.fn), handler.frame)
        const startEvents = path.state.events.length
        for (const newer of first) {
          const firstWrites = writesIn(newer.state.events.slice(startEvents))
          const beforeLate = newer.state.events.length
          const started = invokePath(model, copyPath(newer.state), handler.fn, modeledArguments(model, handler.fn), handler.frame)
          for (const older of started) {
            const secondWrites = writesIn(older.state.events.slice(beforeLate))
            if (older.state.events.slice(startEvents).some((e) => e.kind === "await")) {
              evidence.incomplete.push({ facts: older.state.facts, message: "The downstream subscriber can suspend and reorder after the flatten operator delivers its value." })
              continue
            }
            for (const message of older.state.unknown) evidence.incomplete.push({ facts: older.state.facts, message })
            const target = [...secondWrites].find((id) => firstWrites.has(id))
            if (target !== undefined) {
              const name = program.cells.get(target)?.subject ?? target.split(":").at(-1) ?? "state"
              evidence.violations.push({ facts: older.state.facts, message: `The newer and older subscriber callbacks both write "${name}".` })
            }
          }
        }
      } else if (event.handler.kind !== "literal" || event.handler.value !== undefined) {
        evidence.incomplete.push({ facts: path.state.facts, message: "RxJS output callback does not resolve to a local function." })
      }

      const opName = flatten.op === "ConcatMap" && flatten.limit === 1 ? "mergeMap with concurrency 1" : flatten.op
      const ob: AngularObligation = {
        kind: "flatten",
        ruleId: "angular/unbounded-mergemap-state-race",
        file,
        line: sf.getLineAndCharacterOfPosition(node.getStart()).line + 1,
        symbol: label,
        safe: serial || flatten.op !== "MergeMap" || evidence.violations.length === 0,
        detail: `${opName} stream delivery and the downstream writes in ${label}.`,
        flattenOp: flatten.op,
      }
      plans.set(ob, { evidence, serial })
      return ob
    })
  })

const handlerOf = (event: Subscribe): Extract<Subscribe["handler"], { kind: "closure" }> | undefined => {
  if (event.handler.kind === "closure") return event.handler
  const next = event.handler.kind === "record" ? event.handler.fields.get("next") : unknown("Unresolved handler")
  return next?.kind === "closure" ? next : undefined
}

export const hasAngularFlattenKernel = (ob: AngularObligation): boolean =>
  ob.flattenOp !== undefined && plans.get(ob)?.serial !== true && (plans.get(ob)?.evidence.violations.length ?? 1) > 0

export const decideAngularFlatten = async (
  ob: AngularObligation,
  engine: "proved" | "refuted" | "unverified",
  opts: ReactiveDecisionOptions
): Promise<CycleDecision | undefined> => {
  const plan = plans.get(ob)
  if (plan === undefined) return undefined
  const feasible = await decideReactiveEvidence(plan.evidence, ob.ruleId, opts, "No pair of deliveries writes the same state.")
  const incomplete = await decideReactiveEvidence({ ...plan.evidence, violations: [] }, ob.ruleId, opts, "All downstream paths are modeled.")
  if (incomplete.status === "unknown") return incomplete
  if (feasible.status !== "refuted") return feasible
  if (plan.serial) return { status: "proved", level: "model-checked", detail: "Each inner observable emits synchronously before the next source emission can begin." }
  if (engine === "proved") return { status: "proved", level: "smt-proved", detail: "The bound flatten transition preserves request order at the downstream subscriber." }
  if (engine === "refuted" && ob.flattenOp === "MergeMap")
    return {
      status: "refuted",
      level: "smt-proved",
      detail: feasible.detail,
      counterexample: `${feasible.counterexample ?? feasible.detail} Emit requests 0 and 1, deliver 1, then deliver 0 while both are active.`,
    }
  return { status: "unknown", level: "unverified", detail: "The kernel did not decide the composed RxJS delivery transition." }
}
