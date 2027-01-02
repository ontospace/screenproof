import { loadTypeScript } from "../ast-utils"
import { createDataflowProgram, type DataflowProgram } from "../ts-dataflow"
import type { EngineReceipt } from "../../receipt"
import { findComponents } from "./bindings"
import { effectEnvironment, dispatchScenario, exposedHandlers, type ReactEffectScenario } from "./effect-environment"
import { ReactEvidence } from "./evidence"
import type { DecisionOptions } from "./fp"
import { applyBatch, commit, initialize, renderUntilCommit, type CommittedOutcome } from "./lifecycle"
import { fork, ReactExplorationLimit, type Runtime } from "./model"
import { checkTermination } from "./termination"
import type { EffectTerminationLattice, ReactFinding, ReactVerifyOptions } from "./types"

export interface EffectScenarioResult {
  readonly scenario: string
  readonly component: string
  readonly termination: EffectTerminationLattice
  readonly findings: readonly ReactFinding[]
  readonly receipts: readonly EngineReceipt[]
  readonly reason?: string
}

const incomplete = (scenario: ReactEffectScenario, reason: string): EffectScenarioResult => ({
  scenario: scenario.name,
  component: scenario.component,
  termination: { status: "inconclusive", reason: "unresolved-cycle", level: "unverified", cycle: [] },
  findings: [],
  receipts: [],
  reason,
})

const rule = "react/effect-termination"

/** Run actual render, commit and cleanup transitions against one external environment.
 * Positive closure here applies to this environment only. */
export const runEffectScenario = async (base: Runtime, scenario: ReactEffectScenario, options: DecisionOptions): Promise<EffectScenarioResult> => {
  const evidence = new ReactEvidence()
  const fail = (reason: string) => incomplete(scenario, reason)
  if (base.options.signal?.aborted) return fail("The scenario was cancelled.")
  try {
    const outcomes = await initialize(base)
    const init = outcomes[0]
    if (outcomes.length !== 1 || init?.kind !== "done") return fail("The module has no unique initial state.")
    const env = effectEnvironment(init.state, scenario)
    const rt = { ...base, adapter: env.adapter }
    const starts: CommittedOutcome[] = []
    let unresolved: string | undefined
    for (const render of await renderUntilCommit(rt, init.state, [env.props])) {
      if (render.kind !== "done") {
        unresolved = "The initial render did not return normally."
        continue
      }
      for (const mount of await commit(rt, fork(render.state), render.value)) {
        if (mount.kind !== "done") {
          unresolved = "An effect setup could not be executed."
          continue
        }
        if (!scenario.event) {
          starts.push({ state: mount.state, commit: mount.value })
          continue
        }
        if (mount.state.updates.length) {
          unresolved = "An event cannot be delivered before pending mount updates settle."
          continue
        }
        const handlers = exposedHandlers(mount.value.output, scenario.event)
        if (!handlers.length) {
          unresolved = "The selected handler is absent or disabled."
          continue
        }
        for (const handler of handlers)
          for (const event of await dispatchScenario(rt, mount.state, handler, env.args)) {
            if (event.kind !== "done") {
              unresolved = "Event dispatch did not complete."
              continue
            }
            for (const updated of await applyBatch(rt, event.state, false)) {
              if (updated.kind !== "done") {
                unresolved = "The event update did not complete."
                continue
              }
              if (!updated.value.changed.length) {
                starts.push({ state: updated.state, commit: mount.value })
                continue
              }
              for (const rerender of await renderUntilCommit(rt, updated.state, mount.value.args)) {
                if (rerender.kind !== "done") {
                  unresolved = "The event render did not complete."
                  continue
                }
                for (const next of await commit(rt, rerender.state, rerender.value, mount.value.installed)) {
                  if (next.kind !== "done") {
                    unresolved = "Commit after the event did not complete."
                    continue
                  }
                  starts.push({ state: next.state, commit: next.value })
                }
              }
            }
          }
      }
    }
    if (!starts.length) return fail(unresolved ?? "No scenario reached a committed effect.")
    const result = await checkTermination(rt, options, evidence, starts)
    const checked = evidence.report.find((x) => x.ruleId === rule)
    if (result.termination.status !== "fail" && (unresolved || !checked?.count || checked.incomplete || result.termination.status === "inconclusive")) {
      return fail(unresolved ?? checked?.reasons?.join(" ") ?? "Effect coverage is incomplete.")
    }
    return {
      scenario: scenario.name,
      component: scenario.component,
      termination: result.termination,
      findings: evidence.findings.map((f) => ({ ...f, message: "Under " + scenario.name + ", " + f.message })),
      receipts: result.receipts,
    }
  } catch (e) {
    if (e instanceof ReactExplorationLimit) return fail(e.message)
    throw e
  }
}

export const verifyReactEffectScenario = async (
  source: string,
  scenario: ReactEffectScenario,
  options: ReactVerifyOptions & DecisionOptions & { readonly program?: DataflowProgram } = {}
): Promise<EffectScenarioResult> => {
  const ts = await loadTypeScript()
  if (!ts) return incomplete(scenario, "TypeScript is unavailable.")
  const file = options.fileName ?? "component.tsx"
  const program = options.program?.getSourceFile(file)?.text === source ? options.program : await createDataflowProgram(ts, [{ path: file, code: source }])
  const sf = program.getSourceFile(file)
  const candidates = sf ? (await findComponents(program, sf)).filter((entry) => entry.name === scenario.component) : []
  if (candidates.length !== 1) return incomplete(scenario, "Expected a single component with the specified name.")
  return runEffectScenario({ program, component: candidates[0]!, options, global: { id: 0 }, scopeIds: new WeakMap() }, scenario, options)
}
