import { loadTypeScript } from "../ast-utils"
import { createDataflowProgram, type DataflowProgram } from "../ts-dataflow"
import { compareResponses, flushEffectUpdates, responseProgress } from "./async-race"
import { findComponents } from "./bindings"
import { dispatchScenario, effectEnvironment, exposedHandlers, type ReactEffectScenario, type ReactInput, type ObserveRequest } from "./effect-environment"
import { ReactEvidence } from "./evidence"
import { commit, initialize, renderUntilCommit, type CommittedOutcome } from "./lifecycle"
import { createState, fork, ReactExplorationLimit, type RunState, type Runtime, type Value } from "./model"
import { deferredRequestCall, requestMember } from "./request-host"
import type { ReactFinding, ReactVerifyOptions } from "./types"

export type ReactResponseScenario = ReactEffectScenario &
  ({ readonly nextProps: ReactInput; readonly event?: never } | { readonly event: NonNullable<ReactEffectScenario["event"]>; readonly nextProps?: never })

export interface ResponseScenarioResult {
  readonly scenario: string
  readonly component: string
  /** Checked is limited to the explicit environment and newer-then-older order. */
  readonly status: "violation" | "checked" | "inconclusive"
  readonly traces: readonly string[]
  readonly findings: readonly ReactFinding[]
  readonly reason?: string
}

const incomplete = (scenario: ReactResponseScenario, reason: string): ResponseScenarioResult => ({
  scenario: scenario.name,
  component: scenario.component,
  status: "inconclusive",
  traces: [],
  findings: [],
  reason,
})

type Work = ReturnType<typeof responseProgress>

const rendered = async function* (rt: Runtime, state: RunState, props: Value, work: Work, previous?: CommittedOutcome) {
  if (!work.take()) return
  const renders = await renderUntilCommit(rt, state, [props])
  if (!renders.length) work.gap("No render could be completed.")
  for (const render of renders) {
    if (render.kind !== "done") {
      work.gap("The component did not return normally.")
      continue
    }
    const rows = await commit(rt, fork(render.state), render.value, previous?.commit.installed)
    if (!rows.length) work.gap("The render did not commit.")
    for (const row of rows) {
      if (row.kind !== "done") {
        work.gap("Effect setup or cleanup could not be completed.")
        continue
      }
      yield* flushEffectUpdates(rt, { state: row.state, commit: row.value }, work)
    }
  }
}

/** Replay the given update against the state of the original mount. Never
 * synthesize a call to a hidden event handler or an unobserved state setter. */
export const runResponseScenario = async (base: Runtime, scenario: ReactResponseScenario, observe?: ObserveRequest): Promise<ResponseScenarioResult> => {
  const fail = (reason: string) => incomplete(scenario, reason)
  if (base.options.signal?.aborted) return fail("Scenario cancelled.")
  if ((scenario.event !== undefined) === "nextProps" in scenario) return fail("Select exactly one event or one parent update.")
  const file = base.component.node.getSourceFile().fileName
  for (const item of scenario.imports) if (base.program.resolveSourceFile(file, item.from)) return fail("A provider cannot replace the resolved source of " + item.from + ".")
  const evidence = new ReactEvidence()
  const work = responseProgress(evidence)
  try {
    const state = createState()
    const env = effectEnvironment(state, scenario, observe)
    const nextProps = env.materialize(scenario.nextProps)
    const rt: Runtime = {
      ...base,
      adapter: { ...env.adapter, member: requestMember, call: async (...args) => (await env.adapter.call?.(...args)) ?? deferredRequestCall(...args) },
    }
    const starts = await initialize(rt, state)
    const start = starts[0]
    if (starts.length !== 1 || start?.kind !== "done") return fail("The module has no unique initial state.")
    for await (const mounted of rendered(rt, start.state, env.props, work)) {
      if (!scenario.event) {
        for await (const updated of rendered(rt, fork(mounted.state), nextProps, work, mounted)) if (!observe) await compareResponses(rt, evidence, updated, work)
        continue
      }
      const handlers = exposedHandlers(mounted.commit.output, scenario.event)
      if (handlers.length !== 1) {
        work.gap("Expected one enabled handler on the selected element.")
        continue
      }
      const events = await dispatchScenario(rt, mounted.state, handlers[0]!, env.args)
      if (!events.length) work.gap("The event was not delivered.")
      for (const event of events) {
        if (event.kind !== "done") {
          work.gap("Event dispatch did not complete.")
          continue
        }
        for await (const updated of flushEffectUpdates(rt, { state: event.state, commit: mounted.commit }, work)) if (!observe) await compareResponses(rt, evidence, updated, work)
      }
    }
    if (base.options.signal?.aborted) return fail("Scenario cancelled.")
    if (observe) return fail("Only request arguments were observed.")
    const reason = evidence.report.flatMap((check) => check.reasons ?? []).join(" ")
    if (!evidence.findings.length && (reason || !work.traces.size)) return fail(reason || "No pair of competing requests reached both settlements.")
    return {
      scenario: scenario.name,
      component: scenario.component,
      status: evidence.findings.length ? "violation" : "checked",
      traces: [...work.traces],
      findings: evidence.findings.map((f) => ({ ...f, message: "Under " + scenario.name + ", " + f.message })),
      ...(reason ? { reason } : {}),
    }
  } catch (error) {
    if (error instanceof ReactExplorationLimit) return fail(error.message)
    throw error
  }
}

export const verifyReactResponseScenario = async (
  source: string,
  scenario: ReactResponseScenario,
  options: ReactVerifyOptions & { readonly program?: DataflowProgram } = {}
): Promise<ResponseScenarioResult> => {
  const ts = await loadTypeScript()
  if (!ts) return incomplete(scenario, "TypeScript is unavailable.")
  const file = options.fileName ?? "component.tsx"
  const program = options.program?.getSourceFile(file)?.text === source ? options.program : await createDataflowProgram(ts, [{ path: file, code: source }])
  const sf = program.getSourceFile(file)
  const components = sf ? (await findComponents(program, sf)).filter((c) => c.name === scenario.component) : []
  if (components.length !== 1) return incomplete(scenario, "Expected one component with the specified name.")
  return runResponseScenario({ program, component: components[0]!, options, global: { id: 0 }, scopeIds: new WeakMap() }, scenario)
}
