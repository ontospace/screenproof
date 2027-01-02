import { checkAsyncRetryCycles } from "./feedback-async-retry"
import { runTreePass } from "./pass"
import { literal } from "../../react/model"
import { type DeepEvidence, decide, withInputs } from "./evidence"
import { runEffects, tick, type FeedbackState } from "./feedback-schedule"
import { finiteFeedback } from "./feedback-finite"
import { feedbackSite, type FeedbackStep } from "./feedback-trace"
import { feedbackKey } from "./feedback-state"
import { rankNumericFeedback } from "./feedback-ranking"
import type { ReactTreeCheckResult, ReactTreeDeepOptions, ReactTreeSourceFile } from "./index"
import { calls, apiName, type RootEnvironment } from "./runtime"

const PING_PONG = "react-tree-ping-pong-divergence"
const STEPS = 54
const PATHS = 220

const checkFeedback = async (origin: RootEnvironment, installed: FeedbackState, opts: ReactTreeDeepOptions, evidence: DeepEvidence): Promise<void> => {
  const { rt } = origin
  const subject = rt.component.node
  if (await finiteFeedback(origin, installed, opts, evidence)) return
  let visited = 0
  const visit = async (current: FeedbackState, prior: ReadonlyMap<string, number>, trace: readonly FeedbackStep[]): Promise<void> => {
    if (visited++ >= PATHS || opts.signal?.aborted === true) {
      evidence.incomplete(PING_PONG, subject, rt.component.name, `Feedback exploration reached its ${PATHS}-path budget or was cancelled.`)
      return
    }
    const gap = [...current.state.gaps.values()].find((item) => item.rule === undefined || item.rule === "react/effect-termination")
    if (gap !== undefined) {
      evidence.incomplete(PING_PONG, subject, rt.component.name, `Feedback contains unresolved source behavior: ${gap.reason}.`)
      return
    }
    if (
      trace.length === 0 &&
      (current.state.updates.length === 0 || current.state.choices.size > 0) &&
      current.state.deferred.length === 0 &&
      (await rankNumericFeedback(origin, installed, opts, evidence))
    )
      return
    if (trace.length >= STEPS) {
      if (await rankNumericFeedback(origin, installed, opts, evidence)) return
      evidence.incomplete(PING_PONG, subject, rt.component.name, `Feedback still had queued work after ${STEPS} modeled transitions.`)
      return
    }
    // Active host resources and suspended continuations are not quotiented by closure identity.
    const closed = current.state.deferred.length === 0 && [...current.state.resources.values()].every((resource) => !resource.active)
    const key = closed ? feedbackKey(current) : undefined
    const loop = key === undefined ? undefined : prior.get(key)
    if (loop !== undefined && trace.length > loop) {
      const { location, path } = feedbackSite(current, trace.slice(loop))
      const reached = await decide(rt, opts, PING_PONG, current.state, literal(true), evidence.receipts)
      if (reached.status === "violation") {
        const steps = trace.map((step, i) => `Tick ${i + 1}: ${step.detail}`)
        evidence.violation(PING_PONG, subject, rt.component.name, "bounded-model-checked", {
          location,
          message: `Reached a repeating React render/effect cycle with pending updates in ${path}.`,
          counterexample: withInputs(steps.join(" -> "), reached.witness),
          witness: [`Tick 0: mount ${rt.component.name} and install its effects.`, ...steps, `Tick ${trace.length} repeats the state at tick ${loop}.`],
        })
      } else if (reached.status === "inconclusive") evidence.incomplete(PING_PONG, subject, rt.component.name, reached.reason)
      return
    }
    const states = key === undefined ? prior : new Map([...prior, [key, trace.length]])
    for (const step of await tick(origin, current)) {
      if (step.kind !== "done") {
        evidence.incomplete(PING_PONG, subject, rt.component.name, "Effect or state-updater execution threw or suspended.")
        continue
      }
      if (step.value.next === undefined) {
        if (current.state.deferred.length > 0) evidence.incomplete(PING_PONG, subject, rt.component.name, "A pending continuation remains outside the modeled feedback schedule.")
        else
          evidence.safe(
            PING_PONG,
            subject,
            rt.component.name,
            "bounded-model-checked",
            `All explored commit and Object.is dependency transitions reach an empty effect/state queue within ${STEPS} steps.`,
            "ping-pong-termination"
          )
      } else {
        const { next, ...transition } = step.value
        await visit(next, states, [...trace, transition])
      }
    }
  }
  await visit(installed, new Map(), [])
}

/** Explore the actual queued updates and effect generations of the composed React tree. */
export const verifyPingPong = async (files: readonly ReactTreeSourceFile[], opts: ReactTreeDeepOptions = {}): Promise<ReactTreeCheckResult> =>
  runTreePass(files, opts, "ping-pong", [PING_PONG], async (source, evidence) => {
    await checkAsyncRetryCycles(source, evidence, opts)
    for (const tree of source.paths) {
      const origin = source.roots.find((root) => root.rt === tree.root)
      const effects = tree.fibers.flatMap((fiber) => fiber.hooks.filter((hook) => hook.role === "effect"))
      if (origin === undefined || effects.length === 0) continue
      if (
        tree.hosts.some((host) => host.node.props.has("ref")) ||
        tree.fibers.some((fiber) => calls(fiber.renderEvents).some((event) => apiName(event.target) === "react:useImperativeHandle"))
      ) {
        evidence.incomplete(PING_PONG, origin.rt.component.node, origin.rt.component.name, "Ref attachment and imperative handles are outside this feedback transition model.")
        continue
      }
      for (const result of await runEffects(tree, new Map())) {
        if (result.kind === "done") await checkFeedback(origin, result.value, opts, evidence)
        else evidence.incomplete(PING_PONG, origin.rt.component.node, origin.rt.component.name, "Initial feedback effect setup did not complete.")
      }
    }
  })
