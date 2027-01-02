import { registeredEvent } from "../../react/host-events"
import { runTreePass } from "./pass"
import { handlerStack } from "./concurrent-promises"
import { invoke } from "../../react/calls"
import { render } from "../../react/lifecycle"
import { atom, describeValue, done, fork, literal, loc, type Outcome, type RunState, type RuntimeEvent, type Value } from "../../react/model"
import { readSettlement } from "../../react/promises"
import { calc, concrete } from "../../react/values"
import type { TransitionStep } from "../../symbolic-reactive"
import { ASYNC_BOUND, exploreAsync } from "./async-paths"
import { isCallable, mountTree, withHostEvent } from "./commit-runtime"
import { type DeepEvidence, withInputs } from "./evidence"
import type { ReactTreeCheckResult, ReactTreeDeepOptions, ReactTreeSourceFile } from "./index"
import { apiName, calls, type Fiber, type TreePath } from "./runtime"
const KERNEL = "react/TransitionsSuspense"

const SCOPE = "react-transition-post-await-scope-loss"
const DEFER = "react-deferred-value-unstable-input"
const ACTION = "react-action-unhandled-failure"
const BOUNDARY = "react-error-boundary-async-or-event"

type Call = Extract<RuntimeEvent, { kind: "call" }>

const outcomeEvents = (out: Outcome<Value>, from: RunState): readonly RuntimeEvent[] => out.state.events?.slice(from.events?.length ?? 0) ?? []

const unresolved = (initial: RunState, result: RunState): string | undefined => [...result.gaps].find(([key]) => !initial.gaps.has(key))?.[1].reason

const evaluateDeferred = async (fiber: Fiber, evidence: DeepEvidence, opts: ReactTreeDeepOptions): Promise<void> => {
  const observations = calls(fiber.renderEvents).filter((event) => apiName(event.target) === "react:useDeferredValue")
  if (observations.length === 0) return
  const next = fork(fiber.state)
  next.updates = []
  for (const out of await render(fiber.rt, next, fiber.view.args, fiber.closure)) {
    const gap = unresolved(fiber.state, out.state)
    const callsAgain = calls(out.state.events?.slice(fiber.state.events?.length ?? 0)).filter((event) => apiName(event.target) === "react:useDeferredValue")
    for (const [i, previous] of observations.entries()) {
      const match = callsAgain[i]
      if (out.kind !== "done" || gap !== undefined || match?.node !== previous.node) {
        evidence.incomplete(DEFER, previous.node, fiber.rt.component.name, gap ?? "The repeated render does not reach the same deferred value slot.")
        continue
      }
      const first = concrete(previous.args[0] ?? literal(undefined))
      const second = concrete(match.args[0] ?? literal(undefined))
      await evidence.obligation(
        fiber.rt,
        opts,
        DEFER,
        previous.node,
        out.state,
        calc("!", calc("same", first, second)),
        "The deferred input is Object.is-stable across repeated renders with unchanged props and state.",
        (inputs) => ({
          message: "useDeferredValue receives different input identities under unchanged render inputs.",
          counterexample: withInputs(`render -> ${describeValue(first)}; repeat the same render -> ${describeValue(second)}.`, inputs),
        })
      )
    }
  }
}

const checkScope = async (fiber: Fiber, before: RunState, end: Outcome<Value>, evidence: DeepEvidence, opts: ReactTreeDeepOptions, capped: boolean): Promise<void> => {
  const events = outcomeEvents(end, before)
  const origins = new Set(
    events.flatMap((event) => {
      if (event.transitionOrigin !== undefined) return [event.transitionOrigin]
      return event.kind === "call" && apiName(event.target) === "react:startTransition" ? [event.node] : []
    })
  )
  for (const origin of origins) {
    const trail = events.filter((event) => event.transitionOrigin === origin)
    const steps: TransitionStep[] = []
    const bare: Call[] = []
    let suspended = false
    for (const event of trail) {
      if (event.kind === "resume") {
        suspended = true
        steps.push("AwaitBoundary")
      }
      if (event.kind !== "call" || (event.target.kind !== "setter" && apiName(event.target) !== "host:optimistic")) continue
      if (suspended && event.transitionScope !== undefined) steps.push("RewrapTransitionWrite")
      else steps.push("SyncWrite")
      if (suspended && event.transitionScope === undefined) bare.push(event)
    }
    const incomplete = unresolved(before, end.state)
    if (incomplete !== undefined || capped) {
      evidence.incomplete(SCOPE, origin, fiber.rt.component.name, incomplete ?? `Transition scheduling exceeded ${ASYNC_BOUND} or has a blocked continuation.`)
    }
    if (!suspended || steps.every((step) => step === "AwaitBoundary")) continue
    const write = bare[0]?.node.getText() ?? "the update"
    await evidence.project(
      fiber.rt,
      opts,
      SCOPE,
      origin,
      end.state,
      KERNEL,
      "WritesInScope([" + steps.join(", ") + "], true)",
      `The authored transition rewraps its reachable post-await setters over ${ASYNC_BOUND}.`,
      (inputs) => ({
        message: `State update ${write} loses its transition scope after an asynchronous continuation.`,
        counterexample: withInputs(`Enter startTransition -> suspend -> resume outside the transition -> ${write} executes as an urgent update.`, inputs),
        witness: ["Enter startTransition", "Resume outside transition scope", write],
      })
    )
  }
}

type Delivery = Extract<RuntimeEvent, { kind: "action-result" }>["delivery"] | "FormAction" | "EventCallback"
const checkDelivery = async (
  fiber: Fiber,
  node: Call["node"],
  delivery: Delivery,
  result: Value,
  threw: boolean,
  start: RunState,
  end: Outcome<Value>,
  evidence: DeepEvidence,
  opts: ReactTreeDeepOptions,
  capped: boolean
) => {
  const event = delivery === "EventCallback"
  const code = event ? BOUNDARY : ACTION
  const value = concrete(result)
  const promise = value.kind === "promise" ? value : undefined
  const settled = promise ? readSettlement(end.state, promise) : undefined
  const failure = threw ? "SyncFailure" : (settled ? settled.kind === "rejected" : promise?.rejected) ? "AsyncFailure" : "Completed"
  const gap = unresolved(start, end.state)
  const uncertain = !threw && ((!event && value.kind === "atom" && (value.type === "unknown" || value.intrinsic === "external-promise")) || (promise?.pending && !settled))
  if (gap || capped || uncertain) {
    evidence.incomplete(code, node, fiber.rt.component.name, gap ?? "The callback's final completion was not resolved.")
    if (failure === "Completed" || gap) return
  }
  const reason = describeValue(settled?.value ?? promise?.result ?? value)
  const standalone = delivery === "StandaloneTransition"
  await evidence.project(
    fiber.rt,
    opts,
    code,
    node,
    end.state,
    KERNEL,
    "ReportFailure(" + delivery + ", " + failure + ", " + handlerStack(fiber.boundaries) + ") != Bubble",
    event ? "No unhandled event failure escapes the explored continuations." : "The action completes or a render boundary handles its failure at the owner.",
    (inputs) => ({
      message: event
        ? "An event handler fails outside the enclosing React error boundary's render and lifecycle phases."
        : standalone
          ? "The standalone startTransition callback fails outside a render error boundary."
          : "A mounted React Action fails with no enclosing error boundary at its owner.",
      counterexample: withInputs(
        (event ? "Dispatch the event" : standalone ? "Call startTransition" : "Invoke the Action") +
          " -> " +
          (threw ? "throws " : "rejects with ") +
          reason +
          " -> " +
          (standalone ? "React reports the failure to the host." : "No render boundary handles the failure."),
        inputs
      ),
    })
  )
}

const checkActionFailure = async (
  path: TreePath,
  fiber: Fiber,
  start: RunState,
  end: Outcome<Value>,
  evidence: DeepEvidence,
  opts: ReactTreeDeepOptions,
  capped: boolean
): Promise<void> => {
  for (const result of outcomeEvents(end, start)) {
    if (result.kind !== "action-result") continue
    const owner = result.owner === undefined ? fiber : path.fibers.find((f) => f.id === result.owner)
    if (!owner) {
      evidence.incomplete(ACTION, result.node, fiber.rt.component.name, "Cannot resolve the hook's mounted owner.")
      continue
    }
    await checkDelivery(owner, result.node, result.delivery, result.value, result.threw, start, end, evidence, opts, capped)
  }
}

const checkMountedActions = async (path: TreePath, evidence: DeepEvidence, opts: ReactTreeDeepOptions): Promise<void> => {
  for (const mounted of await mountTree(path)) {
    if (mounted.kind !== "done") continue
    const state = mounted.state
    const setupEntry = mounted.value.stages.find((stage) => calls(stage.events).some((call) => apiName(call.target) === "react:startTransition"))
    if (setupEntry !== undefined) {
      const result = done(state, literal(undefined))[0]!
      const explored = await exploreAsync(result, path.state, opts.signal)
      for (const end of explored.outcomes) {
        await checkScope(setupEntry.fiber, path.state, end, evidence, opts, explored.incomplete)
        await checkActionFailure(path, setupEntry.fiber, path.state, end, evidence, opts, explored.incomplete)
      }
    }
    for (const host of path.hosts) {
      if (host.hidden) continue
      for (const [attr, handler] of host.node.props) {
        if ((!registeredEvent(host.node, attr) && attr !== "action" && attr !== "formAction") || !isCallable(handler)) continue
        const owner = { ...host.fiber, boundaries: host.boundaries }
        const form = attr === "action" || attr === "formAction"
        const dispatch = apiName(handler) === "host:action"
        const direct = form
          ? await invoke(host.fiber.rt, { ...fork(state), phase: "callback" }, host.fiber.rt.global, host.node.node, handler, [
              atom(`form:${loc(host.node.node)}`, "submitted form", "input"),
            ])
          : await withHostEvent(host, attr, handler, state)
        for (const origin of direct) {
          const explored = await exploreAsync(origin, state, opts.signal)
          for (const end of explored.outcomes) {
            await checkScope(host.fiber, state, end, evidence, opts, explored.incomplete)
            await checkActionFailure(path, owner, state, end, evidence, opts, explored.incomplete)
            if (!dispatch && (form || owner.boundaries.includes("host:ErrorBoundary")) && origin.kind !== "await") {
              await checkDelivery(
                owner,
                host.node.node,
                form ? "FormAction" : "EventCallback",
                origin.value,
                origin.kind === "throw",
                state,
                end,
                evidence,
                opts,
                explored.incomplete
              )
            }
          }
        }
      }
    }
  }
}

export const verifyTransitionsSuspense = async (files: readonly ReactTreeSourceFile[], opts: ReactTreeDeepOptions = {}): Promise<ReactTreeCheckResult> =>
  runTreePass(files, opts, "concurrent", [DEFER, ACTION, SCOPE, BOUNDARY], async (source, evidence) => {
    for (const path of source.paths) {
      for (const fiber of path.fibers) await evaluateDeferred(fiber, evidence, opts)
      if (!(path.server && opts.renderEnvironment === "server")) await checkMountedActions(path, evidence, opts)
    }
  })
