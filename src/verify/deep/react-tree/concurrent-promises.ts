import { filterAsync, someAsync } from "../../../lang/ts/async"
import { render } from "../../react/lifecycle"
import { describeValue, fork, literal, type Value } from "../../react/model"
import { readSettlement } from "../../react/promises"
import { concrete, valueKey } from "../../react/values"
import { type DeepEvidence, withInputs } from "./evidence"
import type { ReactTreeDeepOptions } from "./index"
import { apiName, calls, type Fiber } from "./runtime"

const LIVELOCK = "concurrent-use-promise-livelock"
const SUSPENSE = "concurrent-use-missing-suspense"
const ERROR = "concurrent-use-missing-error-boundary"
const KERNEL = "react/TransitionsSuspense"

type Use = ReturnType<typeof calls>[number]
const isUse = (event: Use) => apiName(event.target) === "react:use"
const argument = (use: Use) => concrete(use.args[0] ?? literal(undefined))

const asyncArgument = async (fiber: Fiber, call: Use): Promise<boolean | undefined> => {
  const v = argument(call)
  if (v.kind === "promise" || (v.kind === "atom" && v.intrinsic === "external-promise")) return true
  if (v.kind === "heap" && v.type === "context") return false
  const { ts } = fiber.rt.program
  if (ts.isCallExpression(call.node) && call.node.arguments[0] !== undefined && (await fiber.rt.program.isPromiseType(call.node.arguments[0]))) return true
  return undefined
}

export const handlerStack = (boundaries: readonly string[]): string =>
  "[" +
  boundaries
    .map((name, i) => (name === "react:Suspense" ? "PendingBoundary(" + i + ")" : "RejectionBoundary(" + i + ")"))
    .reverse()
    .join(", ") +
  "]"

const identitySequence = (ids: Map<string, number>, uses: readonly Use[]): string => {
  const number = (value: Value) => {
    const key = valueKey(value)
    if (!ids.has(key)) ids.set(key, ids.size)
    return ids.get(key)!
  }
  return "[" + uses.map((use) => number(argument(use))).join(", ") + "]"
}

export const checkConcurrentUse = async (fiber: Fiber, evidence: DeepEvidence, opts: ReactTreeDeepOptions): Promise<void> => {
  const { rt } = fiber
  const label = rt.component.name
  const candidates = calls(fiber.renderEvents).filter(isUse)
  const uses = await filterAsync(candidates, async (call) => (await asyncArgument(fiber, call)) === true)
  const unresolved = await filterAsync(candidates, async (call) => (await asyncArgument(fiber, call)) === undefined)
  for (const site of unresolved) {
    for (const rule of [LIVELOCK, SUSPENSE, ERROR]) evidence.incomplete(rule, site.node, label, "React.use input has no resolved Context or Thenable protocol.")
  }
  if (!uses.length) return
  const handlers = handlerStack(fiber.boundaries)
  for (const site of uses) {
    const actual = argument(site)
    const prefix = site.suspension ?? fiber.state
    const settled = actual.kind === "promise" ? readSettlement(prefix, actual) : undefined
    // Settlement in the JS runtime can precede React's first observation.
    // Native then callbacks cannot mark an untracked promise in this render.
    const outcomes = ["WaitForThenable"]
    if (actual.kind !== "promise" || (settled ? settled.kind === "rejected" : actual.pending || actual.rejected || actual.resource !== undefined)) outcomes.push("UseRejection")
    if (actual.kind !== "promise" || (settled ? settled.kind === "fulfilled" : !actual.rejected)) outcomes.push("UseValue")
    const covered = (event: string) => "Covered(" + event + ", [" + outcomes.join(", ") + "], " + handlers + ")"
    await evidence.project(
      rt,
      opts,
      SUSPENSE,
      site.node,
      prefix,
      KERNEL,
      covered("WaitForThenable"),
      "A suspended promise read routes to a Suspense fallback in the mounted ancestor stack.",
      (inputs) => ({
        message: "React.use can suspend on this rendered path without an enclosing Suspense boundary.",
        counterexample: withInputs(`Render ${label} with an untracked promise -> ${site.node.getText()} suspends -> no ancestor renders its fallback.`, inputs),
      })
    )
    await evidence.project(rt, opts, ERROR, site.node, prefix, KERNEL, covered("UseRejection"), "A rejection cannot escape the modeled read and ancestor stack.", (inputs) => ({
      message: "A promise read by React.use can reject without an enclosing error boundary.",
      counterexample: withInputs(`The promise passed to ${site.node.getText()} rejects -> render throws the rejection -> no ancestor error boundary handles it.`, inputs),
    }))
  }
  for (const [i, site] of uses.entries()) {
    const fail = (reason: string) => evidence.incomplete(LIVELOCK, site.node, label, reason)
    if (unresolved.length) {
      fail("An unresolved use can change the promise slot order.")
      continue
    }
    if (!site.suspension) {
      fail("The initial render has no suspension prefix at this read.")
      continue
    }
    // An abandoned initial mount has no committed hook or compiler cache to
    // copy. Module bindings and any external work started before use survive.
    const retry = fork({ ...site.suspension, ...(fiber.state.work ? { work: fiber.state.work } : {}) })
    retry.stateSlots.clear()
    retry.stateReducers.clear()
    retry.stateLabels.clear()
    retry.refSlots.clear()
    retry.memoSlots.clear()
    retry.updates = []
    const retried = await render(rt, retry, fiber.view.args, fiber.closure)
    if (!retried.length) fail("No retry could be executed.")
    for (const next of retried) {
      const sequence = calls(next.state.events).filter(isUse)
      const thenables = await filterAsync(sequence, async (use) => (await asyncArgument(fiber, use)) === true)
      const match = thenables[i]
      if (!match?.suspension) {
        fail("The retry did not reach the corresponding promise slot.")
        continue
      }
      const through = sequence.slice(0, sequence.indexOf(match) + 1)
      if (await someAsync(through, async (use) => (await asyncArgument(fiber, use)) === undefined)) {
        fail("A retry read has an unresolved slot kind.")
        continue
      }
      if ([...match.suspension.gaps.keys()].some((key) => !site.suspension?.gaps.has(key))) {
        fail("Retrying the same render invokes unresolved work.")
        continue
      }
      const ids = new Map<string, number>()
      const before = identitySequence(ids, uses.slice(0, i + 1))
      const after = identitySequence(ids, thenables.slice(0, i + 1))
      const first = argument(site)
      const second = argument(match)
      if ([first, second].some((v) => v.kind !== "promise" && (v.kind !== "atom" || v.origin === "opaque"))) {
        evidence.incomplete(LIVELOCK, site.node, label, "The thenable identity depends on an opaque expression.")
        continue
      }
      const producers = [first, second].flatMap((v) => (v.kind === "atom" && v.intrinsic === "external-promise" ? [v] : []))
      if (producers.length && valueKey(first) !== valueKey(second)) {
        // An opaque call is assigned a symbolic result, not a proof of
        // allocation. Check both possible alias relations at this slot.
        for (const value of producers) {
          evidence.incomplete(LIVELOCK, value.producer ?? site.node, label, "The producer implementation is unavailable. Whether it allocates another promise on retry is unknown.")
        }
        await evidence.project(
          rt,
          opts,
          LIVELOCK,
          site.node,
          match.suspension,
          KERNEL,
          {
            proposition: `RetryRegardlessOfIdentity(${before}, ${after}, ${i})`,
            invariant: "A same-task retry which reaches the same ordinal thenable slot observes its original settlement independently of producer identity.",
          },
          `After the original thenable settles, a same-task retry at slot ${i + 1} observes its value or rejection for any promise the producer supplies. This assumes the retry reaches that slot.`,
          (inputs) => ({ message: "A replacement promise can suspend a settled retry slot.", counterexample: withInputs("React.use at slot " + (i + 1), inputs) })
        )
        continue
      }
      await evidence.project(
        rt,
        opts,
        LIVELOCK,
        site.node,
        match.suspension,
        KERNEL,
        `SettledRetryProgress(${before}, ${after}, ${i}) && RetrySlot(${before}, ${after}, ${i}) == SameThenable`,
        "A fresh retry after initial suspension supplies the same thenable identity at the same ordinal read slot, even after discarding uncommitted caches.",
        (inputs) => ({
          message: "The same-input retry supplies a new promise to React.use.",
          counterexample: withInputs(
            `slot ${i + 1} receives ${describeValue(first)} -> restart before commit -> receives a different ${describeValue(second)}. React can reuse the original thenable and discard the new work.`,
            inputs
          ),
        })
      )
    }
  }
}
