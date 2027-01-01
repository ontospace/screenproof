import { isCallable } from "./commit-runtime"
import type { Phase, Value } from "../../react/model"
import { concrete } from "../../react/values"

export interface CommitAccess {
  readonly id: number
  readonly phase: "render" | "insertion" | "layout" | "passive"
  readonly access: "read" | "publish" | "clear"
}

const phases = {
  render: "0",
  insertion: "1 + PhaseRank(Mutation)",
  layout: "1 + PhaseRank(LayoutSetup)",
  passive: "1 + PhaseRank(PassiveSetup)",
} as const

/** Entry order within a phase is the actual postorder traversal. Unroll
 * the slot transfer instead of relying on a solver's recursion fuel. */
export const lowerCommitRead = (events: readonly CommitAccess[], target: number, initialized: boolean, probe = false): string => {
  let vars = "var s0 := Cell(" + initialized + ", false, false, 0, true); "
  let i = 0
  for (const event of events) {
    const step = event.access === "read" ? "Inspect(" + event.id + ")" : event.access === "publish" ? "Publish" : "Clear"
    vars += "var s" + (i + 1) + " := Advance(s" + i + ", " + target + ", " + phases[event.phase] + ", " + step + "); "
    ++i
  }
  return vars + (probe ? "ObservedAbsent(s" : "PublishedByRead(s") + i + ")"
}

export const workFrame = (phase: Phase): string => {
  switch (phase) {
    case "module":
    case "callback":
    case "after-unmount":
      return "IdleFrame"
    case "cleanup":
      return "EffectCleanup"
    case "setup":
      return "Committing"
    default:
      return "Rendering"
  }
}

export const refReturn = (value: Value): string | undefined => {
  const v = concrete(value)
  if (isCallable(v)) return "CallbackResult"
  switch (v.kind) {
    case "literal":
      return v.value === undefined ? "VoidResult" : "ScalarResult"
    case "heap":
    case "jsx":
      return "ObjectResult"
    case "promise":
      return "PromiseResult"
    default:
      return undefined
  }
}
