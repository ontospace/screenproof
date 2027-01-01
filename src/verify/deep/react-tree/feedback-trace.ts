import type { TsNode } from "../../ast-utils"
import { line, type SetterEvent } from "../../react/model"
import { concrete } from "../../react/values"
import type { FeedbackState } from "./feedback-schedule"
import { sourcePath, type Fiber } from "./runtime"

const site = (node: TsNode): string => `${sourcePath(node)}:${line(node)}`

// A setter in a parent closure can be reached through a child prop. Report
// the executed call in the effect and retain the setter in the same trace.
export const feedbackCause = (state: FeedbackState, update: SetterEvent) => {
  const application = update.owner === undefined ? undefined : state.effects.get(update.owner)
  if (!application) return { location: update.node, detail: site(update.node), path: state.tree.root.component.name }
  const callback = concrete(application.hook.callback)
  const inCallback = (node: TsNode) =>
    callback.kind === "function" && callback.node.getSourceFile() === node.getSourceFile() && node.pos >= callback.node.pos && node.end <= callback.node.end
  const location = inCallback(update.node) ? update.node : update.caller && inCallback(update.caller) ? update.caller : application.hook.node
  const names: string[] = []
  for (let fiber: Fiber | undefined = application.fiber; fiber; fiber = fiber.parent) names.unshift(fiber.rt.component.name)
  const detail = location === update.node ? site(location) : `${site(location)} -> ${site(update.node)}`
  return { location, detail, path: names.join(" -> ") }
}

export interface FeedbackStep {
  readonly detail: string
  readonly cause?: ReturnType<typeof feedbackCause>
}

// A repeated state may contain several pending updates, including writes
// React will bail out of. Attribute the loop to an actual changed slot.
export const feedbackSite = (state: FeedbackState, cycle: readonly FeedbackStep[]) =>
  cycle.find((step) => step.cause !== undefined)?.cause ?? { location: state.tree.root.component.node, path: state.tree.root.component.name }
