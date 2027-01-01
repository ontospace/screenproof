import { forEachAsync } from "../../lang/ts/async"
import { FOCUS_BODY, FOCUS_BROWSER, type FocusLifecycleState, type FocusLifecycleStep } from "../../check/focus/lifecycle"
import { FocusCommit, emptySnapshot, type Renderer, type Snapshot } from "./commit"
import { active, isInside } from "./dom"
import { actions, perform } from "./events"
import { snapshotKey } from "./identity"
import { FocusLimit, FocusUnsupported, siteOf, type SourceLocation } from "./runtime"

interface ExploreOptions {
  readonly maxStates: number
  readonly signal?: AbortSignal
  readonly deadline: number
}
export interface FocusExploration {
  readonly initial: readonly FocusLifecycleStep[]
  readonly states: readonly FocusLifecycleState[]
  readonly steps: readonly FocusLifecycleStep[]
  readonly sites: ReadonlyMap<string, SourceLocation>
}

const observable = (snapshot: Pick<Snapshot, "state" | "view">, id: number): FocusLifecycleState => {
  const { state, view } = snapshot
  const activeSites = state.activation.flatMap((scope) => {
    const overlay = view.overlays.get(scope)
    if (!overlay || !active(view, state, overlay)) return []
    return [
      {
        id: overlay.id,
        site: overlay.site.id,
        ...(overlay.parent === undefined ? {} : { parent: overlay.parent }),
        mode: overlay.driver === "html" ? (state.dialogs.get(scope)?.mode ?? overlay.mode) : overlay.mode,
        browserManaged: overlay.driver === "html",
        opener: state.openers.get(scope) ?? FOCUS_BODY,
        containsFocus: isInside(view, state.focus, overlay.id),
      },
    ]
  })
  return { id, focus: state.focus, focusLabel: view.hosts.get(state.focus)?.label ?? (state.focus === FOCUS_BROWSER ? "browser chrome" : "document"), active: activeSites }
}

const fuel = (options: ExploreOptions): { tick: () => void } => {
  let operations = 0
  const tick = (): void => {
    if (options.signal?.aborted) throw new FocusLimit("Focus analysis was cancelled.")
    if (++operations > 12_000) throw new FocusLimit("A focus transition exceeded its 12,000-operation bound.")
    if ((operations === 1 || (operations & 127) === 0) && Date.now() >= options.deadline) throw new FocusLimit("Focus analysis reached its time limit.")
  }
  return { tick }
}

const reason = (error: unknown): string => {
  if (error instanceof FocusUnsupported || error instanceof FocusLimit) return error.message
  if (error instanceof RangeError) return "Focus traversal exceeded the runtime stack bound."
  throw error
}

export const exploreFocus = async (renderers: readonly { readonly source: Renderer; readonly label: string }[], options: ExploreOptions): Promise<FocusExploration> => {
  const initial: FocusLifecycleStep[] = []
  const states: FocusLifecycleState[] = []
  const steps: FocusLifecycleStep[] = []
  const sites = new Map<string, SourceLocation>()
  const queue: { readonly snapshot: Snapshot; readonly id: number; readonly source: Renderer; readonly variant: number }[] = []
  const unique = new Map<string, number>()
  const enqueue = (snapshot: Snapshot, source: Renderer, variant: number): number => {
    for (const overlay of snapshot.view.overlays.values()) sites.set(overlay.site.id, overlay.site)
    const key = JSON.stringify([variant, snapshotKey(snapshot)])
    const old = unique.get(key)
    if (old !== undefined) return old
    if (states.length >= options.maxStates) throw new FocusLimit(`Focus analysis reached its ${options.maxStates}-state bound.`)
    const id = states.length
    unique.set(key, id)
    states.push(observable(snapshot, id))
    queue.push({ snapshot, id, source, variant })
    return id
  }
  await forEachAsync(renderers, async ({ source, label }, variant) => {
    const step: FocusLifecycleStep = { from: -1, event: label, action: "initial" }
    try {
      const commit = new FocusCommit(source, emptySnapshot(), fuel(options))
      initial.push({ ...step, to: enqueue(await commit.settle(true), source, variant) })
    } catch (error) {
      initial.push({ ...step, reason: reason(error) })
    }
  })
  for (const { snapshot, id, source, variant } of queue) {
    if (options.signal?.aborted || Date.now() >= options.deadline) {
      steps.push({
        from: id,
        action: "environment",
        event: "exploration interrupted",
        reason: options.signal?.aborted ? "Focus analysis was cancelled." : "Focus analysis reached its time limit.",
      })
      break
    }
    if (snapshot.view.opaque.length > 0) {
      for (const opaque of snapshot.view.opaque) {
        const where = siteOf(opaque.at)
        steps.push({ from: id, action: "environment", event: "opaque rendered subtree", reason: `${where.file}:${where.line} ${opaque.reason}` })
      }
      continue
    }
    const commit = new FocusCommit(source, snapshot, fuel(options))
    const legal = actions(commit.runtime("event"), commit.listeners)
    for (const action of legal) {
      const edge: FocusLifecycleStep = { from: id, event: action.event, action: action.action }
      try {
        const draft = new FocusCommit(source, snapshot, fuel(options))
        await perform(draft.runtime("event"), draft.listeners, action, source.at, async () => {
          await draft.settle()
          return draft.runtime("event")
        })
        const next = await draft.settle()
        const intermediate = draft.focusMoves.length > 1 ? draft.focusMoves.slice(0, -1).map((move) => observable(move, -1)) : undefined
        steps.push({ ...edge, to: enqueue(next, source, variant), ...(intermediate ? { intermediate } : {}) })
      } catch (error) {
        steps.push({ ...edge, reason: reason(error) })
      }
    }
  }
  return { initial, states, steps, sites }
}
