import { hostTarget } from "../../react/host-events"
import { dispatchReactEvent } from "../../react/event-dispatch"
import { heapKey, writeMember } from "../../react/bindings"
import { invoke } from "../../react/calls"
import { limitPaths } from "../../react/execute"
import {
  chain,
  describeValue,
  done,
  fork,
  fresh,
  literal,
  UNDEFINED,
  type Frame,
  type HookEffect,
  type Outcome,
  type RunState,
  type RuntimeEvent,
  type Value,
} from "../../react/model"
import { concrete } from "../../react/values"
import type { TsNode } from "../../ast-utils"
import { apiName, calls, type Fiber, type HostElement, type TreePath } from "./runtime"

export interface Stage {
  readonly kind: "insertion" | "layout" | "passive" | "attach" | "detach" | "cleanup"
  readonly node: TsNode
  readonly fiber: Fiber
  readonly events: readonly RuntimeEvent[]
  readonly incomplete?: string
  readonly outcome: "done" | "throw" | "await"
  readonly returned: Value
}
export interface Attached {
  readonly host?: HostElement
  readonly order: number
  readonly fiber: Fiber
  readonly node: TsNode
  readonly ref: Value
  readonly value: Value
  readonly cleanup?: Value
}
interface Setup {
  readonly order: number
  readonly fiber: Fiber
  readonly effect: HookEffect
  readonly cleanup: Value
}
interface Work {
  readonly attached: readonly Attached[]
  readonly setups: readonly Setup[]
  readonly stages: readonly Stage[]
}
export interface CommitPath extends Work {
  readonly state: RunState
}
const START: Work = { attached: [], setups: [], stages: [] }

export const isCallable = (value: Value): boolean => {
  const v = concrete(value)
  return v.kind === "function" || v.kind === "api" || v.kind === "resource" || v.kind === "setter"
}

const run = (
  state: RunState,
  work: Work,
  fiber: Fiber,
  node: TsNode,
  frame: Frame,
  kind: Stage["kind"],
  callback: Value,
  args: readonly Value[],
  finish: (work: Work, state: RunState, out: Stage) => Work
): readonly Outcome<Work>[] => {
  const from = state.events?.length ?? 0
  state.phase = kind === "detach" || kind === "cleanup" ? "cleanup" : "setup"
  const priorGaps = new Set(state.gaps.keys())
  const outputs = invoke(fiber.rt, state, frame, node, callback, args)
  return outputs.flatMap((out) => {
    const gap = [...out.state.gaps].find(([id]) => !priorGaps.has(id))?.[1]
    const stage: Stage = {
      ...(gap ? { incomplete: gap.reason } : {}),
      kind,
      node,
      fiber,
      events: out.state.events?.slice(from) ?? [],
      outcome: out.kind,
      returned: out.kind === "await" ? UNDEFINED : out.value,
    }
    return done(out.state, finish({ ...work, stages: [...work.stages, stage] }, out.state, stage))
  })
}

const attach = (state: RunState, work: Work, fiber: Fiber, node: TsNode, ref: Value, value: Value, host?: HostElement): readonly Outcome<Work>[] => {
  const binding = { fiber, node, value, order: work.stages.length, ...(host ? { host } : {}) }
  const target = concrete(ref)
  if (target.kind === "literal" && target.value == null) return done(state, work)
  if (target.kind === "heap") {
    const from = state.events?.length ?? 0
    state.phase = "setup"
    writeMember(state, target, "current", value, node)
    const stage: Stage = { kind: "attach", node, fiber, events: state.events?.slice(from) ?? [], outcome: "done", returned: UNDEFINED }
    return done(state, { ...work, attached: [...work.attached, { ...binding, ref: target }], stages: [...work.stages, stage] })
  }
  return run(state, work, fiber, node, fiber.rt.global, "attach", ref, [value], (next, _s, stage) => {
    const cleanup = isCallable(stage.returned) ? stage.returned : undefined
    return { ...next, attached: [...next.attached, { ...binding, ref, ...(cleanup === undefined ? {} : { cleanup }) }] }
  })
}

const attachHost = (state: RunState, work: Work, host: HostElement): readonly Outcome<Work>[] => {
  const ref = host.node.props.get("ref")
  if (ref === undefined || host.hidden) return done(state, work)
  const target = hostTarget(state, host.eventPath.at(-1)!)
  return attach(state, work, host.fiber, host.node.node, ref, target, host)
}

const runSetup = (state: RunState, work: Work, fiber: Fiber, effect: HookEffect): readonly Outcome<Work>[] =>
  run(state, work, fiber, effect.node, effect.frame, effect.timing ?? "passive", effect.callback, [], (next, _s, stage) =>
    stage.outcome === "done" ? { ...next, setups: [...next.setups, { fiber, effect, order: work.stages.length, cleanup: stage.returned }] } : next
  )

const runHandle = (state: RunState, work: Work, fiber: Fiber, hook: ReturnType<typeof calls>[number]): readonly Outcome<Work>[] => {
  const [ref, compute] = hook.args
  if (ref === undefined || compute === undefined) return done(state, work)
  const target = concrete(ref)
  if (target.kind === "literal" && target.value == null) return done(state, work)
  const created = run(state, work, fiber, hook.node, hook.frame, "layout", compute, [], (prior) => prior)
  return chain(created, (s, next) => {
    const stage = next.stages.at(-1)!
    return stage.outcome === "done" ? attach(s, next, fiber, hook.node, ref, stage.returned) : done(s, next)
  })
}

const runFiberPhase = (state: RunState, work: Work, fiber: Fiber, phase: "insertion" | "layout" | "passive"): readonly Outcome<Work>[] => {
  if (fiber.hidden) return done(state, work)
  const locals = fiber.hooks.filter((h) => h.role === "effect" && h.timing === phase)
  const handles = phase === "layout" ? calls(fiber.renderEvents).filter((c) => apiName(c.target) === "react:useImperativeHandle") : []
  const operations = [
    ...locals.map((h) => ({ node: h.node, step: (s: RunState, w: Work) => runSetup(s, w, fiber, h) })),
    ...handles.map((h) => ({ node: h.node, step: (s: RunState, w: Work) => runHandle(s, w, fiber, h) })),
  ]
  // The shared evaluator emits hooks in evaluation order, including local custom hooks.
  const eventIndex = (node: TsNode) => fiber.renderEvents.findIndex((event) => event.kind === "call" && event.node === node)
  operations.sort((a, b) => eventIndex(a.node) - eventIndex(b.node))
  return operations.reduce<readonly Outcome<Work>[]>((paths, item) => limitPaths(chain(paths, item.step), item.node), done(state, work))
}

export const mountTree = (path: TreePath): readonly Outcome<CommitPath>[] => {
  let work: readonly Outcome<Work>[] = done(fork(path.state), START)
  for (const phase of ["insertion", "layout", "passive"] as const) {
    for (const entry of path.postOrder) {
      const node = entry.kind === "host" ? entry.host.node.node : entry.fiber.rt.component.node
      work = limitPaths(
        chain(work, (state, prior) => {
          if (entry.kind === "fiber") return runFiberPhase(state, prior, entry.fiber, phase)
          return phase === "layout" ? attachHost(state, prior, entry.host) : done(state, prior)
        }),
        node
      )
    }
  }
  return chain(work, (state, current) => done(state, { state, ...current }))
}

const detach = (state: RunState, work: Work, attached: Attached): readonly Outcome<Work>[] => {
  const target = concrete(attached.ref)
  if (target.kind === "heap") {
    const from = state.events?.length ?? 0
    state.phase = "cleanup"
    writeMember(state, target, "current", literal(null), attached.node)
    const stage: Stage = {
      kind: "detach",
      node: attached.node,
      fiber: attached.fiber,
      events: state.events?.slice(from) ?? [],
      outcome: "done",
      returned: UNDEFINED,
    }
    return done(state, { ...work, stages: [...work.stages, stage] })
  }
  return run(
    state,
    work,
    attached.fiber,
    attached.node,
    attached.fiber.rt.global,
    "detach",
    attached.cleanup ?? attached.ref,
    attached.cleanup === undefined ? [literal(null)] : [],
    (next) => next
  )
}

// The update scheduler uses the very same object, callback and cleanup
// semantics as a full mount. A change of ref does not replace a host node.
export const connectHost = (state: RunState, host: HostElement): readonly Outcome<Attached | undefined>[] => {
  state.effectOwner = undefined
  return chain(attachHost(state, START, host), (next, work) => {
    const fault = work.stages.find((s) => s.outcome !== "done")
    return fault ? [{ kind: "throw", state: next, value: fault.returned }] : done(next, work.attached[0])
  })
}
export const disconnectHost = (state: RunState, record: Attached): readonly Outcome<void>[] => {
  state.effectOwner = undefined
  return chain(detach(state, START, record), (next, work) => {
    const fault = work.stages.find((s) => s.outcome !== "done")
    return fault ? [{ kind: "throw", state: next, value: fault.returned }] : done(next, undefined)
  })
}

export const unmountTree = (path: TreePath, mounted: CommitPath): readonly Outcome<CommitPath>[] => {
  let work: readonly Outcome<Work>[] = done(fork(mounted.state), { ...mounted, stages: [] })
  const release = (attached: Attached) => {
    work = limitPaths(
      chain(work, (s, current) => detach(s, current, attached)),
      attached.node
    )
  }
  const cleanup = (row: Setup) => {
    if (row.cleanup.kind === "literal" && row.cleanup.value === undefined) return
    work = limitPaths(
      chain(work, (s, current) => run(s, current, row.fiber, row.effect.node, row.effect.frame, "cleanup", row.cleanup, [], (next) => next)),
      row.effect.node
    )
  }
  // React deletion descends only after a fiber's insertion and layout
  // cleanups. A host ref detaches on visiting its host, which can precede
  // a nested child's layout cleanup. Imperative handles are layout hooks.
  for (const entry of path.preOrder) {
    if (entry.kind === "host") {
      for (const item of mounted.attached) if (item.host === entry.host) release(item)
      continue
    }
    const setups = mounted.setups.filter((row) => row.fiber === entry.fiber)
    for (const row of setups) if (row.effect.timing === "insertion") cleanup(row)
    const layout = [...setups.filter((row) => row.effect.timing === "layout"), ...mounted.attached.filter((row) => row.host === undefined && row.fiber === entry.fiber)].sort(
      (a, b) => a.order - b.order
    )
    for (const item of layout) {
      if ("effect" in item) cleanup(item)
      else release(item)
    }
  }
  for (const fiber of path.fibers) {
    for (const row of mounted.setups) if (row.fiber === fiber && row.effect.timing === "passive") cleanup(row)
  }
  return chain(work, (state, current) => done(state, { state, ...current }))
}

export const withHostEvent = (host: HostElement, key: string, handler: Value, state: RunState): readonly Outcome<Value>[] =>
  host.hidden || !isCallable(handler) ? [] : dispatchReactEvent(state, host.eventPath, key, true)

export const refAddress = (id: string): string => heapKey(id, "current")
export const refValue = (state: RunState, id: string): Value => state.heap.get(refAddress(id)) ?? UNDEFINED

export const traceText = (stage: Stage): string =>
  `${stage.fiber.rt.component.name} ${stage.kind}${stage.outcome === "done" ? "" : ` -> ${stage.outcome} ${describeValue(stage.returned)}`}`

export const newSubscriptionListener = (state: RunState): Value => ({ kind: "api", name: `host:listener:${fresh(state, "consumer")}` })
