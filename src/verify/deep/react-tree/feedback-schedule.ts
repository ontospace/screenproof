import { flatMapAsync } from "../../../lang/ts/async"
import { connectHost, disconnectHost, type Attached } from "./commit-runtime"
import { planRefs, type RefPlan } from "./feedback-refs"
import { invoke } from "../../react/calls"
import { limitPaths } from "../../react/execute"
import { depsMatch } from "../../react/hooks"
import { applyBatch, withTask } from "../../react/lifecycle"
import { chain, describeValue, done, fork, loc, UNDEFINED, type HookEffect, type Outcome, type RunState, type Value } from "../../react/model"
import { activeDeferred } from "../../react/resources"
import { rerenderTree, type Fiber, type RootEnvironment, type TreePath } from "./runtime"
import { feedbackCause, type FeedbackStep } from "./feedback-trace"
import { dirtyStoreFibers } from "./zustand-model"

export interface Application {
  readonly fiber: Fiber
  readonly hook: HookEffect
  readonly cleanup: Value
}
export type Effects = ReadonlyMap<string, Application>
export interface FeedbackState {
  readonly attachments?: ReadonlyMap<string, Attached>
  readonly tree: TreePath
  readonly effects: Effects
  readonly state: RunState
}

const noopCleanup = (clean: Value) => clean.kind === "literal" && clean.value === undefined

export const runEffects = async (tree: TreePath, prior: Effects, previous?: FeedbackState): Promise<readonly Outcome<FeedbackState>[]> => {
  const next = fork(tree.state)
  next.updates = []
  next.events = []
  const rows = tree.postOrder.flatMap((entry) =>
    entry.kind === "fiber" && !entry.fiber.hidden ? entry.fiber.hooks.flatMap((hook) => (hook.role === "effect" ? [{ fiber: entry.fiber, hook }] : [])) : []
  )
  type Change = { readonly desired: Omit<Application, "cleanup">; readonly replaces?: Application }
  type Work = { readonly refs: RefPlan; readonly effects: Effects; readonly install: readonly Change[] }
  const earlier = new Map(previous?.tree.preOrder.map((entry, i) => [entry.kind === "host" ? entry.host.id : entry.fiber.id, i]))
  const later = new Map(tree.postOrder.map((entry, i) => [entry.kind === "host" ? entry.host.id : entry.fiber.id, i]))
  let work: readonly Outcome<Work>[] = await chain(await planRefs(next, tree, previous), async (path, refs) => done(path, { refs, effects: new Map(), install: [] }))
  for (const desired of rows) {
    const old = desired.fiber.reused ? prior.get(desired.hook.slot) : undefined
    work = limitPaths(
      await chain(work, async (state, current) => {
        // A skipped render does not schedule even an effect with no deps.
        // Conversely a remount runs setup even when its slot address repeats.
        const unchanged =
          !desired.fiber.reused || !old
            ? done(state, false)
            : !desired.fiber.rendered
              ? done(state, true)
              : old.hook.deps !== undefined && desired.hook.deps !== undefined
                ? await depsMatch(state, old.hook.deps, desired.hook.deps)
                : done(state, false)
        return await chain(unchanged, async (after, keep) =>
          done(
            after,
            keep && old !== undefined
              ? { ...current, effects: new Map([...current.effects, [desired.hook.slot, old]]) }
              : { ...current, install: [...current.install, { desired, ...(old === undefined ? {} : { replaces: old }) }] }
          )
        )
      }),
      desired.hook.node
    )
  }
  const stillMounted = new Set(rows.filter((row) => row.fiber.reused).map((row) => row.hook.slot))
  const dispose = async (state: RunState, work: Work, app: Application): Promise<readonly Outcome<Work>[]> => {
    state.effectOwner = app.hook.slot
    state.phase = "cleanup"
    state.fuel = 2500
    return noopCleanup(app.cleanup)
      ? done(state, work)
      : await chain(await invoke(app.fiber.rt, state, app.hook.frame, app.hook.node, app.cleanup, []), async (after) => done(after, work))
  }
  for (const phase of ["insertion", "layout", "passive"] as const) {
    work = limitPaths(
      await chain(work, async (state, current) => {
        let phaseWork: readonly Outcome<Work>[] = done(state, current)
        // Whole subtrees disappear in parent-first order. For retained
        // nodes, dependency cleanups and later setups run children first.
        const removed = [...prior.values()].filter((app) => !stillMounted.has(app.hook.slot) && app.hook.timing === phase)
        const deleted = [
          ...removed.map((app) => ({ id: app.fiber.id, site: app.hook.node, step: async (a: RunState, b: Work) => await dispose(a, b, app) })),
          ...(phase === "layout"
            ? current.refs.disconnect.map((binding) => ({
                id: binding.host!.id,
                site: binding.node,
                step: async (a: RunState, b: Work) => await chain(await disconnectHost(a, binding), async (after) => done(after, b)),
              }))
            : []),
        ].sort((a, b) => (earlier.get(a.id) ?? 0) - (earlier.get(b.id) ?? 0))
        for (const item of deleted) phaseWork = limitPaths(await chain(phaseWork, item.step), item.site)
        for (const { replaces: app } of current.install) {
          if (!app || app.hook.timing !== phase) continue
          phaseWork = limitPaths(await chain(phaseWork, async (a, b) => await dispose(a, b, app)), app.hook.node)
        }
        const setups = [...current.install.map((change) => change.desired), ...(phase === "layout" ? current.refs.connect : [])].sort(
          (a, b) => (later.get("hook" in a ? a.fiber.id : a.id) ?? 0) - (later.get("hook" in b ? b.fiber.id : b.id) ?? 0)
        )
        for (const desired of setups) {
          if (!("hook" in desired)) {
            phaseWork = limitPaths(
              await chain(
                phaseWork,
                async (a, b) =>
                  await chain(await connectHost(a, desired), async (after, binding) =>
                    done(after, binding ? { ...b, refs: { ...b.refs, keep: new Map(b.refs.keep).set(desired.id, binding) } } : b)
                  )
              ),
              desired.node.node
            )
            continue
          }
          const { fiber, hook } = desired
          if (hook.timing !== phase) continue
          phaseWork = limitPaths(
            await chain(phaseWork, async (a, b) => {
              a.effectOwner = hook.slot
              a.phase = "setup"
              a.fuel = 2500
              return await chain(await invoke(fiber.rt, a, hook.frame, hook.node, hook.callback, []), async (after, cleanup) =>
                done(after, { ...b, effects: new Map([...b.effects, [hook.slot, { ...desired, cleanup }]]) })
              )
            }),
            hook.node
          )
        }
        return phaseWork
      }),
      tree.root.component.node
    )
  }
  return await chain(work, async (state, current) => {
    state.effectOwner = undefined
    return done(state, { tree, state, effects: current.effects, attachments: current.refs.keep })
  })
}

interface BatchPath {
  readonly fibers: readonly Fiber[]
  readonly dirty: ReadonlySet<string>
  readonly updates: readonly FeedbackStep[]
}

const applyUpdates = async (current: FeedbackState): Promise<readonly Outcome<BatchPath>[]> => {
  const updates = [...current.state.updates]
  const initial = fork(current.state)
  let paths: readonly Outcome<BatchPath>[] = done(initial, { fibers: [], dirty: new Set(), updates: [] })
  for (const fiber of current.tree.fibers) {
    paths = limitPaths(
      await chain(paths, async (state, batch) => {
        state.stateSlots = new Map(fiber.state.stateSlots)
        state.stateReducers = new Map(fiber.state.stateReducers)
        state.memoSlots = new Map(fiber.state.memoSlots)
        state.refSlots = new Map(fiber.state.refSlots)
        state.stateLabels = new Map(fiber.state.stateLabels)
        state.updates = updates.filter((evt) => fiber.state.stateSlots.has(evt.slot))
        if (state.updates.length === 0) return done(state, { ...batch, fibers: [...batch.fibers, fiber] })
        state.fuel = 2500
        return await chain(await applyBatch(fiber.rt, state, false), async (next, applied) => {
          const changed = applied.changed.length > 0
          const labels = applied.changed.map((slot) => {
            const name = fiber.state.stateLabels.get(slot) ?? slot
            const old = fiber.state.stateSlots.get(slot) ?? UNDEFINED
            const present = next.stateSlots.get(slot) ?? UNDEFINED
            const causes = updates.filter((evt) => evt.slot === slot)
            const origins = causes.map((cause) => feedbackCause(current, cause))
            const locations = origins.map((origin) => origin.detail)
            const cause = origins.at(-1)
            const allocation = old.kind === "heap" && present.kind === "heap" && old.id !== present.id ? " (fresh identity)" : ""
            const detail = `${fiber.rt.component.name}.${name}: ${describeValue(old)} -> ${describeValue(present)}${allocation} [${[...new Set(locations)].join(", ")}]`
            return { detail, ...(cause ? { cause } : {}) }
          })
          return done(next, {
            fibers: [...batch.fibers, { ...fiber, state: fork(next) }],
            dirty: changed ? new Set([...batch.dirty, fiber.id]) : batch.dirty,
            updates: [...batch.updates, ...labels],
          })
        })
      }),
      fiber.rt.component.node
    )
  }
  return paths
}

export interface Tick extends FeedbackStep {
  readonly resumed?: boolean
  readonly next?: FeedbackState
}

export const tick = async (origin: RootEnvironment, current: FeedbackState): Promise<readonly Outcome<Tick>[]> => {
  return await chain(await dirtyStoreFibers(current.tree, fork(current.state)), async (state, storeDirty) => await advance(origin, { ...current, state }, storeDirty))
}

const advance = async (origin: RootEnvironment, current: FeedbackState, storeDirty: ReadonlySet<string>): Promise<readonly Outcome<Tick>[]> => {
  if (current.state.updates.length === 0 && storeDirty.size === 0) {
    const deferred = current.state.deferred.filter((item) => item.causal && activeDeferred(current.state, item))
    if (deferred.length === 0) return done(current.state, { detail: "No effects or state updates remain." })
    return await flatMapAsync(
      deferred,
      async (task) =>
        await chain(await withTask(current.state, task, "callback"), async (state) =>
          done(state, {
            next: { ...current, state },
            resumed: true,
            detail: `Resume ${task.description} at ${loc(task.node)}.`,
          })
        )
    )
  }
  return await chain(await applyUpdates(current), async (state, batch) => {
    const dirty = new Set([...batch.dirty, ...storeDirty])
    if (dirty.size === 0) {
      state.updates = []
      return done(state, { next: { ...current, state }, detail: "React bails out of unchanged queued values with Object.is." })
    }
    const prior = { ...current.tree, state, fibers: batch.fibers }
    return await chain(
      await rerenderTree(origin, prior, dirty),
      async (after, tree) =>
        await chain(await runEffects({ ...tree, state: after }, current.effects, current), async (next, view) =>
          done(next, {
            next: view,
            ...batch.updates[0],
            detail: [...batch.updates.map((row) => row.detail), ...[...storeDirty].map((id) => `Zustand selection changes at ${id}`)].join("; "),
          })
        )
    )
  })
}
