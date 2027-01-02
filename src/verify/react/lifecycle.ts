import { mapAsync, reduceAsync } from "../../lang/ts/async"
import type { TsNode } from "../ast-utils"
import { functionValue, readMember, typedInput } from "./bindings"
import { invoke } from "./calls"
import { executeFunction, limitPaths, scheduleAwait } from "./execute"
import { depsMatch } from "./hooks"
import { initializeModule } from "./imports"
import {
  atom,
  chain,
  createState,
  done,
  fork,
  fresh,
  gap,
  loc,
  sequence,
  UNDEFINED,
  type Deferred,
  type FnValue,
  type HookEffect,
  type Outcome,
  type RunState,
  type Runtime,
  type Value,
} from "./model"
import { activeDeferred, finishOneShot } from "./resources"
import { calc, choose, concrete, knownSame, substitute } from "./values"

export interface Installed {
  readonly effect: HookEffect
  readonly cleanup: Value
  readonly owner: string
}
export interface Rendered {
  readonly output: Value
  readonly args: readonly Value[]
}
export interface Committed extends Rendered {
  readonly installed: ReadonlyMap<string, Installed>
}
export interface CommittedOutcome {
  readonly state: RunState
  readonly commit: Committed
}

import { sliceModule } from "./module-slice"
export const initialize = async (rt: Runtime): Promise<readonly Outcome<void>[]> => {
  const file = rt.component.node.getSourceFile()
  const state = createState()
  state.work = rt.work ?? { remaining: rt.options.maxStateCells ?? 1_000_000, signal: rt.options.signal }
  return await initializeModule(rt, state, file, await sliceModule(rt, file, [rt.component], "rootComponent" in rt.options))
}

export const componentArguments = async (rt: Runtime, revisionId: number): Promise<readonly Value[]> =>
  await mapAsync(rt.component.fn.parameters, async (param, i) => {
    const { ts, checker } = rt.program
    const type = await checker.getTypeAtLocation(param.name)
    const missing = param.type !== undefined && (type.flags & ts.TypeFlags.Any) !== 0 && ts.isTypeReferenceNode(param.type)
    const label = ts.isIdentifier(param.name) ? param.name.text : "props"
    const revision = revisionId === 0 ? "" : `next${revisionId}:`
    return await typedInput(rt, param.name, `${revision}props:${loc(rt.component.node)}:${i}`, revision + label, missing ? "opaque" : "reactive")
  })

export const render = async (rt: Runtime, s: RunState, args?: readonly Value[], closure?: FnValue, resume = false): Promise<readonly Outcome<Rendered>[]> => {
  if (s.inputRevision !== undefined) {
    s.priorRender = { hooks: s.hooks, effects: s.effects, ...(s.view ? { view: s.view } : {}) }
    if (args === undefined) s.inputRevision++
  } else s.inputRevision = 0
  s.phase = "render"
  s.compilerCacheIndex = 0
  s.resumeRender = resume
  s.effectOwner = undefined
  s.hooks = []
  s.effects = []
  s.contexts = []
  s.contextFaults = new Set()
  s.contextControls = new Set()
  s.stores = []
  s.refWrites = []
  s.observed = []
  s.fuel = 2500
  const parameters = args ?? (await componentArguments(rt, s.inputRevision))
  return await chain(await executeFunction(rt, s, closure ?? functionValue(s, rt.component.fn, rt.global, rt.component.name), parameters), async (a, output) => {
    a.view = output
    return done(a, { output, args: parameters })
  })
}

// React 19.2 ReactFiberHooks.renderWithHooksAgain allows 25 rerenders
// before throwing. Render-phase updates retry before any effects commit,
// including updates whose next value is Object.is-equal to the old state.
export const RERENDER_LIMIT = 25
export const renderUntilCommit = async (rt: Runtime, s: RunState, args?: readonly Value[], attempt = 0): Promise<readonly Outcome<Rendered>[]> => {
  return await chain(await render(rt, s, args, undefined, attempt > 0), async (current, view) => {
    const pending = current.updates.find((u) => u.phase === "render" || u.phase === "memo")
    if (!pending) return done(current, view)
    if (attempt >= RERENDER_LIMIT) {
      rt.onRenderLimit?.(current, pending)
      return []
    }
    return limitPaths(await chain(await applyBatch(rt, current, false), async (next) => await renderUntilCommit(rt, next, view.args, attempt + 1)), pending.node)
  })
}

const cleanupEffect = async (rt: Runtime, s: RunState, row: Installed): Promise<readonly Outcome<Value>[]> => {
  s.phase = "cleanup"
  s.effectOwner = row.owner
  s.retiredEffects.set(row.owner, row.effect.slot)
  if (row.cleanup.kind === "literal" && row.cleanup.value === undefined) return done(s, UNDEFINED)
  return await invoke(rt, s, row.effect.frame, row.effect.node, row.cleanup, [])
}

const setup = async (rt: Runtime, s: RunState, effect: HookEffect, owner: string): Promise<readonly Outcome<Value>[]> => {
  s.phase = "setup"
  s.effectOwner = owner
  const results = await invoke(rt, s, effect.frame, effect.node, effect.callback, [])
  return await chain(results, async (a, cleanup) => {
    if (cleanup.kind === "literal" && cleanup.value === undefined) return done(a, cleanup)
    if (cleanup.kind === "function" || cleanup.kind === "api" || cleanup.kind === "resource") return done(a, cleanup)
    if (cleanup.kind === "promise") gap(a, effect.node, "an async effect returns a promise instead of a cleanup", "react/strict-mode-idempotency")
    else gap(a, effect.node, "effect return value has no resolved cleanup contract", "react/strict-mode-idempotency")
    return done(a, UNDEFINED)
  })
}

export const commit = async (rt: Runtime, s: RunState, rendered: Rendered, prior: ReadonlyMap<string, Installed> = new Map()): Promise<readonly Outcome<Committed>[]> => {
  const effects = s.effects.filter((e) => e.role === "effect")
  const collect = async (a: RunState, row: HookEffect) => {
    const before = prior.get(row.slot)
    const unchanged = before?.effect.deps !== undefined && row.deps !== undefined ? await depsMatch(a, before.effect.deps, row.deps) : done(a, false)
    return await chain(unchanged, async (b, keep) => done(b, { row, before, keep }))
  }
  return await chain(await sequence(s, effects, collect), async (a, rows) => {
    const installed = new Map(rows.flatMap((e) => (e.keep && e.before !== undefined ? [[e.row.slot, e.before] as const] : [])))
    let paths = done(a, installed)
    const desired = new Set(effects.map((e) => e.slot))
    const removed = [...prior.values()].filter((e) => !desired.has(e.effect.slot))
    for (const timing of ["insertion", "layout", "passive"] as const) {
      const active = rows.filter((e) => !e.keep && e.row.timing === timing)
      const displaced = [...removed.filter((e) => e.effect.timing === timing), ...active.flatMap((e) => (e.before === undefined ? [] : [e.before]))]
      // React disposes changed effects of a phase before starting their replacements.
      for (const old of displaced)
        paths = limitPaths(await chain(paths, async (b, current) => await chain(await cleanupEffect(rt, b, old), async (c) => done(c, current))), old.effect.node)
      for (const { row } of active)
        paths = limitPaths(
          await chain(paths, async (b, current) => {
            const owner = fresh(b, row.slot)
            return await chain(await setup(rt, b, row, owner), async (c, cleanup) => done(c, new Map([...current, [row.slot, { effect: row, cleanup, owner }]])))
          }),
          row.node
        )
    }
    return await chain(paths, async (b, next) => {
      b.effectOwner = undefined
      return done(b, { ...rendered, installed: next })
    })
  })
}

export const unmount = async (rt: Runtime, s: RunState, c: Committed): Promise<readonly Outcome<Value>[]> => {
  s.phase = "cleanup"
  s.trace.push("unmount")
  let paths = done(s, UNDEFINED)
  for (const effect of c.installed.values()) paths = limitPaths(await chain(paths, async (a) => await cleanupEffect(rt, a, effect)), effect.effect.node)
  return paths
}

export const runTask = async (s: RunState, task: Deferred, phase: "callback" | "after-unmount"): Promise<readonly Outcome<Value>[]> => {
  const index = s.deferred.indexOf(task)
  if (index >= 0) s.deferred.splice(index, 1)
  if (!activeDeferred(s, task)) return done(s, UNDEFINED)
  s.phase = phase
  s.effectOwner = task.owner
  s.transitionOrigin = task.transitionOrigin
  s.transitionScope = undefined
  s.events?.push({
    kind: "resume",
    node: task.node,
    phase,
    ...(task.transitionOrigin === undefined ? {} : { transitionOrigin: task.transitionOrigin }),
  })
  s.trace.push(`${task.description} resumes at ${loc(task.node)}`)
  finishOneShot(s, task)
  return (await task.run(s)).flatMap((out) => {
    if (out.kind === "await") {
      scheduleAwait(out.state, out)
      return done(out.state, UNDEFINED)
    }
    return [out]
  })
}

export interface BatchResult {
  readonly changed: readonly string[]
}
export interface QueueComparison {
  readonly comparisons: readonly { readonly slot: string; readonly site: TsNode; readonly actual: Value; readonly sequential: Value }[]
}

/** Apply React's ordered replacement/updater queue. The second queue replay changes only stale value updates. */
export function applyBatch(rt: Runtime, s: RunState, compare: true, dropRenderUpdates?: boolean): Promise<readonly Outcome<QueueComparison>[]>
export function applyBatch(rt: Runtime, s: RunState, compare: false, dropRenderUpdates?: boolean): Promise<readonly Outcome<BatchResult>[]>
export async function applyBatch(rt: Runtime, s: RunState, compare: boolean, dropRenderUpdates = false): Promise<readonly Outcome<BatchResult | QueueComparison>[]> {
  s.phase = "updater"
  const updates = s.updates.filter((u) => !dropRenderUpdates || u.phase !== "render")
  s.updates = []
  const before = new Map(s.stateSlots)
  const last = new Map<string, TsNode>()
  let paths = done(s, new Map(s.stateSlots))
  for (const update of updates) {
    last.set(update.slot, update.node)
    paths = limitPaths(
      await chain(paths, async (a, sequential) => {
        const prev = a.stateSlots.get(update.slot) ?? UNDEFINED
        const hypothesis = sequential.get(update.slot) ?? UNDEFINED
        const next = concrete(update.value)
        const reducer = a.stateReducers.get(update.slot)
        const actual =
          reducer !== undefined
            ? await invoke(rt, a, rt.global, update.node, reducer, [prev, next])
            : next.kind === "function" || next.kind === "api"
              ? await invoke(rt, a, rt.global, update.node, next, [prev])
              : done(a, next)
        return await chain(actual, async (b, actualValue) => {
          b.stateSlots.set(update.slot, concrete(actualValue))
          if (!compare) return done(b, sequential)
          const simulation = fork(b)
          const alternative =
            reducer !== undefined
              ? await invoke(rt, simulation, rt.global, update.node, reducer, [hypothesis, next])
              : next.kind === "function" || next.kind === "api"
                ? knownSame(prev, hypothesis) === true
                  ? done(simulation, actualValue)
                  : await invoke(rt, simulation, rt.global, update.node, next, [hypothesis])
                : done(
                    simulation,
                    concrete(
                      await substitute(
                        update.value,
                        update.slot,
                        hypothesis,
                        async (source, path) => await reduceAsync(path, async (base, key) => await readMember(rt, simulation, base, key, update.node), source)
                      )
                    )
                  )
          return await chain(alternative, async (c, altValue) => {
            const merged = fork(b)
            const changedHeap = [...b.heap].some(([key, value]) => c.heap.get(key) !== value)
            const changedEnv = [...b.env].some(([key, value]) => c.env.get(key) !== value)
            if (changedHeap || changedEnv || c.resources.size !== b.resources.size || c.deferred.length !== b.deferred.length || c.updates.length !== b.updates.length)
              gap(merged, update.node, "hypothetical updater has externally visible effects", "react/lost-updates")
            merged.nextId = Math.max(b.nextId, c.nextId)
            for (const [key, value] of c.heap) if (!merged.heap.has(key)) merged.heap.set(key, value)
            merged.choices = new Map(c.choices)
            merged.gaps = new Map([...c.gaps, ...merged.gaps])
            return done(merged, new Map([...sequential, [update.slot, concrete(altValue)]]))
          })
        })
      }),
      update.node
    )
  }
  // The property compares the two final values. React's later bailout
  // cannot affect those results. Quantify over both outcomes in one query,
  // including replacements that leave the old value unchanged.
  if (compare)
    return await chain(paths, async (a, sequential) =>
      done(a, {
        comparisons: [...last].flatMap(([slot, site]) => {
          const actual = a.stateSlots.get(slot)
          const wanted = sequential.get(slot)
          return actual !== undefined && wanted !== undefined ? [{ slot, site, actual, sequential: wanted }] : []
        }),
      })
    )
  return await chain(paths, async (a) => {
    let differences = done(a, [] as readonly string[])
    for (const [slot, site] of last) {
      differences = limitPaths(
        await chain(
          differences,
          async (b, changed) =>
            await chain(choose(b, calc("same", before.get(slot) ?? UNDEFINED, b.stateSlots.get(slot) ?? UNDEFINED)), async (c, same) =>
              done(c, same ? changed : [...changed, slot])
            )
        ),
        site
      )
    }
    return await chain(differences, async (b, changed) => done(b, { changed }))
  })
}

export const withTask = async (state: RunState, task: Deferred, phase: "callback" | "after-unmount") => await runTask(fork(state), task, phase)
export const eventInput = (node: TsNode): Value => atom(`event:${loc(node)}`, "event argument", "input")
export const refProbe = async (rt: Runtime, s: RunState, ref: Value, n: TsNode): Promise<Value> => await readMember(rt, s, ref, "current", n)
