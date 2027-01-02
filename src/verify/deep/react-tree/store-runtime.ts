import { eventKeys, dispatchReactEvent } from "../../react/event-dispatch"
import { compareSnapshots, observeHeapWrites, pairedSnapshots, pureRead } from "./store-observation"
import { replayValue } from "../../react/scalar-domains"
import { runTreePass } from "./pass"
import { type DeepEvidence, withInputs } from "./evidence"
import { apiName, calls, exportedFunctions, sourcePath, symbolicArgs, type Fiber, type TreePath } from "./runtime"
import { isCallable, mountTree, newSubscriptionListener } from "./commit-runtime"
import { setRegistrations } from "./host"
import { lowerMembershipCycle, callbackKind, publications, type Inventory } from "./store-composition"
import { ProjectionValues } from "./projection-values"
import { reachableHeap } from "./reducer-model"
import { invoke } from "../../react/calls"
import { chain, describeValue, done, fork, line, UNDEFINED, type Frame, type Outcome, type Resource, type RunState, type Value } from "../../react/model"
import { calc, hasOpaque, knownSame, valueKey } from "../../react/values"
import type { ReactTreeCheckResult, ReactTreeDeepOptions, ReactTreeSourceFile } from "./index"
import { ASYNC_BOUND, exploreAsync } from "./async-paths"
import { nativeEvent, nativeListener } from "./native-events"

const SNAPSHOT = "react-sync-store-unstable-snapshot"
const SUBSCRIBE = "react-sync-store-subscribe-leak"
const NOTIFY = "react-sync-store-silent-mutation"
const SSR = "react-sync-store-missing-server-snapshot"
const COMMIT = "react-sync-store-commit-write"
const ACTION_LIMIT = 80
type StoreHook = ReturnType<typeof calls>[number]
type AddressSet = ReadonlySet<string>
type StoreContext = {
  readonly fiber: Fiber
  readonly hook: StoreHook
  readonly evidence: DeepEvidence
  readonly opts: ReactTreeDeepOptions
}

const gapsSince = (before: RunState, after: RunState): string[] => [...after.gaps].flatMap(([key, row]) => (before.gaps.has(key) ? [] : [row.reason]))

const readSnapshot = async (ctx: StoreContext, initial: RunState, reader: Value): Promise<readonly Outcome<Value>[]> => {
  const state = fork(initial)
  state.phase = "snapshot"
  state.fuel = 2500
  return await invoke(ctx.fiber.rt, state, ctx.hook.frame, ctx.hook.node, reader, [])
}

const incomplete = (ctx: StoreContext, code: string, reason: string): void => ctx.evidence.incomplete(code, ctx.hook.node, ctx.fiber.rt.component.name, reason)

const checkTwoReads = async (ctx: StoreContext, initial: RunState, reader: Value, label: string): Promise<void> => {
  const { evidence, hook, fiber, opts } = ctx
  if (!isCallable(reader)) {
    incomplete(ctx, SNAPSHOT, `${label} has no resolved function body.`)
    return
  }
  const results = await chain(
    await readSnapshot(ctx, initial, reader),
    async (s, first) => await chain(await readSnapshot(ctx, s, reader), async (next, second) => done(next, [first, second] as const))
  )
  for (const out of results) {
    const gaps = gapsSince(initial, out.state)
    if (out.kind !== "done" || gaps.length > 0 || out.value.some(hasOpaque)) {
      incomplete(ctx, SNAPSHOT, gaps[0] ?? `${label} did not complete two modeled reads.`)
      continue
    }
    const [first, second] = out.value
    const detail = `${label} returns the same Object.is value across consecutive reads without an intervening writer.`
    const describe = (inputs: string) => ({
      message: `${label} returns a different value on consecutive reads of the same quiescent store.`,
      counterexample: withInputs(`Object.is(${describeValue(first)}, ${describeValue(second)}) = false`, inputs),
    })
    if (knownSame(first, second) === undefined) await evidence.obligation(fiber.rt, opts, SNAPSHOT, hook.node, out.state, calc("!", calc("same", first, second)), detail, describe)
    else {
      const labels = new ProjectionValues()
      const goal = "StablePair(" + labels.token(first) + ", " + labels.token(second) + ")"
      await evidence.project(fiber.rt, opts, SNAPSHOT, hook.node, out.state, "react/ExternalStore", goal, detail, describe)
    }
  }
}

const registrations = (s: RunState, base: RunState): Inventory => {
  const roots = [...base.env.keys()].flatMap((k) => (s.env.has(k) ? [s.env.get(k)!] : []))
  const retained = reachableHeap(s, roots)
  const existed = setRegistrations(base)
  const found = new Map<string, Value>()
  for (const [receiver, members] of setRegistrations(s)) {
    if (!existed.has(receiver) && !retained.has(receiver)) continue
    for (const value of members) {
      if (isCallable(value)) found.set(`${receiver}:${valueKey(value)}`, value)
    }
  }
  for (const { id, family, active, args } of s.resources.values()) {
    if (!active || (family !== "subscription" && family !== "listener")) continue
    const callback = args.find(isCallable)
    if (callback !== undefined) found.set("host/" + id, callback)
  }
  return found
}
const added = (before: ReadonlyMap<string, Value>, after: ReadonlyMap<string, Value>): readonly [string, Value][] => [...after].filter(([id]) => !before.has(id))

interface Cycle {
  readonly state: RunState
  readonly first: number
  readonly afterCleanup: number
  readonly second: number
  readonly remaining: number
  readonly cleanups: readonly Value[]
  readonly inventories: readonly Inventory[]
  readonly cuts: readonly number[]
}

const lifecycleCycle = async (ctx: StoreContext, base: RunState, subscribe: Value, listener: Value): Promise<readonly Outcome<Cycle>[]> => {
  const { fiber, hook } = ctx
  const original = registrations(base, base)
  const setup = async (initial: RunState, callback: Value): Promise<readonly Outcome<Value>[]> => {
    initial.phase = "setup"
    return await invoke(fiber.rt, initial, hook.frame, hook.node, subscribe, [callback])
  }
  const teardown = async (state: RunState, cleanup: Value): Promise<readonly Outcome<Value>[]> => {
    state.phase = "cleanup"
    if (!isCallable(cleanup)) return done(state, UNDEFINED)
    return await invoke(fiber.rt, state, hook.frame, hook.node, cleanup, [])
  }
  return await chain(await setup(fork(base), listener), async (first, cleanup1) => {
    const active1 = registrations(first, base)
    const cut1 = first.events?.length ?? 0
    return await chain(await teardown(first, cleanup1), async (unmounted) => {
      const active2 = registrations(unmounted, base)
      const cut2 = unmounted.events?.length ?? 0
      return await chain(await setup(unmounted, newSubscriptionListener(unmounted)), async (second, cleanup2) => {
        const active3 = registrations(second, base)
        const cut3 = second.events?.length ?? 0
        return await chain(await teardown(second, cleanup2), async (ended) =>
          done(ended, {
            state: ended,
            first: added(original, active1).length,
            afterCleanup: added(original, active2).length,
            second: added(active2, active3).length,
            remaining: added(original, registrations(ended, base)).length,
            inventories: [original, active1, active2, active3, registrations(ended, base)],
            cleanups: [cleanup1, cleanup2],
            cuts: [base.events?.length ?? 0, cut1, cut2, cut3, ended.events?.length ?? 0],
          })
        )
      })
    })
  })
}

const replaySubscription = async (ctx: StoreContext, initial: RunState, subscribe: Value): Promise<readonly { state: RunState; listener: Value }[]> => {
  if (!isCallable(subscribe)) {
    incomplete(ctx, SUBSCRIBE, "Subscribe has no resolved function body.")
    return []
  }
  const { evidence, hook, fiber, opts } = ctx
  const input = fork(initial)
  const listener = newSubscriptionListener(input)
  const results = await lifecycleCycle(ctx, input, subscribe, listener)
  for (const result of results) {
    const gaps = gapsSince(input, result.state)
    if (gaps.length > 0 || result.kind !== "done") {
      incomplete(ctx, SUBSCRIBE, gaps[0] ?? "Subscription setup or teardown did not complete.")
      continue
    }
    const row = result.value
    const goal = lowerMembershipCycle(row.state, row.cuts, row.inventories, row.cleanups)
    if (goal === undefined) {
      incomplete(ctx, SUBSCRIBE, "A subscription cleanup handle has an unknown call signature.")
      continue
    }
    await evidence.project(
      fiber.rt,
      opts,
      SUBSCRIBE,
      hook.node,
      result.state,
      "react/ExternalStore",
      goal,
      "Both Strict Mode cleanup steps release the newly registered listener identities.",
      (inputs) => ({
        message: "A subscription cleanup path leaves a listener active or returns a non-callable cleanup.",
        counterexample: withInputs(
          `Mount registers ${row.first} -> cleanup leaves ${row.afterCleanup} -> remount registers ${row.second} -> unmount leaves ${row.remaining}${row.cleanups.some((v) => callbackKind(v) === "NonCallable") ? "; cleanup is not callable" : ""}.`,
          inputs
        ),
      })
    )
  }
  input.phase = "setup"
  const installed = await invoke(fiber.rt, input, hook.frame, hook.node, subscribe, [listener])
  return installed.flatMap((out) => (out.kind === "done" && gapsSince(initial, out.state).length === 0 ? [{ state: out.state, listener }] : []))
}

const selectorAddresses = (base: RunState, observed: RunState): AddressSet =>
  new Set(
    (observed.events?.slice(base.events?.length ?? 0) ?? []).flatMap((event) =>
      event.kind === "read" && (base.env.has(event.address) || base.heap.has(event.address)) ? [event.address] : []
    )
  )

const invokeMutation = async (
  ctx: StoreContext,
  initial: RunState,
  fn: Value,
  args: readonly Value[],
  site: StoreHook["node"],
  frame: Frame
): Promise<readonly Outcome<Value>[]> => {
  const ready = fork(initial)
  ready.phase = "callback"
  ready.fuel = 2500
  return await invoke(ctx.fiber.rt, ready, frame, site, fn, args)
}

const checkMutation = async (
  ctx: StoreContext,
  before: RunState,
  after: Outcome<Value>,
  listener: Value,
  from: Value,
  reader: Value,
  addresses: AddressSet,
  source: StoreHook["node"],
  native?: Resource
): Promise<void> => {
  const { evidence, fiber, opts } = ctx
  const ts = fiber.rt.program.ts
  const label = ts.isFunctionDeclaration(source)
    ? source.name?.text
    : (ts.isArrowFunction(source) || ts.isFunctionExpression(source)) && ts.isVariableDeclaration(source.parent) && ts.isIdentifier(source.parent.name)
      ? source.parent.name.text
      : undefined
  const subject = native ? ctx.hook.node : source
  const writer = native || label === undefined ? fiber.rt : { ...fiber.rt, component: { ...fiber.rt.component, name: label } }
  const events = after.state.events?.slice(before.events?.length ?? 0) ?? []
  const trace = publications(events, observeHeapWrites(before, from, after.state, addresses), listener)
  const last = trace.last
  const gaps = gapsSince(before, after.state)
  if (!last) {
    if (native && (gaps.length > 0 || after.kind === "await"))
      evidence.incomplete(NOTIFY, subject, writer.component.name, gaps[0] ?? "The native event writer did not complete synchronously.")
    return
  }
  if (gaps.length > 0 || after.kind === "await") {
    evidence.incomplete(NOTIFY, subject, writer.component.name, gaps[0] ?? "The writer awaits work beyond the synchronous store model.")
    return
  }
  const detail =
    "A writer either delivers the final publication to the mounted listener or preserves its last observed snapshot." +
    (native ? " One native event reaches the listener installed at " + sourcePath(native.node) + ":" + line(native.node) + "." : "")
  const description =
    (start: Value, next: Value, field = "") =>
    (inputs: string, model: ReadonlyMap<string, Value> = new Map()) => ({
      message: "A silent write changes the external-store snapshot without notifying its subscribed React consumer.",
      counterexample: withInputs(
        `Subscribe -> ${sourcePath(last.node)}:${last.node.getSourceFile().getLineAndCharacterOfPosition(last.node.getStart()).line + 1} writes -> snapshot${field} changes from ${describeValue(replayValue(start, model))} to ${describeValue(replayValue(next, model))} -> no later listener call.`,
        inputs
      ),
    })
  const projection = (proposition: string) =>
    native ? { proposition, invariant: "One modeled native dispatch preserves the mounted external-store snapshot or notifies its consumer." } : proposition
  if (trace.delivered) {
    await evidence.project(writer, opts, NOTIFY, subject, after.state, "react/ExternalStore", projection(trace.clean), detail, description(last.before, last.value))
    return
  }
  const observed = fork(after.state)
  observed.env = new Map((trace.observed ?? before).env)
  observed.heap = new Map((trace.observed ?? before).heap)
  const snapshots = await pairedSnapshots(observed, after.state, async (s) => await readSnapshot(ctx, s, reader))
  for (const outcome of snapshots) {
    if (outcome.kind !== "done" || gapsSince(after.state, outcome.state).length > 0 || !pureRead(observed, outcome.value[1].state) || !pureRead(after.state, outcome.state)) {
      evidence.incomplete(NOTIFY, subject, writer.component.name, "The selector did not complete repeatable reads without other store writes.")
      continue
    }
    const { comparisons, incomplete: partial } = compareSnapshots(outcome.value)
    for (const { path, prior, next } of comparisons) {
      if (knownSame(prior, next) === undefined)
        await evidence.obligation(writer, opts, NOTIFY, subject, outcome.state, calc("!", calc("same", prior, next)), detail, description(prior, next, path))
      else
        await evidence.project(writer, opts, NOTIFY, subject, outcome.state, "react/ExternalStore", projection(trace.current(prior, next)), detail, description(prior, next, path))
    }
    if ((partial || !comparisons.length) && !evidence.refuted(NOTIFY, subject, writer.component.name))
      evidence.incomplete(
        NOTIFY,
        subject,
        writer.component.name,
        "A snapshot identity or field changes on repeated reads. Only stable observations can be attributed to the writer."
      )
  }
}

const checkWriters = async (ctx: StoreContext, path: TreePath, initial: RunState, listener: Value, reader: Value): Promise<void> => {
  const { fiber } = ctx
  for (const snapshot of await readSnapshot(ctx, initial, reader)) {
    if (snapshot.kind !== "done" || hasOpaque(snapshot.value) || !pureRead(initial, snapshot.state) || gapsSince(initial, snapshot.state).length > 0) {
      incomplete(ctx, NOTIFY, "The mounted consumer's initial snapshot is unresolved.")
      continue
    }
    const addresses = selectorAddresses(initial, snapshot.state)
    const state = snapshot.state
    for (const resource of state.resources.values()) {
      if (!nativeListener(resource)) continue
      const handler = resource.args[1]
      if (handler?.kind !== "function") continue
      const first = fork(state)
      const events = nativeEvent(first, resource)
      if (!events) continue
      for (const event of events)
        for (const result of await invokeMutation(ctx, first, handler, [event], resource.node, fiber.rt.global))
          await checkMutation(ctx, first, result, listener, snapshot.value, reader, addresses, handler.node, resource)
    }
    const components = new Set(path.fibers.map((f) => f.rt.component.fn))
    const exports = (await exportedFunctions(fiber.rt, fork(state))).filter((fn) => !components.has(fn.node))
    const eventHandlers = path.hosts.flatMap((host) => (host.hidden ? [] : eventKeys(host.eventPath).map((key) => ({ host, key }))))
    const actions = [
      ...exports.map((fn) => ({ node: fn.node, run: async () => await invokeMutation(ctx, state, fn, await symbolicArgs(fiber.rt, fn, "writer"), fn.node, fiber.rt.global) })),
      ...eventHandlers.map(({ host, key }) => ({ node: host.node.node, run: async () => await dispatchReactEvent(state, host.eventPath, key) })),
    ]
    if (actions.length > ACTION_LIMIT) incomplete(ctx, NOTIFY, `The store has more than ${ACTION_LIMIT} modeled writer entry actions.`)
    for (const action of actions.slice(0, ACTION_LIMIT)) {
      for (const result of await action.run()) {
        await checkMutation(ctx, state, result, listener, snapshot.value, reader, addresses, action.node)
        const resumed = await exploreAsync(result, state, ctx.opts.signal)
        if (resumed.incomplete)
          ctx.evidence.incomplete(NOTIFY, action.node, fiber.rt.component.name, `The writer's asynchronous paths exceed ${ASYNC_BOUND} or have unresolved work.`)
        for (const end of resumed.outcomes) if (end !== result) await checkMutation(ctx, state, end, listener, snapshot.value, reader, addresses, action.node)
      }
    }
  }
}

const checkCommitWrites = async (ctx: StoreContext, initial: RunState, path: TreePath, reader: Value): Promise<void> => {
  for (const snapshot of await readSnapshot(ctx, initial, reader)) {
    if (snapshot.kind !== "done" || hasOpaque(snapshot.value)) {
      incomplete(ctx, COMMIT, "The snapshot read set is unresolved.")
      continue
    }
    const addresses = selectorAddresses(initial, snapshot.state)
    if (addresses.size === 0) continue
    for (const mounted of await mountTree(path)) {
      if (mounted.kind !== "done") continue
      for (const stage of mounted.value.stages) {
        if (stage.kind !== "layout" && stage.kind !== "insertion") continue
        const writes = stage.events.filter((e) => e.kind === "write" && addresses.has(e.address))
        for (const hit of writes) {
          if (hit.kind !== "write") continue
          await ctx.evidence.obligation(
            stage.fiber.rt,
            ctx.opts,
            COMMIT,
            hit.node,
            mounted.state,
            calc("!", calc("same", hit.before, hit.value)),
            "A commit-phase action preserves the observed store value.",
            (inputs) => ({
              message: "A layout or insertion effect changes an external-store location observed by a mounted component.",
              counterexample: withInputs(
                `Snapshot read -> ${stage.kind} effect writes ${describeValue(hit.before)} -> ${describeValue(hit.value)} before commit completes.`,
                inputs
              ),
            })
          )
        }
      }
    }
  }
}

const checkStoreHook = async (ctx: StoreContext, path: TreePath): Promise<void> => {
  const { hook, fiber, evidence, opts } = ctx
  const [subscribe = UNDEFINED, client = UNDEFINED, server = UNDEFINED] = hook.args
  if (path.server) {
    const kind = callbackKind(server)
    if (kind === undefined) incomplete(ctx, SSR, "Server snapshot callback is not resolved.")
    else
      await evidence.project(
        fiber.rt,
        opts,
        SSR,
        hook.node,
        path.state,
        "react/ExternalStore",
        "HydrationCanRead(" + path.server + ", " + kind + ")",
        "A server render has a getServerSnapshot function.",
        (inputs) => ({
          message: "A server-rendered useSyncExternalStore call has no callable getServerSnapshot argument.",
          counterexample: withInputs("Server renders the component and attempts its missing getServerSnapshot.", inputs),
        })
      )
  }
  await checkTwoReads(ctx, path.state, client, "getSnapshot")
  if (path.server && isCallable(server)) await checkTwoReads(ctx, path.state, server, "getServerSnapshot")
  const consumers = await replaySubscription(ctx, path.state, subscribe)
  for (const current of consumers) await checkWriters(ctx, path, current.state, current.listener, client)
  await checkCommitWrites(ctx, path.state, path, client)
}

export const verifySyncStore = async (files: readonly ReactTreeSourceFile[], opts: ReactTreeDeepOptions = {}): Promise<ReactTreeCheckResult> =>
  runTreePass(files, opts, "concurrent", [SNAPSHOT, SUBSCRIBE, NOTIFY, SSR, COMMIT], async (tree, evidence) => {
    for (const path of tree.paths)
      for (const fiber of path.fibers)
        for (const hook of calls(fiber.renderEvents)) if (apiName(hook.target) === "react:useSyncExternalStore") await checkStoreHook({ fiber, hook, evidence, opts }, path)
  })
