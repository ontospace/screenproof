import { verifyUpdaterFrames } from "./updater-proof"
import { registeredEvent } from "../../react/host-events"
import { checksRule, runTreePass } from "./pass"
import { privateSnapshot } from "../../react/ref-projection"
import { applyBatch, render } from "../../react/lifecycle"
import { describeValue, fork, literal, type RunState, type RuntimeEvent } from "../../react/model"
import { calc, concrete } from "../../react/values"
import { exploreAsync } from "./async-paths"
import { isCallable, mountTree, withHostEvent } from "./commit-runtime"
import { type DeepEvidence, withInputs } from "./evidence"
import type { ReactTreeCheckResult, ReactTreeDeepOptions, ReactTreeSourceFile } from "./index"
import { isProvider, renderedElements } from "./jsx-values"
import { checkMemo } from "./memo-model"
import { checkReducer, reachableHeap } from "./reducer-model"
import { apiName, calls, type Fiber, type TreePath } from "./runtime"

const RENDER = "react-render-phase-state-adjustment"
const PURE = "react-strict-mode-render-write"
const PROVIDER = "react-context-unstable-value"
const REDUCER_LIMIT = 25
const PATH_LIMIT = 160

const newGap = (origin: RunState, next: RunState): string | undefined => [...next.gaps].find(([key]) => !origin.gaps.has(key))?.[1].reason

const renderAdjustment = async (fiber: Fiber, opts: ReactTreeDeepOptions, evidence: DeepEvidence): Promise<void> => {
  const { rt } = fiber
  const touched = fiber.state.updates.filter((event) => event.phase === "render" || event.phase === "memo")
  if (touched.length === 0) return
  const entry = touched[0]!.node
  let limit = PATH_LIMIT
  const visit = async (s: RunState, pass: number): Promise<void> => {
    if (limit-- <= 0 || opts.signal?.aborted === true) {
      evidence.incomplete(RENDER, entry, rt.component.name, `Render adjustment exceeded ${PATH_LIMIT} paths or was cancelled.`)
      return
    }
    const updates = s.updates.filter((event) => event.phase === "render" || event.phase === "memo")
    if (updates.length === 0) {
      evidence.safe(RENDER, entry, rt.component.name, "bounded-model-checked", `The mounted render queue settles before React's ${REDUCER_LIMIT}-rerender limit.`)
      return
    }
    const gap = newGap(fiber.state, s)
    if (gap !== undefined) {
      evidence.incomplete(RENDER, entry, rt.component.name, gap)
      return
    }
    if (pass >= REDUCER_LIMIT) {
      await evidence.obligation(
        rt,
        opts,
        RENDER,
        entry,
        s,
        literal(true),
        "",
        (inputs) => ({
          message: "React reaches its render-phase update limit on an executable state adjustment path.",
          counterexample: withInputs(`Initial render -> ${pass} rerenders each queue another update, including ${updates[0]!.node.getText()}.`, inputs),
        }),
        "bounded-model-checked"
      )
      return
    }
    for (const batch of await applyBatch(rt, fork(s), false)) {
      if (batch.kind !== "done") {
        evidence.incomplete(RENDER, entry, rt.component.name, "The render-phase update queue did not complete.")
        continue
      }
      for (const next of await render(rt, batch.state, fiber.view.args, fiber.closure, true)) {
        if (next.kind === "done") await visit(next.state, pass + 1)
        else evidence.incomplete(RENDER, entry, rt.component.name, "A render-phase state adjustment interrupted rendering.")
      }
    }
  }
  await visit(fiber.state, 0)
}

const writesIn = (events: readonly RuntimeEvent[]) => events.flatMap((event) => (event.kind === "write" ? [event] : []))

const noSideEffects = async (fiber: Fiber, opts: ReactTreeDeepOptions, evidence: DeepEvidence): Promise<void> => {
  const { rt } = fiber
  const first = writesIn(fiber.renderEvents)
  const globalRoots = [...fiber.state.env].flatMap(([key, val]) => (key.startsWith("0:") ? [val] : []))
  const exportedHeap = reachableHeap(fiber.state, globalRoots)
  const refs = reachableHeap(fiber.state, [...fiber.state.refSlots.values()])
  const external = (address: string): boolean => address.startsWith("0:") || (address.startsWith("[") && exportedHeap.has((JSON.parse(address) as string[])[0]!))
  const isRef = (address: string): boolean => address.startsWith("[") && refs.has((JSON.parse(address) as string[])[0]!)
  for (const write of first.filter((row) => external(row.address))) {
    await evidence.obligation(
      rt,
      opts,
      PURE,
      write.node,
      fiber.state,
      calc("!", calc("same", write.before, write.value)),
      "The render assignment preserves the external location's value.",
      (inputs) => ({
        message: "Rendering mutates a module binding or module-owned object before React commits.",
        counterexample: withInputs(`Render writes ${describeValue(write.before)} -> ${describeValue(write.value)}; an aborted render leaves the write visible.`, inputs),
      })
    )
  }
  const providers = renderedElements(fiber.state, fiber.view.output).filter(isProvider)
  if (providers.length === 0 && first.every((row) => !isRef(row.address))) return
  for (const repeated of await render(rt, fork(fiber.state), fiber.view.args, fiber.closure)) {
    if (repeated.kind !== "done" || newGap(fiber.state, repeated.state) !== undefined) {
      for (const row of first.filter((item) => isRef(item.address))) evidence.incomplete(PURE, row.node, rt.component.name, "An identical Strict Mode render is unresolved.")
      for (const provider of providers) evidence.incomplete(PROVIDER, provider.node, rt.component.name, "A repeated provider render is unresolved.")
      continue
    }
    const writes = writesIn(repeated.state.events?.slice(fiber.state.events?.length ?? 0) ?? [])
    for (const row of first.filter((item) => isRef(item.address))) {
      const next = writes.find((item) => item.node === row.node && item.address === row.address)
      if (next === undefined) {
        evidence.safe(PURE, row.node, rt.component.name, "bounded-model-checked", "The first render's ref write does not repeat with unchanged inputs.")
        continue
      }
      const [id] = JSON.parse(row.address) as [string, string]
      if (await privateSnapshot(rt, repeated.state, id, next.before, next.value)) {
        evidence.safe(
          PURE,
          row.node,
          rt.component.name,
          "bounded-model-checked",
          "No binding can observe the fresh allocation identity. Every field in the private ref snapshot is Object.is-equal across renders."
        )
        continue
      }
      const before = concrete(row.before)
      const actual = before.kind === "literal" && before.value == null ? next : row
      await evidence.obligation(
        rt,
        opts,
        PURE,
        next.node,
        repeated.state,
        calc("!", calc("same", actual.before, actual.value)),
        "The repeated Strict Mode render preserves the ref's value.",
        (inputs) => ({
          message: "A repeated render mutates the persisted ref with unchanged props and state.",
          counterexample: withInputs(`Execute the render-phase write -> ref changes from ${describeValue(actual.before)} to ${describeValue(actual.value)}.`, inputs),
        })
      )
    }
    const later = renderedElements(repeated.state, repeated.value.output).filter(isProvider)
    for (const [i, provider] of providers.entries()) {
      const after = later[i]
      if (after?.node !== provider.node) {
        evidence.incomplete(PROVIDER, provider.node, rt.component.name, "The repeated render does not resolve the same provider instance.")
        continue
      }
      const previous = concrete(provider.props.get("value") ?? literal(undefined))
      const next = concrete(after.props.get("value") ?? literal(undefined))
      await evidence.obligation(
        rt,
        opts,
        PROVIDER,
        provider.node,
        repeated.state,
        calc("!", calc("same", previous, next)),
        "The provider preserves Object.is identity across repeated renders with unchanged component inputs.",
        (inputs) => ({
          severity: "warning",
          message: "A repeated render with unchanged inputs publishes a different context value identity.",
          counterexample: withInputs(`Context provider publishes ${describeValue(previous)} -> identical rerender publishes ${describeValue(next)}.`, inputs),
        })
      )
    }
  }
}

const checkHooks = async (fiber: Fiber, evidence: DeepEvidence, opts: ReactTreeDeepOptions) => {
  for (const call of calls(fiber.renderEvents)) {
    if (apiName(call.target) !== "react:useReducer") continue
    const hook = fiber.state.hooks.find((row) => row.node === call.node && row.name === "useReducer")
    const current = hook === undefined ? undefined : fiber.state.stateSlots.get(hook.slot)
    if (current !== undefined) await checkReducer(fiber.rt, call.node, fiber.state, concrete(call.args[0] ?? literal(undefined)), current, evidence, opts)
  }
  for (const update of fiber.state.updates) {
    if (fiber.state.stateReducers.has(update.slot) || update.value.kind !== "function") continue
    const current = fiber.state.stateSlots.get(update.slot)
    if (current !== undefined) await checkReducer(fiber.rt, update.node, fiber.state, update.value, current, evidence, opts, true)
  }
}

const checkEventUpdaters = async (path: TreePath, evidence: DeepEvidence, opts: ReactTreeDeepOptions) => {
  const stateful = path.fibers.filter((fiber) => fiber.state.stateSlots.size > 0)
  if (stateful.length === 0) return
  const handlers = path.hosts.flatMap((host) =>
    host.hidden ? [] : [...host.node.props].flatMap(([attr, handler]) => (registeredEvent(host.node, attr) && isCallable(handler) ? [{ host, attr, handler }] : []))
  )
  if (handlers.length === 0) return
  for (const mounted of await mountTree(path)) {
    if (mounted.kind !== "done") continue
    for (const { host, attr, handler } of handlers) {
      for (const start of await withHostEvent(host, attr, handler, mounted.state)) {
        const explored = await exploreAsync(start, mounted.state, opts.signal)
        for (const end of explored.outcomes) {
          for (const update of end.state.updates) {
            if (update.value.kind !== "function") continue
            const owner = stateful.find((fiber) => fiber.state.stateSlots.has(update.slot))
            if (owner === undefined || owner.state.stateReducers.has(update.slot)) continue
            const current = owner.state.stateSlots.get(update.slot)!
            if (explored.incomplete)
              evidence.incomplete("react-reducer-inplace-mutation-bailout", update.node, owner.rt.component.name, "The event updater's preceding asynchronous work is unresolved.")
            await checkReducer(owner.rt, update.node, end.state, update.value, current, evidence, opts, true)
          }
        }
      }
    }
  }
}

export const verifyBailoutContracts = async (files: readonly ReactTreeSourceFile[], opts: ReactTreeDeepOptions = {}): Promise<ReactTreeCheckResult> =>
  runTreePass(files, opts, "identity-leak", [PURE, PROVIDER, RENDER, "react-memo-unsafe-comparator", "react-reducer-inplace-mutation-bailout"], async (source, evidence) => {
    const reducers = checksRule(opts, "react-reducer-inplace-mutation-bailout")
    if (reducers) await verifyUpdaterFrames(source.program, evidence, opts)
    for (const path of source.paths) {
      for (const fiber of path.fibers) {
        if (reducers) await checkHooks(fiber, evidence, opts)
        if (checksRule(opts, RENDER)) await renderAdjustment(fiber, opts, evidence)
        if (checksRule(opts, PURE) || checksRule(opts, PROVIDER)) await noSideEffects(fiber, opts, evidence)
        if (checksRule(opts, "react-memo-unsafe-comparator")) await checkMemo(fiber, evidence, opts)
      }
      if (reducers) await checkEventUpdaters(path, evidence, opts)
    }
  })
