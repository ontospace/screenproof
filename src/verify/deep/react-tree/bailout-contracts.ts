import { verifyUpdaterFrames } from "./updater-proof"
import { registeredEvent } from "../../react/host-events"
import { checksRule, runTreePass } from "./pass"
import { privateSnapshot } from "../../react/ref-projection"
import { applyBatch, render } from "../../react/lifecycle"
import { describeValue, fork, literal, loc, type RunState, type RuntimeEvent } from "../../react/model"
import { calc, concrete, hasOpaque } from "../../react/values"
import { exploreAsync } from "./async-paths"
import { isCallable, mountTree, withHostEvent } from "./commit-runtime"
import { type DeepEvidence, withInputs } from "./evidence"
import type { ReactTreeCheckResult, ReactTreeDeepOptions, ReactTreeSourceFile } from "./index"
import { isProvider, renderedElements } from "./jsx-values"
import { checkMemo } from "./memo-model"
import { checkReducer, reachableHeap } from "./reducer-model"
import { apiName, calls, type Fiber, type TreePath } from "./runtime"

const CONTEXT_DISABLE_LINE_RE = /\b(?:oxlint|eslint|screenproof)-disable(?:-next-line|-line)\b[^\n]*\b(?:react-context-unstable-value|jsx-no-constructed-context-values)\b/
const CONTEXT_DISABLE_BLOCK_RE = /\b(?:oxlint|eslint|screenproof)-disable\b(?![-a-z])[^\n]*\b(?:react-context-unstable-value|jsx-no-constructed-context-values)\b/
const CONTEXT_ENABLE_BLOCK_RE = /\b(?:oxlint|eslint|screenproof)-enable\b[^\n]*\b(?:react-context-unstable-value|jsx-no-constructed-context-values)\b/

const collectRealCommentRanges = (ts: typeof import("../../../lang/ts"), sf: import("../../../lang/ts").SourceFile): Array<{ pos: number; end: number; text: string }> => {
  const seen = new Set<string>()
  const out: Array<{ pos: number; end: number; text: string }> = []
  const add = (ranges: readonly { pos: number; end: number }[] | undefined): void => {
    if (!ranges) return
    for (const r of ranges) {
      const key = `${r.pos}:${r.end}`
      if (seen.has(key)) continue
      seen.add(key)
      out.push({ pos: r.pos, end: r.end, text: sf.text.slice(r.pos, r.end) })
    }
  }
  const visit = (n: import("../../../lang/ts").Node): void => {
    add(ts.getLeadingCommentRanges(sf.text, n.pos))
    add(ts.getTrailingCommentRanges(sf.text, n.end))
    ts.forEachChild(n, visit)
  }
  visit(sf)
  out.sort((a, b) => a.pos - b.pos)
  return out
}

const isSuppressedContextProvider = (ts: typeof import("../../../lang/ts"), node: import("../../ast-utils").TsNode): boolean => {
  const sf = node.getSourceFile()
  const start = node.getStart(sf)
  const targetLine = sf.getLineAndCharacterOfPosition(start).line
  const comments = collectRealCommentRanges(ts, sf)
  let blockDisabled = false
  for (const comment of comments) {
    const endLine = sf.getLineAndCharacterOfPosition(comment.end).line
    const startLine = sf.getLineAndCharacterOfPosition(comment.pos).line
    if (comment.pos < start && CONTEXT_DISABLE_LINE_RE.test(comment.text)) {
      if (comment.text.includes("-next-line") && endLine === targetLine - 1) return true
      if (comment.text.includes("-line") && startLine <= targetLine && targetLine <= endLine) return true
    } else if (startLine === targetLine && CONTEXT_DISABLE_LINE_RE.test(comment.text) && comment.text.includes("-line") && !comment.text.includes("-next-line")) {
      return true
    }
    if (comment.pos < start) {
      if (CONTEXT_ENABLE_BLOCK_RE.test(comment.text)) blockDisabled = false
      else if (CONTEXT_DISABLE_BLOCK_RE.test(comment.text)) blockDisabled = true
    }
  }
  return blockDisabled
}

const isDefaultPropUndefinedChoice = (choice: import("../../react/model").Choice): boolean => {
  const t = concrete(choice.test)
  if (t.kind !== "calc" || t.op !== "===" || t.args.length !== 2) return false
  const [l, r] = t.args
  const isUndefined = (v: import("../../react/model").Value) => {
    const c = concrete(v)
    return c.kind === "literal" && c.value === undefined
  }
  const isPropAtom = (v: import("../../react/model").Value) => {
    const c = concrete(v)
    return c.kind === "atom" && c.id.startsWith("props:")
  }
  return (isPropAtom(l!) && isUndefined(r!)) || (isPropAtom(r!) && isUndefined(l!))
}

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
      if (isSuppressedContextProvider(rt.program.ts, provider.node)) continue
      const after = later[i]
      if (after?.node !== provider.node) {
        evidence.incomplete(PROVIDER, provider.node, rt.component.name, "The repeated render does not resolve the same provider instance.")
        continue
      }
      const previous = concrete(provider.props.get("value") ?? literal(undefined))
      const next = concrete(after.props.get("value") ?? literal(undefined))
      const bad = concrete(calc("!", calc("same", previous, next)))
      const opaqueDefaultOnly =
        bad.kind === "literal" &&
        bad.value === true &&
        previous.kind === "heap" &&
        next.kind === "heap" &&
        previous.id !== next.id &&
        [...repeated.state.choices.values()].every((c) => !hasOpaque(c.test) || isDefaultPropUndefinedChoice(c))
      if (opaqueDefaultOnly) {
        evidence.violation(PROVIDER, provider.node, rt.component.name, "static-ir-proved", {
          severity: "warning",
          message: "A repeated render with unchanged inputs publishes a different context value identity.",
          counterexample: `Context provider publishes ${describeValue(previous)} -> identical rerender publishes ${describeValue(next)}.`,
        })
        continue
      }
      await evidence.obligation(
        rt,
        opts,
        PROVIDER,
        provider.node,
        repeated.state,
        bad,
        "The provider preserves Object.is identity across repeated renders with unchanged component inputs.",
        (inputs) => ({
          severity: "warning",
          message: "A repeated render with unchanged inputs publishes a different context value identity.",
          counterexample: withInputs(`Context provider publishes ${describeValue(previous)} -> identical rerender publishes ${describeValue(next)}.`, inputs),
        }),
        "static-ir-proved"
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

const checkEventUpdaters = async (path: TreePath, evidence: DeepEvidence, opts: ReactTreeDeepOptions, seenCallLocs: Set<string>) => {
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
            seenCallLocs.add(loc(update.node))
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
    const seenUpdaterCallLocs = new Set<string>()
    for (const path of source.paths) {
      for (const fiber of path.fibers) {
        if (reducers) await checkHooks(fiber, evidence, opts)
        if (checksRule(opts, RENDER)) await renderAdjustment(fiber, opts, evidence)
        if (checksRule(opts, PURE) || checksRule(opts, PROVIDER)) await noSideEffects(fiber, opts, evidence)
        if (checksRule(opts, "react-memo-unsafe-comparator")) await checkMemo(fiber, evidence, opts)
      }
      if (reducers) await checkEventUpdaters(path, evidence, opts, seenUpdaterCallLocs)
    }
    if (reducers) await verifyUpdaterFrames(source.program, evidence, opts, seenUpdaterCallLocs)
  })
