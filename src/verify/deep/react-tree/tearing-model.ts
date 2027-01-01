import { flatMapAsync } from "../../../lang/ts/async"
import { registeredEvent } from "../../react/host-events"
import { computeDigest } from "../../../receipt"
import { invoke } from "../../react/calls"
import { render } from "../../react/lifecycle"
import { describeValue, fork, type RunState, type RuntimeEvent, type Value } from "../../react/model"
import { calc, knownSame } from "../../react/values"
import { runKernelObligations, uniqueModuleName } from "./bayleaf-lower"
import { isCallable, mountTree, withHostEvent } from "./commit-runtime"
import { decide, DeepEvidence, ruleId, withInputs } from "./evidence"
import type { ReactTreeDeepOptions } from "./index"
import { reachableHeap } from "./reducer-model"
import { apiName, calls, exportedFunctions, symbolicArgs, type Fiber, type TreePath } from "./runtime"

const TEARING = "concurrent-store-tearing"
const WRITE_ACTIONS = 48

type Read = { readonly fiber: Fiber; readonly address: string; readonly node: RuntimeEvent["node"]; readonly value: Value; readonly tracked: boolean }
type TearQueries = Map<string, ReturnType<typeof runKernelObligations>>

const storeReads = async (fiber: Fiber, initial: RunState, global: ReadonlySet<string>): Promise<readonly Read[]> => {
  const shared = (key: string) => key.startsWith("0:") || (key.startsWith("[") && global.has((JSON.parse(key) as string[])[0]!))
  const tracked: Read[] = []
  for (const hook of calls(fiber.renderEvents)) {
    if (apiName(hook.target) !== "react:useSyncExternalStore") continue
    const reader = hook.args[1]
    if (reader === undefined || !isCallable(reader)) continue
    const input = fork(initial)
    input.phase = "snapshot"
    for (const output of await invoke(fiber.rt, input, hook.frame, hook.node, reader, [])) {
      if (output.kind !== "done") continue
      for (const read of output.state.events?.slice(initial.events?.length ?? 0) ?? []) {
        if (read.kind === "read" && shared(read.address)) tracked.push({ fiber, address: read.address, node: hook.node, value: read.value, tracked: true })
      }
    }
  }
  const raw = fiber.renderEvents.flatMap((event): Read[] =>
    event.kind === "read" && shared(event.address) ? [{ fiber, address: event.address, node: event.node, value: event.value, tracked: false }] : []
  )
  return [...raw, ...tracked]
}

const composeReads = (first: Read, second: Read, opts: ReactTreeDeepOptions, queries: TearQueries) => {
  const digest = computeDigest(first.node.getSourceFile().text + second.node.getSourceFile().text).slice(4, 20)
  const old = "StoreRead(1, 0, 0)"
  const current = "StoreRead(2, 1, 1)"
  const relevant = [first.tracked ? old : undefined, second.tracked ? current : undefined].filter((r) => r !== undefined)
  const source = `
  lemma StoreSlice_${digest}_${first.node.pos}_${second.node.pos}()
    ensures var store := Store(1, 1, map[0 := 0, 1 := 1], 1, false, {}, map[]);
      var log := [${old}, ${current}];
      var guarded := [${relevant.join(", ")}];
      match CommitIfConsistent(guarded, store) {
        case Committed(_) => NoTearing(log)
        case RestartSync(_) => true
      }
  {}
`
  const hit = queries.get(source)
  if (hit !== undefined) return hit
  const module = uniqueModuleName("UserConcurrentReads", source)
  const pending = runKernelObligations("react/ExternalStore", module, `module ${module} { import opened ReactExternalStore\n${source}\n}`, `${module}.dfy`, opts, ruleId(TEARING))
  queries.set(source, pending)
  return pending
}

const muted = (fiber: Fiber): boolean => fiber.hidden

export const checkTearing = async (tree: TreePath, evidence: DeepEvidence, opts: ReactTreeDeepOptions, queries: TearQueries): Promise<void> => {
  if (tree.fibers.length < 2) return
  const moduleRoots = [...tree.state.env].flatMap(([addr, value]) => (addr.startsWith("0:") ? [value] : []))
  const global = reachableHeap(tree.state, moduleRoots)
  const readers = await flatMapAsync(
    tree.fibers.filter((fiber) => !muted(fiber)),
    async (fiber) => await storeReads(fiber, tree.state, global)
  )
  const linked = readers.flatMap((first, i) =>
    readers.slice(i + 1).flatMap((second) => (first.fiber !== second.fiber && first.address === second.address ? [{ first, second }] : []))
  )
  if (linked.length === 0) return
  for (const mounted of await mountTree(tree)) {
    if (mounted.kind !== "done") continue
    const start = mounted.state
    const callbackActions = tree.hosts
      .filter((host) => !host.hidden)
      .flatMap((host) =>
        [...host.node.props].flatMap(([kind, handler]) =>
          registeredEvent(host.node, kind) && isCallable(handler) ? [async () => await withHostEvent(host, kind, handler, start)] : []
        )
      )
    const setups = calls(start.events?.slice(tree.state.events?.length ?? 0)).some((call) => call.target.kind === "setter" && call.transitionScope !== undefined)
    const callbackTraces = await flatMapAsync(callbackActions.slice(0, WRITE_ACTIONS), async (run) => await run())
    const canYield =
      setups ||
      callbackTraces.some((out) => calls(out.state.events?.slice(start.events?.length ?? 0)).some((call) => call.target.kind === "setter" && call.transitionScope !== undefined))
    if (!canYield) continue
    const mountedFns = new Set(tree.fibers.map((fiber) => fiber.closure.node))
    const writerFns = (await exportedFunctions(tree.root, fork(start))).filter((fn) => !mountedFns.has(fn.node))
    const writers = [
      ...callbackTraces,
      ...(await flatMapAsync(writerFns.slice(0, WRITE_ACTIONS), async (fn) => {
        const ready = fork(start)
        ready.phase = "callback"
        return await invoke(tree.root, ready, tree.root.global, fn.node, fn, await symbolicArgs(tree.root, fn, "store writer"))
      })),
    ]
    if (writerFns.length > WRITE_ACTIONS || callbackActions.length > WRITE_ACTIONS)
      for (const { first } of linked) evidence.incomplete(TEARING, first.node, first.fiber.rt.component.name, "The external-store writer action budget was reached.")
    for (const out of writers) {
      const writes = out.state.events?.slice(start.events?.length ?? 0).filter((event) => event.kind === "write") ?? []
      for (const { first, second } of linked) {
        if (!writes.some((event) => event.kind === "write" && event.address === first.address)) continue
        const initial = fork(out.state)
        initial.stateSlots = new Map(second.fiber.state.stateSlots)
        initial.memoSlots = new Map(second.fiber.state.memoSlots)
        initial.refSlots = new Map(second.fiber.state.refSlots)
        const begin = initial.events?.length ?? 0
        for (const resumed of await render(second.fiber.rt, initial, second.fiber.view.args, second.fiber.closure)) {
          const gaps = [...resumed.state.gaps].filter(([key]) => !start.gaps.has(key))
          if (resumed.kind !== "done" || gaps.length > 0) {
            evidence.incomplete(TEARING, first.node, first.fiber.rt.component.name, gaps[0]?.[1].reason ?? "The second consumer did not finish rendering.")
            continue
          }
          const snapshot: Fiber = { ...second.fiber, state: resumed.state, renderEvents: resumed.state.events?.slice(begin) ?? [] }
          const next = (await storeReads(snapshot, resumed.state, global)).find((read) => read.address === second.address && read.tracked === second.tracked)
          if (next === undefined || knownSame(first.value, next.value) === true) continue
          const feasible = await decide(first.fiber.rt, opts, TEARING, resumed.state, calc("!", calc("same", first.value, next.value)), evidence.receipts)
          if (feasible.status === "inconclusive") {
            evidence.incomplete(TEARING, first.node, first.fiber.rt.component.name, feasible.reason)
            continue
          }
          if (feasible.status !== "violation") continue
          const result = await composeReads(first, next, opts, queries)
          if (result.receipt !== undefined && !evidence.receipts.includes(result.receipt)) evidence.receipts.push(result.receipt)
          if (result.status === "refuted")
            evidence.violation(TEARING, first.node, first.fiber.rt.component.name, "smt-proved", {
              message: "A transition can commit consumers that observed different values at the same external-store location.",
              counterexample: withInputs(
                `Render ${first.fiber.rt.component.name} reads ${describeValue(first.value)} -> yield -> real writer changes the store -> ${next.fiber.rt.component.name} observes ${describeValue(next.value)} -> this commit has no snapshot recheck that rejects it.`,
                feasible.witness
              ),
              witness: [`${first.fiber.rt.component.name} reads before the writer`, "Transition yields", `${next.fiber.rt.component.name} reads after the same location changes`],
            })
          else if (result.status === "proved")
            evidence.safe(
              TEARING,
              first.node,
              first.fiber.rt.component.name,
              "smt-proved",
              "The commit recheck rejects the realized split read and schedules a synchronous retry on the modeled external-store transition."
            )
          else evidence.incomplete(TEARING, first.node, first.fiber.rt.component.name, result.reason ?? `ExternalStore kernel returned ${result.status}.`)
        }
      }
    }
  }
}
