import { projectRefCommits } from "./ref-projection"
import { runTreePass } from "./pass"
import { calc, concrete, knownSame } from "../../react/values"
import { refReturn } from "./commit-composition"
import { ProjectionValues } from "./projection-values"
import { describeValue, type RunState, type Value } from "../../react/model"
import { type DeepEvidence, withInputs } from "./evidence"
import { mountTree, traceText, unmountTree, type CommitPath, type Stage } from "./commit-runtime"
import type { TreePath } from "./runtime"
import { checkHandles } from "./handle-order"
import type { ReactTreeCheckResult, ReactTreeDeepOptions, ReactTreeSourceFile } from "./index"

const CALLBACK = "react-callback-ref-implicit-return"
const STALE = "react-cleanup-stale-ref-read"
const THROWS = "react-effect-cleanup-throw"
const HANDLE = "react-imperative-handle-missing-deps"

const checkAttach = async (stage: Stage, state: RunState, evidence: DeepEvidence, opts: ReactTreeDeepOptions): Promise<void> => {
  if (stage.kind !== "attach") return
  const returned = concrete(stage.returned)
  if (stage.outcome !== "done" || returned.kind === "atom") {
    evidence.incomplete(CALLBACK, stage.node, stage.fiber.rt.component.name, "The ref callback did not produce a resolved return value.")
    return
  }
  if (stage.events.every((item) => item.kind !== "call")) return
  const variant = refReturn(returned)
  if (variant === undefined || stage.incomplete !== undefined) {
    evidence.incomplete(CALLBACK, stage.node, stage.fiber.rt.component.name, stage.incomplete ?? "The ref callback result type is unresolved.")
    return
  }
  await evidence.project(
    stage.fiber.rt,
    opts,
    CALLBACK,
    stage.node,
    state,
    "react/RenderCommit",
    "ValidRefReturn(" + variant + ")",
    "The attached ref callback returns void or a cleanup function.",
    (inputs) => ({
      message: "A mounted callback ref returns a value that React cannot use as a cleanup function.",
      counterexample: withInputs(`React calls the attached ref -> returns ${describeValue(returned)}.`, inputs),
    })
  )
}

const refWrites = (mounted: CommitPath): ReadonlyMap<string, Value> => {
  const prior = new Map<string, Value>()
  for (const binding of mounted.attached) {
    const stage = mounted.stages[binding.order]
    if (stage?.kind !== "attach") continue
    for (const event of stage.events) if (event.kind === "write" && knownSame(event.value, binding.value) === true) prior.set(event.address, event.value)
  }
  return prior
}

const checkGeneration = async (
  stage: Stage,
  state: RunState,
  address: string,
  original: Value,
  detached: ReadonlySet<string>,
  evidence: DeepEvidence,
  opts: ReactTreeDeepOptions
) => {
  const reads = stage.events.filter((r) => r.kind === "read")
  if (!reads.length) return
  const rt = stage.fiber.rt
  const values = new ProjectionValues()
  const slot = (s: string) => values.id("address/" + s)
  let vars = "var b0 := Binding(" + slot(address) + ", " + values.token(original) + ", false, true); "
  let count = 0
  const add = (expr: string) => {
    vars += "var b" + (count + 1) + " := Sample(b" + count + ", " + expr + "); "
    ++count
  }
  for (const retired of detached) add("DetachAt(" + slot(retired) + ")")
  const detail = "The cleanup reads no different value through the retired ref generation."
  const description = (v: Value) => (inputs: string) => ({
    severity: "warning" as const,
    message: "An effect cleanup reads a ref after React detached the node used during setup.",
    counterexample: withInputs(`Mount attaches ${describeValue(original)} -> unmount detaches it -> cleanup reads ${describeValue(v)}.`, inputs),
  })
  for (const read of reads) {
    if (read.address === address && detached.has(address) && knownSame(original, read.value) === undefined) {
      await evidence.obligation(rt, opts, STALE, read.node, state, calc("!", calc("same", original, read.value)), detail, description(read.value))
      continue
    }
    add("InspectAt(" + slot(read.address) + ", " + values.token(read.value) + ")")
  }
  const use = reads.find((r) => r.address === address && knownSame(original, r.value) === false)
  if (reads.every((r) => r.address === address && detached.has(address) && knownSame(original, r.value) === undefined)) return
  await evidence.project(rt, opts, STALE, use?.node ?? stage.node, state, "react/RenderCommit", vars + "b" + count + ".stable", detail, description(use?.value ?? original))
}

const checkCleanup = async (tree: TreePath, mounted: CommitPath, evidence: DeepEvidence, opts: ReactTreeDeepOptions): Promise<void> => {
  const init = refWrites(mounted)
  for (const outcome of await unmountTree(tree, mounted)) {
    if (outcome.kind !== "done") continue
    const state = outcome.state
    const detached = new Set<string>()
    for (const stage of outcome.value.stages) {
      if (stage.kind === "detach") {
        for (const event of stage.events) if (event.kind === "write" && init.has(event.address)) detached.add(event.address)
      }
      if (stage.kind !== "cleanup") continue
      const rt = stage.fiber.rt
      if (stage.incomplete !== undefined || stage.outcome === "await") {
        const reason = stage.incomplete ?? "Cleanup awaits an unresolved continuation."
        evidence.incomplete(THROWS, stage.node, rt.component.name, reason)
        if (init.size) evidence.incomplete(STALE, stage.node, rt.component.name, reason)
        continue
      }
      const exit = stage.outcome === "throw" ? "Exceptional" : "Normal"
      await evidence.project(
        rt,
        opts,
        THROWS,
        stage.node,
        state,
        "react/RenderCommit",
        "CompletesOnUnmount(" + exit + ")",
        "The executed effect cleanup completes without throwing.",
        (inputs) => ({
          message: "An effect cleanup throws on a reachable unmount path.",
          counterexample: withInputs(`Unmount -> ${traceText(stage)}.`, inputs),
        })
      )
      for (const [address, value] of init) await checkGeneration(stage, state, address, value, detached, evidence, opts)
    }
  }
}

export const verifyRefsLifecycle = async (files: readonly ReactTreeSourceFile[], opts: ReactTreeDeepOptions = {}): Promise<ReactTreeCheckResult> =>
  runTreePass(
    files,
    opts,
    "commit-order",
    [CALLBACK, STALE, THROWS, HANDLE],
    async (source, evidence) => {
      for (const path of source.paths) {
        if (path.server && opts.renderEnvironment === "server") continue
        for (const fiber of path.fibers) await checkHandles(fiber, path.state, HANDLE, evidence, opts)
        for (const outcome of await mountTree(path)) {
          if (outcome.kind !== "done") continue
          for (const stage of outcome.value.stages) await checkAttach(stage, outcome.state, evidence, opts)
          await checkCleanup(path, outcome.value, evidence, opts)
        }
      }
    },
    projectRefCommits
  )
