import { ProjectionValues } from "./projection-values"
import { workFrame } from "./commit-composition"
import { registeredEvent } from "../../react/host-events"
import { checksRule, runTreePass } from "./pass"
import type { RunState, RuntimeEvent } from "../../react/model"
import { isCallable, mountTree, unmountTree, withHostEvent } from "./commit-runtime"
import { type DeepEvidence, withInputs } from "./evidence"
import { checkFlight } from "./flight-model"
import { checkHydrationRoots } from "./hydration-model"
import type { ReactTreeCheckResult, ReactTreeDeepOptions, ReactTreeSourceFile } from "./index"
import { checkClosedMoves } from "./closed-list"
import { checkKeys } from "./key-model"
import type { ReconcileQueries } from "./reconcile-composition"
import { apiName, calls, type Fiber, type TreePath } from "./runtime"

const HYDRATION = "react-hydration-nondeterministic-render"
const KEY = "react-unstable-or-duplicate-key"
const INDEX = "react-index-key-stateful-list"
const FLIGHT = "react-flight-non-serializable-prop"
const FLUSH = "react-flush-sync-reentry"
const ACTIVITY = "react-activity-hidden-effect-assumption"

const flushEvents = async (fiber: Fiber, raw: readonly RuntimeEvent[], state: RunState, evidence: DeepEvidence, opts: ReactTreeDeepOptions) => {
  for (const call of calls(raw)) {
    if (apiName(call.target) !== "host:flushSync") continue
    await evidence.project(
      fiber.rt,
      opts,
      FLUSH,
      call.node,
      state,
      "react/RenderCommit",
      "FlushAllowed(" + workFrame(call.phase) + ")",
      "The reached flushSync call runs outside commit or render.",
      (inputs) => ({
        message: `flushSync attempts a synchronous commit during ${call.phase}.`,
        counterexample: withInputs(`Enter ${call.phase} -> call ${call.node.getText()} while a render or synchronous commit is active.`, inputs),
      })
    )
  }
}

const checkFlush = async (tree: TreePath, evidence: DeepEvidence, opts: ReactTreeDeepOptions) => {
  for (const fiber of tree.fibers) await flushEvents(fiber, fiber.renderEvents, fiber.state, evidence, opts)
  for (const mount of await mountTree(tree)) {
    if (mount.kind !== "done") continue
    for (const stage of mount.value.stages) await flushEvents(stage.fiber, stage.events, mount.state, evidence, opts)
    for (const unmount of await unmountTree(tree, mount.value))
      if (unmount.kind === "done") for (const stage of unmount.value.stages) await flushEvents(stage.fiber, stage.events, unmount.state, evidence, opts)
    for (const host of tree.hosts) {
      if (host.hidden) continue
      for (const [attr, handler] of host.node.props) {
        if (!registeredEvent(host.node, attr) || !isCallable(handler)) continue
        for (const result of await withHostEvent(host, attr, handler, mount.state))
          await flushEvents(host.fiber, result.state.events?.slice(mount.state.events?.length ?? 0) ?? [], result.state, evidence, opts)
      }
    }
  }
}

const activityTransitions = async (paths: readonly TreePath[], evidence: DeepEvidence, opts: ReactTreeDeepOptions): Promise<void> => {
  for (const visible of paths) {
    const hidden = new Set(paths.filter((other) => other.root === visible.root).flatMap((other) => other.fibers.filter((fiber) => fiber.hidden).map((fiber) => fiber.id)))
    const affected = visible.fibers.filter((fiber) => !fiber.hidden && hidden.has(fiber.id))
    if (affected.length === 0) continue
    const selected = new Set(affected)
    for (const mount of await mountTree(visible)) {
      if (mount.kind !== "done") continue
      const subset = {
        ...mount.value,
        attached: mount.value.attached.filter((row) => selected.has(row.fiber)),
        setups: mount.value.setups.filter((row) => selected.has(row.fiber)),
      }
      if (subset.setups.length === 0) continue
      const startSites = new Set(mount.value.stages.filter((stage) => selected.has(stage.fiber)).flatMap((stage) => calls(stage.events).map((call) => call.node)))
      for (const hiddenState of await unmountTree({ ...visible, fibers: affected }, subset)) {
        if (hiddenState.kind !== "done") continue
        const after = hiddenState.state
        const gaps = [...after.gaps].filter(([key]) => !mount.state.gaps.has(key))
        for (const resource of mount.state.resources.values()) {
          if (!resource.active || !startSites.has(resource.node) || visible.state.resources.has(resource.id) || resource.family === "fetch") continue
          const owner = affected.find((fiber) => mount.value.stages.some((stage) => stage.fiber === fiber && calls(stage.events).some((call) => call.node === resource.node)))
          if (owner === undefined) continue
          if (gaps.length > 0) {
            evidence.incomplete(ACTIVITY, resource.node, owner.rt.component.name, gaps[0]![1].reason)
            continue
          }
          const ids = new ProjectionValues()
          const alive = [...after.resources.values()].filter((v) => v.active).map((v) => ids.id(v.id))
          await evidence.project(
            owner.rt,
            opts,
            ACTIVITY,
            resource.node,
            after,
            "react/ReconcileHydration",
            "ResourcePaused(ActivityState(Visible,0,true,true), Hidden, " + ids.id(resource.id) + ", {" + alive.join(", ") + "})",
            "The visible-to-hidden transition releases the modeled effect resource.",
            (inputs) => ({
              message: `An Activity child keeps a ${resource.family} live after its subtree becomes hidden.`,
              counterexample: withInputs(`Visible effect acquires ${resource.api} (${resource.id}) -> hide Activity and execute cleanup -> resource remains active.`, inputs),
            })
          )
        }
      }
    }
  }
}

export const verifyReconcileHydration = async (files: readonly ReactTreeSourceFile[], opts: ReactTreeDeepOptions = {}): Promise<ReactTreeCheckResult> =>
  runTreePass(files, opts, "identity-leak", [FLUSH, ACTIVITY, KEY, INDEX, FLIGHT, HYDRATION], async (source, evidence) => {
    const queries: ReconcileQueries = new Map()

    for (const path of source.paths) {
      if (checksRule(opts, KEY) || checksRule(opts, INDEX)) for (const fiber of path.fibers) await checkKeys(fiber, evidence, opts)
      if (checksRule(opts, FLIGHT)) await checkFlight(path, evidence, opts, queries)
      if (checksRule(opts, FLUSH)) await checkFlush(path, evidence, opts)
    }
    if (checksRule(opts, HYDRATION)) await checkHydrationRoots(source.roots, evidence, opts)
    if (checksRule(opts, ACTIVITY)) await activityTransitions(source.paths, evidence, opts)
    if (!checksRule(opts, INDEX)) return
    for (const path of source.paths) {
      const origin = source.roots.find((root) => root.rt === path.root)
      if (origin) await checkClosedMoves(origin, path, evidence, opts)
    }
  })
