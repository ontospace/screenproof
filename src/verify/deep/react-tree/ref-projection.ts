import { concrete, hasOpaque } from "../../react/values"
import { fork, type Element, type Outcome, type RunState, type Value } from "../../react/model"
import { apiName, buildPath, calls, type RootEnvironment, type SourceTree, type TreePath } from "./runtime"
import { mountTree, unmountTree } from "./commit-runtime"

// Only host attachment sites affect this projection. No callback refs,
// local child components, visibility boundaries, or refs under variable
// multiplicity: those require the ordinary compositional tree pass.
const attachmentOrder = (state: RunState, output: Value): Element[] | undefined => {
  const sites: Element[] = []
  const walk = (raw: Value, fixed: boolean): boolean => {
    const v = concrete(raw)
    if (v.kind === "list") return (v.materialized ?? v.trials.map((t) => t.output)).every((child) => walk(child, false))
    if (v.kind !== "jsx") return v.kind === "literal" || v.kind === "calc" || v.kind === "atom"
    const host = v.type?.kind === "literal" && typeof v.type.value === "string"
    const fragment = (v.type === undefined && v.tag === "Fragment") || apiName(v.type) === "react:Fragment" || apiName(v.type) === "react:StrictMode"
    if (!host && !fragment && v.type?.kind !== "atom") return false
    const ref = v.props.get("ref")
    if (ref !== undefined) {
      if (!host || !fixed || !state.refs.some((binding) => binding.ref === ref)) return false
      sites.push(v)
    }
    if (!host && !fragment) {
      for (const prop of v.props.values()) {
        const arg = concrete(prop)
        if (arg.kind !== "atom" && arg.kind !== "literal" && arg.kind !== "calc" && arg.kind !== "heap") return false
        if (arg.kind === "heap" && arg.type !== "object") return false
      }
    }
    return v.children.every((child) => walk(child, fixed && (host || fragment)))
  }
  return walk(output, true) ? sites : undefined
}

const sameStore = <T>(before: ReadonlyMap<string, T>, after: ReadonlyMap<string, T>) => {
  for (const [key, value] of before) if (after.get(key) !== value) return false
  return true
}

// A JSX expression can write through aliases, call hooks, schedule work,
// or mutate captured lexical bindings. Inspect the evaluated stores and
// events, including callbacks inside map. Fresh mapper-local bindings are
// unreachable after return unless a write publishes them to the prefix.
const preservesCommit = (before: RunState, after: RunState): boolean => {
  if (after.pathLimitReached || !after.events || !before.events) return false
  if (
    after.hooks.length !== before.hooks.length ||
    after.effects.length !== before.effects.length ||
    after.updates.length !== before.updates.length ||
    after.deferred.length !== before.deferred.length ||
    after.resources.size !== before.resources.size ||
    after.settled.size !== before.settled.size ||
    after.initializedModules.size !== before.initializedModules.size ||
    !sameStore(before.env, after.env) ||
    !sameStore(before.heap, after.heap) ||
    !sameStore(before.resources, after.resources) ||
    !sameStore(before.settled, after.settled)
  )
    return false
  for (const [key, gap] of after.gaps) if (!before.gaps.has(key) && !gap.opaqueCall) return false
  for (const event of after.events.slice(before.events.length)) {
    if (event.kind === "read" || event.kind === "call") continue
    if (event.kind !== "write" || !after.env.has(event.address)) return false
    const frame = Number(event.address.split(":", 1)[0])
    if (!Number.isSafeInteger(frame) || frame < before.nextId) return false
  }
  return true
}

type Completed = Extract<Outcome<Value>, { kind: "done" }>
const representative = (before: RunState, paths: readonly Outcome<Value>[]): Completed | undefined => {
  let best: Completed | undefined
  let expected: Element[] | undefined
  for (const candidate of paths) {
    if (candidate.kind !== "done" || !preservesCommit(before, candidate.state)) return undefined
    const sites = attachmentOrder(before, candidate.value)
    if (!sites?.length) return undefined
    expected ??= sites
    if (expected.length !== sites.length || sites.some((site, i) => site.node !== expected![i]!.node || site.props.get("ref") !== expected![i]!.props.get("ref"))) return undefined
    if ([...candidate.state.choices.values()].some((c) => hasOpaque(c.test))) continue
    if (!best || candidate.state.choices.size < best.state.choices.size) best = candidate
  }
  return best
}

// Execute the shared effect closures without any predicates introduced by
// the JSX suffix. A commit which forks, depends on a new symbolic choice,
// or fails to complete cannot be represented by one path.
const deterministic = async (path: TreePath): Promise<boolean> => {
  const mounted = await mountTree(path)
  const first = mounted[0]
  if (mounted.length !== 1 || first?.kind !== "done") return false
  const unmounted = await unmountTree(path, first.value)
  const last = unmounted[0]
  if (unmounted.length !== 1 || last?.kind !== "done") return false
  if (last.state.choices.size !== path.state.choices.size || !sameStore(path.state.choices, last.state.choices)) return false
  return [...first.value.stages, ...last.value.stages].every(
    (stage) => stage.outcome === "done" && stage.incomplete === undefined && stage.events.every((e) => e.kind !== "read" || !["atom", "calc"].includes(concrete(e.value).kind))
  )
}

const compact = async (root: RootEnvironment): Promise<TreePath | undefined> => {
  let witness: RunState | undefined
  const rt = {
    ...root.rt,
    adapter: {
      ...root.rt.adapter,
      projectReturns(before: RunState, paths: readonly Outcome<Value>[]) {
        const path = representative(before, paths)
        if (!path || witness) return paths
        witness = path.state
        // The returned JSX may contain fresh identifiers. Never let a later
        // host allocation reuse one. The pre-return store holds the closures.
        before.nextId = path.state.nextId
        before.fuel = Math.min(...paths.map((p) => p.state.fuel))
        return [{ ...path, state: before }]
      },
    },
  }
  const results = await buildPath({ ...root, rt })
  const entry = results[0]
  if (!witness || results.length !== 1 || entry?.kind !== "done" || entry.value.fibers.length !== 1 || entry.state.pathLimitReached) return undefined
  if (calls(entry.state.events).some((e) => apiName(e.target) === "react:useImperativeHandle")) return undefined
  const path = { ...entry.value, state: entry.state, root: root.rt, server: root.server }
  if (!(await deterministic(path))) return undefined
  // Reachability is still an obligation. Keep the actual source predicates
  // of one member for the solver and concrete replay of a violation.
  return { ...path, state: { ...fork(path.state), choices: new Map(witness.choices) } }
}

export const projectRefCommits = async (source: SourceTree): Promise<SourceTree> => {
  const replacements = new Map<RootEnvironment["rt"], TreePath>()
  for (const entry of source.incomplete) {
    if (!entry.renderLimit) continue
    const root = source.roots.find((r) => r.rt === entry.rt)
    if (!root) continue
    const path = await compact(root)
    if (path) replacements.set(root.rt, path)
  }
  if (!replacements.size) return source
  return {
    ...source,
    incomplete: source.incomplete.filter((e) => !e.renderLimit || !replacements.has(e.rt)),
    paths: [...source.paths.filter((p) => !replacements.has(p.root)), ...replacements.values()],
  }
}
