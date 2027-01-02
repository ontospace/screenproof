import { isSelected } from "../../../kernel/analysis"
import { ReactExplorationLimit, type RunState } from "../../react/model"
import { entryScope } from "./entry-scope"
import { DeepEvidence } from "./evidence"
import type { ReactTreeDeepFinding, ReactTreeDeepOptions, ReactTreeSourceFile } from "./index"
import { sharedSourceTree, type Fiber, type HostElement, type SourceTree, type TreePath } from "./runtime"

// A tree can be shared by all passes. Their mutable exploration counters cannot.
// Keep the ownership relation (including fiber identity in postorder) intact.
const consumerView = (tree: SourceTree, opts: ReactTreeDeepOptions): SourceTree => {
  const budgets = new Map<TreePath["root"], NonNullable<RunState["work"]>>()
  const withBudget = (root: TreePath["root"], state: RunState): RunState => {
    const work = budgets.get(root) ?? { remaining: opts.maxStateCells ?? 1_000_000, signal: opts.signal }
    budgets.set(root, work)
    return { ...state, work }
  }
  const paths = tree.paths.map((path): TreePath => {
    const remap = new Map<Fiber, Fiber>(),
      hosts = new Map<HostElement, HostElement>()
    const copyFiber = (f: Fiber): Fiber => {
      const saved = remap.get(f)
      if (saved) return saved
      const next = { ...f, state: withBudget(path.root, f.state), ...(f.parent ? { parent: copyFiber(f.parent) } : {}) }
      remap.set(f, next)
      return next
    }
    const copyHost = (h: HostElement): HostElement => {
      const saved = hosts.get(h)
      if (saved) return saved
      const next = { ...h, fiber: copyFiber(h.fiber) }
      hosts.set(h, next)
      return next
    }
    return {
      ...path,
      state: withBudget(path.root, path.state),
      fibers: path.fibers.map(copyFiber),
      hosts: path.hosts.map(copyHost),
      preOrder: path.preOrder.map((n) => (n.kind === "fiber" ? { kind: "fiber", fiber: copyFiber(n.fiber) } : { kind: "host", host: copyHost(n.host) })),
      postOrder: path.postOrder.map((n) => (n.kind === "fiber" ? { kind: "fiber", fiber: copyFiber(n.fiber) } : { kind: "host", host: copyHost(n.host) })),
    }
  })
  return { ...tree, paths, roots: tree.roots.map((root) => ({ ...root, state: withBudget(root.rt, root.state) })) }
}

export const checksRule = (opts: ReactTreeDeepOptions, code: string): boolean => opts.enabledRuleIds === undefined || isSelected("deep/react/" + code, opts.enabledRuleIds)

export const runTreePass = async (
  files: readonly ReactTreeSourceFile[],
  opts: ReactTreeDeepOptions,
  check: ReactTreeDeepFinding["check"],
  rules: readonly string[],
  verify: (source: SourceTree, evidence: DeepEvidence) => Promise<void>,
  project?: (source: SourceTree) => SourceTree | Promise<SourceTree>
) => {
  const evidence = new DeepEvidence(check)
  if (!rules.some((code) => checksRule(opts, code))) return evidence.report()
  const shared = await sharedSourceTree(files, opts)
  if (!shared) return evidence.report()
  try {
    const view = consumerView(shared, opts)
    const source = project ? await project(view) : view
    // Hydration lowers the root itself in the two host environments. Once the
    // root is resolved, it does not depend on any default client-only paths.
    for (const gap of source.incomplete) {
      const affected = gap.phase === "tree" ? rules.filter((id) => id !== "react-hydration-nondeterministic-render") : rules
      const scope = gap.entry && (await entryScope(source.program, gap.entry))
      evidence.limit(affected, gap.reason, scope)
    }
    await verify(source, evidence)
    if (opts.signal?.aborted) evidence.limit(rules, "React tree verification was cancelled.")
  } catch (error) {
    if (!(error instanceof ReactExplorationLimit)) throw error
    evidence.limit(rules, error.message)
  }
  return evidence.report()
}
