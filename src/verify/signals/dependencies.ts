import { all, any, type Term } from "../auto-proof/float-terms"
import { decideReactiveEvidence, type ReactiveDecisionOptions } from "../symbolic-reactive-evidence"
import { reactiveFootprint } from "../symbolic-reactive-effects"
import { copyPath, type Flow } from "../symbolic-reactive-path-state"
import { createPathModel, initializePath, invokePath } from "../symbolic-reactive-paths"
import type { ReactiveProgram } from "../symbolic-reactive-program"
import type { SignalFinding } from "../../check/signals/index"

interface Edges {
  readonly unconditional: readonly string[]
  readonly conditional: readonly string[]
  readonly relation: ReadonlyMap<string, Term>
}

export interface SourceDependencyModel {
  readonly nodes: ReadonlyMap<string, Edges>
  readonly paths: readonly Flow[]
  readonly incomplete: readonly { readonly nodeId: string; readonly reason: string }[]
}

export const sourceDependencyModel = (program: ReactiveProgram): SourceDependencyModel => {
  const m = createPathModel(program)
  m.directDeriveReads = true
  const initial = initializePath(m)
  const nodes = new Map<string, Edges>()
  const paths: Flow[] = []
  const incomplete: SourceDependencyModel["incomplete"][number][] = []
  for (const [id, fn] of program.derived) {
    const executions = invokePath(m, copyPath(initial), fn, [])
    paths.push(...executions)
    const depsByPath = executions.map(({ state }) => ({
      fact: all(state.facts),
      reads: new Set(state.events.flatMap((e) => (e.kind === "read" && !e.deliberatelyUntracked ? [e.target] : []))),
    }))
    const complete = executions.length > 0 && executions.every(({ state }) => state.unknown.length === 0)
    const supported = new Set(depsByPath.flatMap((d) => [...d.reads]))
    const allDeps = complete ? supported : reactiveFootprint(program, fn, new Set(), false).reads
    const unconditional: string[] = []
    const conditional: string[] = []
    const relation = new Map<string, Term>()
    if (!complete) incomplete.push({ nodeId: id, reason: executions.find((e) => e.state.unknown.length > 0)?.state.unknown[0] ?? "Dependency callback has no modeled path" })
    for (const dep of allDeps) {
      const where = depsByPath.filter((d) => d.reads.has(dep))
      if (complete && where.length === depsByPath.length) unconditional.push(dep)
      else conditional.push(dep)
      if (complete) relation.set(dep, any(where.map((d) => d.fact)))
    }
    nodes.set(id, { unconditional, conditional, relation })
  }
  return { nodes, paths, incomplete }
}

/** Enumerate feasible combinations of tracked dependency edges. The proof concerns
 * the edges selected from one shared symbolic source snapshot. */
export const decideSourceDependencyCycles = async (
  model: SourceDependencyModel,
  display: (key: string) => string,
  opts: ReactiveDecisionOptions
): Promise<readonly SignalFinding[]> => {
  const { nodes } = model
  const derivedReach = (from: string) => {
    const e = nodes.get(from)
    return e !== undefined ? [...e.unconditional, ...e.conditional].filter((dep) => nodes.has(dep)).sort() : []
  }
  const activeCycles: { facts: Term[]; message: string }[] = []
  let steps = 0
  let opaque = false
  for (const id of [...nodes.keys()].sort()) {
    const canReturn = new Set([id])
    const pending = [id]
    while (pending.length > 0) {
      const last = pending.pop()!
      for (const k of nodes.keys()) {
        if (k < id || canReturn.has(k) || !derivedReach(k).includes(last)) continue
        canReturn.add(k)
        pending.push(k)
      }
    }
    const walk = (path: readonly string[], facts: readonly Term[], incomplete: boolean): void => {
      if (++steps > 25_000) return
      const here = path.at(-1)!
      for (const next of derivedReach(here)) {
        const rel = nodes.get(here)?.relation.get(next)
        const partial = incomplete || rel === undefined
        if (next === id) {
          if (partial) opaque = true
          else activeCycles.push({ facts: rel === undefined ? [...facts] : [...facts, rel], message: `Reactive cycle: ${[...path, id].map(display).join(" → ")}.` })
        } else if (canReturn.has(next) && !path.includes(next)) walk([...path, next], rel !== undefined ? [...facts, rel] : facts, partial)
      }
    }
    walk([id], [], false)
  }
  const result = await decideReactiveEvidence(
    {
      paths: model.paths,
      violations: activeCycles,
      incomplete: opaque
        ? [{ facts: [], message: "A cyclic dependency can use an opaque branch." }]
        : steps > 25_000
          ? [{ facts: [], message: "Dependency path enumeration exceeded 25000 states." }]
          : [],
    },
    "core/signal-proof",
    opts,
    "No source state enables the modeled derived dependency cycle."
  )
  if (result.status === "proved") return []
  return [
    {
      nodeId: "derived",
      code: result.status === "refuted" ? "dynamic-signal-cycle" : "signal-model-incomplete",
      severity: result.status === "refuted" ? "error" : "inconclusive",
      message: result.detail,
      level: result.level,
      ...(result.counterexample !== undefined ? { counterexample: result.counterexample } : {}),
    },
  ]
}
