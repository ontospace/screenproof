// P29 fine-grained reactive signal graph checker for cycles, diamond glitches, and unbatched cross-invariants.
import type { ProofLevel } from "../../receipt"

export type SchedulerMode = "push-naive" | "topological-epoch" | "push-pull-epoch"

export type SignalNode =
  | {
      readonly id: string
      readonly kind: "source"
      readonly initialValue?: unknown
    }
  | {
      readonly id: string
      readonly kind: "computed"
      readonly deps: readonly string[]
      /** Optional conditional/dynamic deps that may become active at runtime. */
      readonly dynamicDeps?: readonly string[]
      readonly compute?: (values: Readonly<Record<string, unknown>>) => Promise<unknown>
    }
  | {
      readonly id: string
      readonly kind: "effect"
      readonly deps: readonly string[]
      readonly dynamicDeps?: readonly string[]
    }

export interface SignalInvariant {
  readonly id: string
  readonly signals: readonly string[]
  readonly predicate: (values: Readonly<Record<string, unknown>>) => boolean
}

export interface SignalUpdateBatch {
  readonly name: string
  readonly batched: boolean
  readonly scenario?: string
  readonly writes: readonly { readonly signalId: string; readonly value: unknown }[]
}

export interface SignalGraph {
  readonly scheduler: SchedulerMode
  readonly nodes: readonly SignalNode[]
  readonly invariants?: readonly SignalInvariant[]
  readonly updates?: readonly SignalUpdateBatch[]
}

export type SignalFindingCode =
  | "signal-model-incomplete"
  | "signal-cycle"
  | "dynamic-signal-cycle"
  | "unknown-dependency"
  | "diamond-glitch-risk"
  | "diamond-glitch-witness"
  | "unbatched-invariant-violation"

export interface SignalFinding {
  readonly code: SignalFindingCode
  readonly severity: "error" | "warn" | "inconclusive"
  readonly nodeId: string
  readonly level?: ProofLevel
  readonly message: string
  readonly counterexample?: string
}

export interface SignalReport {
  readonly ok: boolean
  readonly proofLevel: ProofLevel
  readonly complete: boolean
  readonly topologicalOrder: readonly string[]
  readonly diamonds: readonly { readonly source: string; readonly sink: string; readonly paths: readonly (readonly string[])[] }[]
  readonly findings: readonly SignalFinding[]
}

const getStaticDeps = (node: SignalNode): readonly string[] => (node.kind === "source" ? [] : node.deps)

const getAllDeps = (node: SignalNode): readonly string[] => (node.kind === "source" ? [] : [...node.deps, ...(node.dynamicDeps ?? [])])

const findCycles = (nodeMap: ReadonlyMap<string, SignalNode>, includeDynamic: boolean): string[][] => {
  const color = new Map<string, 0 | 1 | 2>()
  const stack: string[] = []
  const cycles: string[][] = []
  const seenSig = new Set<string>()

  const dfs = (id: string): void => {
    color.set(id, 1)
    stack.push(id)
    const node = nodeMap.get(id)
    if (node !== undefined) {
      const deps = includeDynamic ? getAllDeps(node) : getStaticDeps(node)
      for (const dep of deps) {
        if (!nodeMap.has(dep)) continue
        const c = color.get(dep) ?? 0
        if (c === 1) {
          const idx = stack.indexOf(dep)
          const cyc = [...stack.slice(idx), dep]
          const sig = cyc.join("->")
          if (!seenSig.has(sig)) {
            seenSig.add(sig)
            cycles.push(cyc)
          }
        } else if (c === 0) {
          dfs(dep)
        }
      }
    }
    stack.pop()
    color.set(id, 2)
  }

  for (const id of nodeMap.keys()) {
    if ((color.get(id) ?? 0) === 0) dfs(id)
  }
  return cycles
}

const computeTopologicalOrder = (nodeMap: ReadonlyMap<string, SignalNode>): string[] => {
  const visited = new Set<string>()
  const visiting = new Set<string>()
  const order: string[] = []

  const visit = (id: string): void => {
    if (visited.has(id) || visiting.has(id)) return
    visiting.add(id)
    const node = nodeMap.get(id)
    if (node !== undefined) {
      for (const dep of getStaticDeps(node)) {
        if (nodeMap.has(dep)) visit(dep)
      }
    }
    visiting.delete(id)
    visited.add(id)
    order.push(id)
  }

  for (const id of nodeMap.keys()) visit(id)
  return order
}

const evalTopological = async (
  nodeMap: ReadonlyMap<string, SignalNode>,
  order: readonly string[],
  baseValues: Readonly<Record<string, unknown>>
): Promise<Record<string, unknown>> => {
  const values: Record<string, unknown> = { ...baseValues }
  for (const id of order) {
    const node = nodeMap.get(id)
    if (node?.kind === "computed" && node.compute !== undefined) {
      values[id] = await node.compute(values)
    }
  }
  return values
}

const findDiamonds = (nodeMap: ReadonlyMap<string, SignalNode>): { source: string; sink: string; paths: string[][] }[] => {
  const dependents = new Map<string, Set<string>>([...nodeMap.keys()].map((id) => [id, new Set()]))
  const indegree = new Map<string, number>()
  for (const node of nodeMap.values()) {
    const deps = new Set(getAllDeps(node).filter((dep) => nodeMap.has(dep)))
    indegree.set(node.id, deps.size)
    for (const dep of deps) dependents.get(dep)?.add(node.id)
  }
  const order = [...indegree].flatMap(([id, count]) => (count === 0 ? [id] : []))
  for (const parent of order) {
    for (const next of dependents.get(parent) ?? []) {
      const count = (indegree.get(next) ?? 1) - 1
      indegree.set(next, count)
      if (count === 0) order.push(next)
    }
  }
  const result: { source: string; sink: string; paths: string[][] }[] = []
  for (const [i, source] of order.entries()) {
    const witnesses = new Map<string, string[][]>([[source, [[source]]]])
    for (const node of order.slice(i)) {
      for (const path of witnesses.get(node) ?? []) {
        for (const next of dependents.get(node) ?? []) {
          const found = witnesses.get(next) ?? []
          if (found.length < 2) witnesses.set(next, [...found, [...path, next]])
        }
      }
    }
    for (const [sink, paths] of witnesses) {
      if (paths.length > 1) result.push({ source, sink, paths })
    }
  }
  return result
}

/**
 * Verify P29 fine-grained reactive signal graphs for static/dynamic cycles,
 * diamond-dependency glitches under non-epoch schedulers, and unbatched
 * multi-signal cross-invariant violations.
 */
export const verifySignalGraph = async (graph: SignalGraph): Promise<SignalReport> => {
  const nodeMap = new Map<string, SignalNode>()
  const findings: SignalFinding[] = []
  for (const node of graph.nodes) {
    if (nodeMap.has(node.id)) findings.push({ code: "signal-model-incomplete", severity: "inconclusive", nodeId: node.id, message: "Two nodes share this signal graph identity." })
    nodeMap.set(node.id, node)
  }

  // 1. Validate dependencies
  for (const node of graph.nodes) {
    for (const dep of getAllDeps(node)) {
      if (!nodeMap.has(dep)) {
        findings.push({
          code: "unknown-dependency",
          severity: "error",
          nodeId: node.id,
          message: `Node "${node.id}" depends on unknown signal "${dep}".`,
        })
      }
    }
  }

  // 2. Static cycle detection
  const staticCycles = findCycles(nodeMap, false)
  const staticSigs = new Set(staticCycles.map((c) => c.join("->")))
  for (const cyc of staticCycles) {
    findings.push({
      code: "signal-cycle",
      severity: "error",
      nodeId: cyc[0] ?? "",
      message: `Static reactive cycle detected: ${cyc.join(" -> ")}.`,
      counterexample: cyc.join(" -> "),
    })
  }

  // 3. Dynamic cycle detection
  const allCycles = findCycles(nodeMap, true)
  for (const cyc of allCycles) {
    const sig = cyc.join("->")
    if (staticSigs.has(sig)) continue
    findings.push({
      code: "dynamic-signal-cycle",
      severity: "error",
      nodeId: cyc[0] ?? "",
      message: `Dynamic reactive cycle detected via conditional dependency: ${cyc.join(" -> ")}.`,
      counterexample: cyc.join(" -> "),
    })
  }

  const order = computeTopologicalOrder(nodeMap)
  const diamonds = findDiamonds(nodeMap)

  // 4. Diamond-dependency glitch detection
  const isEpochAtomic = graph.scheduler === "topological-epoch" || graph.scheduler === "push-pull-epoch"
  if (!isEpochAtomic && diamonds.length > 0) {
    for (const d of diamonds) {
      findings.push({
        code: "diamond-glitch-risk",
        severity: "error",
        nodeId: d.sink,
        message: `Diamond dependency (${d.source} => ${d.sink}) can glitch under "${graph.scheduler}" scheduler.`,
        counterexample: d.paths.map((p) => p.join("->")).join(" | "),
      })
    }
  }

  // 5. Simulate updates for concrete diamond glitch witnesses & unbatched cross-invariants
  const baseValues: Record<string, unknown> = {}
  for (const node of graph.nodes) {
    if (node.kind === "source") baseValues[node.id] = node.initialValue
  }
  const evalSnapshot = async (base: Readonly<Record<string, unknown>>) => {
    try {
      return await evalTopological(nodeMap, order, base)
    } catch {
      if (!findings.some((f) => f.code === "signal-model-incomplete" && f.nodeId === "<compute>")) {
        findings.push({
          code: "signal-model-incomplete",
          severity: "inconclusive",
          nodeId: "<compute>",
          message: "A compute callback could not be evaluated for this graph snapshot.",
        })
      }
      return { ...base }
    }
  }
  let state = await evalSnapshot(baseValues)
  const initial = state
  let scenario: string | undefined

  for (const update of graph.updates ?? []) {
    if (update.scenario !== undefined && scenario !== update.scenario) state = initial
    scenario = update.scenario
    const checkInvariants = (snapshot: Readonly<Record<string, unknown>>, label: string, extra?: Record<string, unknown>): void => {
      for (const inv of graph.invariants ?? []) {
        if (!inv.predicate(snapshot)) {
          findings.push({
            code: "unbatched-invariant-violation",
            severity: "error",
            nodeId: inv.id,
            message: label.replace("$INV", inv.id),
            counterexample: JSON.stringify(extra !== undefined ? { ...extra, snapshot } : snapshot),
          })
        }
      }
    }

    if (isEpochAtomic) {
      const nextBase = { ...state }
      for (const w of update.writes) nextBase[w.signalId] = w.value
      const nextState = await evalSnapshot(nextBase)
      if (!update.batched && update.writes.length > 1) {
        // Even with epoch-atomic diamonds, separate unbatched source writes commit sequentially
        let stepState = { ...state }
        for (let i = 0; i < update.writes.length - 1; i += 1) {
          const w = update.writes[i]!
          stepState = await evalSnapshot({ ...stepState, [w.signalId]: w.value })
          checkInvariants(stepState, `Unbatched update "${update.name}" violates invariant "$INV" after writing "${w.signalId}".`, { afterWrite: w })
        }
      }
      checkInvariants(
        nextState,
        update.batched ? `Batched update "${update.name}" ends in state violating invariant "$INV".` : `Update "${update.name}" ends in state violating invariant "$INV".`
      )
      state = nextState
      continue
    }

    // push-naive: check both unbatched writes AND naive DFS diamond glitch on sink
    let stepState = { ...state }
    for (let wi = 0; wi < update.writes.length; wi += 1) {
      const w = update.writes[wi]!
      const consistent = await evalSnapshot({ ...stepState, [w.signalId]: w.value })
      // Naive push along first branch before second branch updates
      for (const d of diamonds) {
        if (d.source !== w.signalId) continue
        const sinkNode = nodeMap.get(d.sink)
        const firstPath = d.paths[0]
        if (sinkNode?.kind !== "computed" || sinkNode.compute === undefined || firstPath === undefined) continue
        const glitchState: Record<string, unknown> = { ...stepState, [w.signalId]: w.value }
        for (let i = 1; i < firstPath.length - 1; i += 1) {
          const midId = firstPath[i]
          if (midId === undefined) continue
          const midNode = nodeMap.get(midId)
          if (midNode?.kind === "computed" && midNode.compute !== undefined) {
            glitchState[midId] = await midNode.compute(glitchState)
          }
        }
        const glitchValue = await sinkNode.compute(glitchState)
        const trueValue = consistent[d.sink]
        if (!Object.is(glitchValue, trueValue)) {
          findings.push({
            code: "diamond-glitch-witness",
            severity: "error",
            nodeId: d.sink,
            message: `Concrete glitch on "${d.sink}" during "${update.name}": observed ${JSON.stringify(glitchValue)} before settling to ${JSON.stringify(trueValue)}.`,
            counterexample: `write ${w.signalId}=${JSON.stringify(w.value)} -> ${d.sink}=${JSON.stringify(glitchValue)} != ${JSON.stringify(trueValue)}`,
          })
        }
      }
      stepState = consistent
      if (!update.batched && wi < update.writes.length - 1) {
        checkInvariants(stepState, `Unbatched update "${update.name}" violates invariant "$INV" after writing "${w.signalId}".`, { afterWrite: w })
      }
    }
    checkInvariants(
      stepState,
      update.batched ? `Batched update "${update.name}" ends in state violating invariant "$INV".` : `Update "${update.name}" ends in state violating invariant "$INV".`
    )
    state = stepState
  }

  return {
    ok: findings.every((f) => f.severity === "warn"),
    complete: findings.every((f) => f.severity !== "inconclusive"),
    proofLevel: "model-checked",
    topologicalOrder: order,
    diamonds,
    findings,
  }
}
