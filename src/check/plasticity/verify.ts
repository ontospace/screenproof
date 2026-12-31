// lemmascript-exempt(io-adapter): P10 weak (observational) bisimulation via partition refinement abstracting silent tau steps.
import { expandStatechart } from "../statechart/expand"
import type { Statechart } from "../statechart/types"
import { isPlasticityClean, isSameBlock } from "./rules"
import type { MultiSurfacePlasticityReport, PlasticityLts, PlasticityOptions, PlasticityReport } from "./types"

const TAU = "tau"

/** Convert a hierarchical/parallel `Statechart` into a `PlasticityLts` (unguarded/unkeyed transitions become `tau`). */
export const statechartToPlasticityLts = (chart: Statechart): PlasticityLts => {
  const expanded = expandStatechart(chart)
  const states = expanded.configurations.map((cfg) => cfg.key)
  const recoveryTargets = expanded.configurations.filter((cfg) => cfg.isRecoveryTarget).map((cfg) => cfg.key)
  const transitions = expanded.edges.map((edge) => ({
    from: edge.fromKey,
    to: edge.toKey,
    label: edge.actionKey ?? (edge.kind === "recovery" ? `recovery:${edge.event}` : TAU),
    isRecovery: edge.kind === "recovery",
  }))
  return {
    id: chart.id,
    initial: expanded.initialKey ?? chart.initial,
    states,
    recoveryTargets,
    transitions,
  }
}

interface WeakModel {
  readonly id: string
  readonly initial: number
  readonly count: number
  readonly recoveryFlag: Uint8Array
  readonly tauClosure: number[][]
  readonly weakSteps: Map<string, number[][]>
  readonly observableActions: Set<string>
  readonly recoveryActions: Set<string>
}

const buildWeakModel = (lts: PlasticityLts, offset: number): WeakModel => {
  const stateIndex = new Map<string, number>()
  lts.states.forEach((s, i) => stateIndex.set(s, i))
  const n = lts.states.length
  const recoverySet = new Set(lts.recoveryTargets ?? [])
  const recoveryFlag = new Uint8Array(n)
  lts.states.forEach((s, i) => {
    if (recoverySet.has(s)) recoveryFlag[i] = 1
  })

  const tauAdj: number[][] = Array.from({ length: n }, () => [])
  const actionAdj = new Map<string, number[][]>()
  const observableActions = new Set<string>()
  const recoveryActions = new Set<string>()

  for (const tx of lts.transitions) {
    const u = stateIndex.get(tx.from)
    const v = stateIndex.get(tx.to)
    if (u === undefined || v === undefined) continue
    if (tx.label === TAU || tx.label.length === 0) {
      tauAdj[u]?.push(v)
    } else {
      observableActions.add(tx.label)
      if (tx.isRecovery === true) recoveryActions.add(tx.label)
      let adj = actionAdj.get(tx.label)
      if (adj === undefined) {
        adj = Array.from({ length: n }, () => [])
        actionAdj.set(tx.label, adj)
      }
      adj[u]?.push(v)
    }
  }

  // Reflexive-transitive tau closure per state.
  const tauClosure: number[][] = Array.from({ length: n }, (_, start) => {
    const visited = new Set<number>([start])
    const queue = [start]
    let head = 0
    while (head < queue.length) {
      const cur = queue[head]
      head += 1
      if (cur === undefined) break
      for (const nxt of tauAdj[cur] ?? []) {
        if (!visited.has(nxt)) {
          visited.add(nxt)
          queue.push(nxt)
        }
      }
    }
    return [...visited].map((i) => i + offset)
  })

  // Weak observable steps: tau* · a · tau*
  const weakSteps = new Map<string, number[][]>()
  for (const action of observableActions) {
    const adj = actionAdj.get(action)
    const perState: number[][] = Array.from({ length: n }, (_, s) => {
      const afterFirstTau = tauClosure[s] ?? []
      const targets = new Set<number>()
      for (const midGlobal of afterFirstTau) {
        const mid = midGlobal - offset
        for (const afterAct of adj?.[mid] ?? []) {
          for (const endGlobal of tauClosure[afterAct] ?? []) {
            targets.add(endGlobal)
          }
        }
      }
      return [...targets]
    })
    weakSteps.set(action, perState)
  }

  return {
    id: lts.id,
    initial: (stateIndex.get(lts.initial) ?? 0) + offset,
    count: n,
    recoveryFlag,
    tauClosure,
    weakSteps,
    observableActions,
    recoveryActions,
  }
}

const findDistinguishingTrace = (modelA: WeakModel, modelB: WeakModel, partition: Int32Array, alphabet: readonly string[], maxDepth: number): string[] | undefined => {
  const getWeak = (globalState: number, action: string): number[] => {
    if (globalState < modelA.count) return modelA.weakSteps.get(action)?.[globalState] ?? []
    return modelB.weakSteps.get(action)?.[globalState - modelA.count] ?? []
  }

  const visited = new Set<string>([`${modelA.initial}|${modelB.initial}`])
  const queue: { a: number; b: number; trace: string[] }[] = [{ a: modelA.initial, b: modelB.initial, trace: [] }]
  let head = 0
  while (head < queue.length) {
    const cur = queue[head]
    head += 1
    if (cur === undefined) break
    if (cur.trace.length >= maxDepth) continue

    for (const action of alphabet) {
      const nextA = getWeak(cur.a, action)
      const nextB = getWeak(cur.b, action)
      const blocksA = new Set(nextA.map((s) => partition[s] ?? -1))
      const blocksB = new Set(nextB.map((s) => partition[s] ?? -1))
      const onlyA = nextA.find((s) => !blocksB.has(partition[s] ?? -1))
      if (onlyA !== undefined) return [...cur.trace, action]
      const onlyB = nextB.find((s) => !blocksA.has(partition[s] ?? -1))
      if (onlyB !== undefined) return [...cur.trace, action]

      for (const sa of nextA) {
        const ba = partition[sa] ?? -1
        for (const sb of nextB) {
          const bb = partition[sb] ?? -1
          if (isSameBlock(ba, bb)) continue
          const pairKey = `${sa}|${sb}`
          if (!visited.has(pairKey)) {
            visited.add(pairKey)
            queue.push({ a: sa, b: sb, trace: [...cur.trace, action] })
          }
        }
      }
    }
  }
  return undefined
}

/** Check P10 weak (observational) bisimulation via partition refinement between two LTS models. */
export const checkWeakBisimulation = (surfaceA: PlasticityLts, surfaceB: PlasticityLts, options?: PlasticityOptions): PlasticityReport => {
  const preserveRecovery = options?.preserveRecoveryTargets ?? true
  const maxWitnessDepth = options?.maxWitnessDepth ?? 12

  const modelA = buildWeakModel(surfaceA, 0)
  const modelB = buildWeakModel(surfaceB, modelA.count)
  const total = modelA.count + modelB.count
  const alphabet = [...new Set([...modelA.observableActions, ...modelB.observableActions])].sort()

  const missingInB = [...modelA.observableActions].filter((a) => !modelB.observableActions.has(a)).sort()
  const missingInA = [...modelB.observableActions].filter((a) => !modelA.observableActions.has(a)).sort()
  const recoveryMismatch = [
    ...new Set([...[...modelA.recoveryActions].filter((a) => !modelB.recoveryActions.has(a)), ...[...modelB.recoveryActions].filter((a) => !modelA.recoveryActions.has(a))]),
  ].sort()

  if ((modelA.count === 0) !== (modelB.count === 0)) {
    return {
      ok: false,
      equivalent: false,
      surfaceA: surfaceA.id,
      surfaceB: surfaceB.id,
      partitionCount: 0,
      missingInB,
      missingInA,
      recoveryMismatch,
      reason: "One surface has no reachable states while the other is non-empty.",
    }
  }

  // Initial partition: optionally separate recovery targets from non-recovery states.
  const partition = new Int32Array(total)
  if (preserveRecovery) {
    for (let i = 0; i < modelA.count; i += 1) partition[i] = modelA.recoveryFlag[i] ?? 0
    for (let i = 0; i < modelB.count; i += 1) partition[modelA.count + i] = modelB.recoveryFlag[i] ?? 0
  }

  const getWeak = (s: number, action: string): number[] => (s < modelA.count ? (modelA.weakSteps.get(action)?.[s] ?? []) : (modelB.weakSteps.get(action)?.[s - modelA.count] ?? []))
  const getTau = (s: number): number[] => (s < modelA.count ? (modelA.tauClosure[s] ?? []) : (modelB.tauClosure[s - modelA.count] ?? []))

  // Iterative partition refinement until fixed point.
  const initialBlocks = new Set<number>()
  for (let i = 0; i < total; i += 1) initialBlocks.add(partition[i] ?? 0)
  let changed = true
  let blockCount = initialBlocks.size
  while (changed) {
    changed = false
    const nextPartition = new Int32Array(total)
    const sigToBlock = new Map<string, number>()
    let nextId = 0

    for (let s = 0; s < total; s += 1) {
      const curBlock = partition[s] ?? 0
      const parts: string[] = [`b:${curBlock}`]

      // Tau closure reachability blocks.
      const tauBlocks = [...new Set(getTau(s).map((t) => partition[t] ?? 0))].sort((x, y) => x - y)
      parts.push(`t:${tauBlocks.join(",")}`)

      // Weak observable transition blocks per action.
      for (const action of alphabet) {
        const destBlocks = [...new Set(getWeak(s, action).map((t) => partition[t] ?? 0))].sort((x, y) => x - y)
        if (destBlocks.length > 0) parts.push(`${action}:${destBlocks.join(",")}`)
      }

      const sig = parts.join("|")
      let assigned = sigToBlock.get(sig)
      if (assigned === undefined) {
        assigned = nextId
        sigToBlock.set(sig, assigned)
        nextId += 1
      }
      nextPartition[s] = assigned
    }

    if (nextId !== blockCount) {
      changed = true
      blockCount = nextId
    }
    partition.set(nextPartition)
  }

  const equiv = total === 0 || (isSameBlock(partition[modelA.initial] ?? -1, partition[modelB.initial] ?? -2) && isPlasticityClean(recoveryMismatch.length))

  const distinguishingTrace = equiv ? undefined : findDistinguishingTrace(modelA, modelB, partition, alphabet, maxWitnessDepth)
  const reason = equiv
    ? undefined
    : recoveryMismatch.length > 0
      ? `Recovery action mismatch: [${recoveryMismatch.join(", ")}].`
      : distinguishingTrace !== undefined && distinguishingTrace.length > 0
        ? `Observable behavior diverges after trace [${distinguishingTrace.join(" -> ")}].`
        : "Initial states fall into different weak-bisimulation equivalence blocks."

  return {
    ok: equiv,
    equivalent: equiv,
    surfaceA: surfaceA.id,
    surfaceB: surfaceB.id,
    partitionCount: blockCount,
    missingInB,
    missingInA,
    recoveryMismatch,
    ...(distinguishingTrace !== undefined ? { distinguishingTrace } : {}),
    ...(reason !== undefined ? { reason } : {}),
  }
}

/** Check plasticity equivalence directly between two `Statechart` models using weak bisimulation. */
export const checkPlasticityEquivalence = (surfaceA: Statechart, surfaceB: Statechart, options?: PlasticityOptions): PlasticityReport =>
  checkWeakBisimulation(statechartToPlasticityLts(surfaceA), statechartToPlasticityLts(surfaceB), options)

/** Check weak bisimulation equivalence for multiple platform surfaces (e.g. mobile, narrow) against a reference surface (e.g. web). */
export const checkMultiSurfacePlasticity = (reference: PlasticityLts, variants: readonly PlasticityLts[], options?: PlasticityOptions): MultiSurfacePlasticityReport => {
  const pairs = variants.map((v) => checkWeakBisimulation(reference, v, options))
  return {
    ok: pairs.every((p) => p.ok),
    referenceSurface: reference.id,
    pairs,
  }
}
