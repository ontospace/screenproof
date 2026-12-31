// lemmascript-exempt(io-adapter): CFG fixed-point typestate solver and finding analyzer for resource lifetimes and Transferable detach ownership.
export type ResourceTypestateFindingCode =
  | "resource-leak-early-return"
  | "resource-leak-throw-path"
  | "resource-leak-missing-cleanup"
  | "resource-leak-use-effect"
  | "transferable-use-after-detach"
  | "sab-wait-on-main-thread"
  | "sab-non-atomic-shared-write"
export interface ResourceTypestateFinding {
  readonly code: ResourceTypestateFindingCode
  readonly severity: "error" | "warning"
  readonly line: number
  readonly resource: string
  readonly message: string
  readonly counterexample?: string
  readonly path?: readonly string[]
}

export type ResourceKind = "objectURL" | "observer" | "mediaStream" | "mediaTrack" | "gpuResource" | "audioContext" | "socket" | "streamReader"
export type Typestate = "Uninit" | "Live" | "Released" | "Detached" | "Leaked"
export type EdgeKind = "seq" | "back" | "throw" | "return"
export type CfgOp =
  | { readonly kind: "acquire"; readonly name: string; readonly resourceKind: ResourceKind; readonly line: number }
  | { readonly kind: "derive"; readonly name: string; readonly from: string; readonly line: number }
  | { readonly kind: "release" | "escape" | "detach" | "use" | "reinit"; readonly name: string; readonly line: number }
  | { readonly kind: "cleanup"; readonly vars: readonly string[]; readonly line: number }
  | { readonly kind: "may-throw"; readonly line: number }
export interface CfgNode {
  readonly id: number
  readonly line: number
  readonly label: string
  readonly ops: CfgOp[]
  readonly succs: { readonly to: number; readonly kind: EdgeKind }[]
}
export interface ResourceMeta {
  readonly kind: ResourceKind
  readonly line: number
  readonly nodeId: number
  readonly derivedFrom?: string
}
export interface CfgGraph {
  readonly nodes: CfgNode[]
  readonly entryId: number
  readonly exitId: number
  readonly resources: Map<string, ResourceMeta>
  readonly detachNodes: Map<string, { readonly nodeId: number; readonly line: number }>
  readonly inUseEffect: boolean
}
type StateMap = Map<string, Typestate>

const STATE_RANK: Readonly<Record<Typestate, number>> = { Uninit: 0, Released: 1, Live: 2, Detached: 3, Leaked: 4 }
const EXIT_CODE: Readonly<Record<string, ResourceTypestateFindingCode>> = {
  return: "resource-leak-early-return",
  throw: "resource-leak-throw-path",
  seq: "resource-leak-missing-cleanup",
  back: "resource-leak-missing-cleanup",
}

const joinState = (a: Typestate, b: Typestate): Typestate => (STATE_RANK[a] >= STATE_RANK[b] ? a : b)

const joinMaps = (dst: StateMap, src: StateMap): boolean => {
  let changed = false
  for (const [k, v] of src) {
    const prev = dst.get(k) ?? "Uninit"
    const next = joinState(prev, v)
    if (next !== prev) {
      dst.set(k, next)
      changed = true
    }
  }
  return changed
}

const releaseDerived = (name: string, st: StateMap, resources: ReadonlyMap<string, ResourceMeta>): void => {
  st.set(name, "Released")
  for (const [k, meta] of resources) {
    if (meta.derivedFrom === name || (meta.kind === "mediaTrack" && k === name && meta.derivedFrom !== undefined)) st.set(meta.derivedFrom ?? k, "Released")
  }
}

const applyOp = (op: CfgOp, st: StateMap, resources: ReadonlyMap<string, ResourceMeta>): void => {
  if (op.kind === "acquire" || op.kind === "derive") st.set(op.name, "Live")
  else if (op.kind === "escape" || op.kind === "release") releaseDerived(op.name, st, resources)
  else if (op.kind === "cleanup") op.vars.forEach((v) => st.set(v, "Released"))
  else if (op.kind === "detach") st.set(op.name, "Detached")
  else if (op.kind === "reinit") st.set(op.name, "Uninit")
}

const solveFixedPoint = (cfg: CfgGraph): { inStates: StateMap[]; outStates: StateMap[] } => {
  const inStates: StateMap[] = cfg.nodes.map(() => new Map())
  const outStates: StateMap[] = cfg.nodes.map(() => new Map())
  const queue = cfg.nodes.map((n) => n.id)
  const inQueue = new Set(queue)
  let steps = 0
  while (queue.length > 0 && steps < 4000) {
    steps += 1
    const id = queue.shift()!
    inQueue.delete(id)
    const out = new Map(inStates[id]!)
    cfg.nodes[id]!.ops.forEach((op) => applyOp(op, out, cfg.resources))
    outStates[id] = out
    for (const edge of cfg.nodes[id]!.succs) {
      if (joinMaps(inStates[edge.to]!, out) && !inQueue.has(edge.to)) {
        queue.push(edge.to)
        inQueue.add(edge.to)
      }
    }
  }
  return { inStates, outStates }
}

const shortestCfgPath = (cfg: CfgGraph, startId: number, goalId: number, outStates: readonly StateMap[], varName: string, wantState: Typestate): readonly string[] => {
  const parent = new Map<number, number | undefined>([[startId, undefined]])
  const q: number[] = [startId]
  while (q.length > 0) {
    const cur = q.shift()!
    if (cur === goalId) {
      const labels: string[] = []
      for (let p: number | undefined = cur; p !== undefined; p = parent.get(p)) labels.push(cfg.nodes[p]!.label)
      return labels.reverse()
    }
    if (cur !== startId && outStates[cur]?.get(varName) !== wantState) continue
    for (const e of cfg.nodes[cur]!.succs) {
      if (!parent.has(e.to)) {
        parent.set(e.to, cur)
        q.push(e.to)
      }
    }
  }
  return [cfg.nodes[startId]!.label, cfg.nodes[goalId]!.label]
}

const pushUnique = (findings: ResourceTypestateFinding[], f: ResourceTypestateFinding): void => {
  if (!findings.some((x) => x.line === f.line && x.resource === f.resource && x.code === f.code)) findings.push(f)
}

export const analyzeCfgFindings = (cfg: CfgGraph, findings: ResourceTypestateFinding[]): void => {
  const { inStates, outStates } = solveFixedPoint(cfg)
  const preds = cfg.nodes.map(() => [] as { from: number; kind: EdgeKind }[])
  cfg.nodes.forEach((n) => n.succs.forEach((e) => preds[e.to]!.push({ from: n.id, kind: e.kind })))
  for (const [name, meta] of cfg.resources) {
    const leakPred = inStates[cfg.exitId]?.get(name) === "Live" ? preds[cfg.exitId]!.find((p) => outStates[p.from]?.get(name) === "Live") : undefined
    if (leakPred === undefined) continue
    const code: ResourceTypestateFindingCode = cfg.inUseEffect ? "resource-leak-use-effect" : (EXIT_CODE[leakPred.kind] ?? "resource-leak-missing-cleanup")
    const path = shortestCfgPath(cfg, meta.nodeId, leakPred.from, outStates, name, "Live")
    pushUnique(findings, {
      code,
      severity: "error",
      line: meta.line,
      resource: name,
      message: `${meta.kind} '${name}' acquired at line ${meta.line} leaks on exit path (${leakPred.kind}).`,
      counterexample: `${path.join(" -> ")} -> exit (${name}: Live -> Leaked)`,
      path,
    })
  }
  for (const node of cfg.nodes) {
    for (const op of node.ops) {
      if (op.kind !== "use" || inStates[node.id]?.get(op.name) !== "Detached") continue
      const det = cfg.detachNodes.get(op.name)
      const path = det ? shortestCfgPath(cfg, det.nodeId, node.id, outStates, op.name, "Detached") : [node.label]
      pushUnique(findings, {
        code: "transferable-use-after-detach",
        severity: "error",
        line: op.line,
        resource: op.name,
        message: `Transferable '${op.name}' is used at line ${op.line} after being detached at line ${det?.line ?? "?"}.`,
        counterexample: path.join(" -> "),
        path,
      })
    }
  }
}
