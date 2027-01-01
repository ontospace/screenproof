// Symbolic decision-tree construction, Dafny obligation emission, and model witness extraction for resource typestate.
import type { CfgGraph, CfgNode, CfgOp, EdgeKind, ResourceMeta, SabWriteSite } from "./resource-typestate-cfg"

export type DecisionLeaf = { readonly kind: "leaf"; readonly path: readonly string[]; readonly exitEdgeKind: EdgeKind; readonly violated: boolean }
export type DecisionBranch = {
  readonly kind: "branch"
  readonly branchIndex: number
  readonly condLabel: string
  readonly edges: readonly { readonly edgeKind: EdgeKind; readonly label: string; readonly child: DecisionNode }[]
}
export type DecisionNode = DecisionLeaf | DecisionBranch
type TreeFields = { readonly tree?: DecisionNode; readonly overBudget: boolean; readonly branchCount: number }
export type CfgObligation =
  | ({ readonly kind: "resource"; readonly methodName: string; readonly cfg: CfgGraph; readonly name: string; readonly meta: ResourceMeta } & TreeFields)
  | ({ readonly kind: "transfer"; readonly methodName: string; readonly cfg: CfgGraph; readonly name: string; readonly detachLine: number } & TreeFields)
  | { readonly kind: "sab"; readonly methodName: string; readonly site: SabWriteSite }

const MAX_BRANCHES = 10
const MAX_PATHS = 24

const sanitizeIdent = (raw: string): string => {
  const cleaned = raw.replace(/[^A-Za-z0-9_]/g, "_").replace(/^_+/, "")
  return cleaned.length > 0 && !/^\d/.test(cleaned) ? cleaned : `R_${cleaned}`
}

const matchesDerived = (target: string, opName: string, resources: ReadonlyMap<string, ResourceMeta>): boolean => {
  if (opName === target) return true
  const opMeta = resources.get(opName)
  const targetMeta = resources.get(target)
  return opMeta?.derivedFrom === target || (targetMeta?.kind === "mediaTrack" && targetMeta.derivedFrom === opName)
}

const applyResourceOps = (ops: readonly CfgOp[], name: string, open: boolean, resources: ReadonlyMap<string, ResourceMeta>): boolean => {
  let cur = open
  for (const op of ops) {
    if ((op.kind === "acquire" || op.kind === "derive") && op.name === name) cur = true
    else if ((op.kind === "escape" || op.kind === "release") && matchesDerived(name, op.name, resources)) cur = false
    else if (op.kind === "cleanup" && op.vars.some((v) => matchesDerived(name, v, resources))) cur = false
    else if (op.kind === "reinit" && op.name === name) cur = false
  }
  return cur
}

const applyTransferOps = (ops: readonly CfgOp[], name: string, detached: boolean): { detached: boolean; used: boolean } => {
  let det = detached
  for (const op of ops) {
    if (op.kind === "reinit" && op.name === name) det = false
    else if (op.kind === "use" && op.name === name && det) return { detached: det, used: true }
  }
  return { detached: det, used: false }
}

const buildDecisionTree = (
  cfg: CfgGraph,
  startId: number,
  violateOnExit: boolean,
  stepFn: (node: CfgNode, state: boolean) => { readonly state: boolean; readonly violatedNow?: boolean }
): { readonly tree?: DecisionNode; readonly overBudget: boolean; readonly branchCount: number } => {
  let branchCount = 0
  let leafCount = 0
  let overBudget = false
  const visit = (nodeId: number, state: boolean, path: readonly string[], visiting: ReadonlySet<number>): DecisionNode | undefined => {
    if (overBudget) return undefined
    const node = cfg.nodes[nodeId]!
    const children: { edgeKind: EdgeKind; label: string; child: DecisionNode }[] = []
    for (const edge of node.succs) {
      if (edge.to === cfg.exitId) {
        leafCount += 1
        if (leafCount > MAX_PATHS) {
          overBudget = true
          return undefined
        }
        children.push({
          edgeKind: edge.kind,
          label: edge.kind === "throw" ? `throw from ${node.label}` : "exit",
          child: { kind: "leaf", path, exitEdgeKind: edge.kind, violated: violateOnExit && state },
        })
        continue
      }
      if (visiting.has(edge.to)) continue
      const nextNode = cfg.nodes[edge.to]!
      const next = stepFn(nextNode, state)
      const nextPath = [...path, nextNode.label]
      if (next.violatedNow === true) {
        leafCount += 1
        if (leafCount > MAX_PATHS) {
          overBudget = true
          return undefined
        }
        children.push({ edgeKind: edge.kind, label: nextNode.label, child: { kind: "leaf", path: nextPath, exitEdgeKind: edge.kind, violated: true } })
        continue
      }
      const nextVisiting = new Set(visiting)
      nextVisiting.add(edge.to)
      const sub = visit(edge.to, next.state, nextPath, nextVisiting)
      if (sub !== undefined) children.push({ edgeKind: edge.kind, label: edge.kind === "throw" ? `throw at ${nextNode.label}` : nextNode.label, child: sub })
    }
    if (children.length === 0) return undefined
    if (children.length === 1) return children[0]!.child
    const baseIdx = branchCount
    branchCount += children.length - 1
    if (branchCount > MAX_BRANCHES) {
      overBudget = true
      return undefined
    }
    return { kind: "branch", branchIndex: baseIdx, condLabel: node.label, edges: children }
  }
  const tree = visit(startId, true, [cfg.nodes[startId]!.label], new Set([startId]))
  return { ...(tree !== undefined ? { tree } : {}), overBudget, branchCount }
}

const emitTreeStatements = (node: DecisionNode, resultVar: string, indent: string, out: string[]): void => {
  if (node.kind === "leaf") {
    out.push(`${indent}${resultVar} := ${node.violated ? "true" : "false"};`)
    return
  }
  node.edges.forEach((edge, i) => {
    const kw = i === 0 ? `if b${node.branchIndex} {` : i === node.edges.length - 1 ? "} else {" : `} else if b${node.branchIndex + i} {`
    out.push(`${indent}${kw}`)
    emitTreeStatements(edge.child, resultVar, `${indent}  `, out)
  })
  out.push(`${indent}}`)
}

export const emitObligationMethod = (ob: CfgObligation): string => {
  if (ob.kind === "sab") {
    return [
      `  method ${ob.methodName}(stepOrder: bool, t2Access: bool) returns (dataRace: bool)`,
      "    ensures !dataRace",
      "  {",
      `    var t1Atomic: bool := ${ob.site.atomic ? "true" : "false"};`,
      "    var t2Atomic: bool := true;",
      "    dataRace := false;",
      "    if stepOrder && t2Access && (!t1Atomic || !t2Atomic) { dataRace := true; }",
      "  }",
    ].join("\n")
  }
  const isRes = ob.kind === "resource"
  const retVar = isRes ? "handleOpen" : "usedAfterDetach"
  const params = Array.from({ length: ob.branchCount }, (_, i) => `b${i}: bool`).join(", ")
  const lines = [`  method ${ob.methodName}(${params}) returns (${retVar}: bool)`, `    ensures !${retVar}`, "  {", `    ${retVar} := ${isRes ? "true" : "false"};`]
  if (ob.tree !== undefined) emitTreeStatements(ob.tree, retVar, "    ", lines)
  lines.push("  }")
  return lines.join("\n")
}

const parseBoolModel = (raw: string | undefined): ReadonlyMap<number, boolean> => {
  const out = new Map<number, boolean>()
  if (raw === undefined) return out
  for (const m of raw.matchAll(/\b(?:v_(\d+)__0|b(\d+))\s*=\s*(true|false)\b/g)) {
    const idx = Number(m[1] ?? m[2])
    if (Number.isInteger(idx)) out.set(idx, m[3] === "true")
  }
  return out
}

const findViolatingLeaf = (node: DecisionNode): DecisionLeaf | undefined => {
  if (node.kind === "leaf") return node.violated ? node : undefined
  let best: DecisionLeaf | undefined
  for (const e of node.edges) {
    const hit = findViolatingLeaf(e.child)
    if (hit !== undefined && (best === undefined || hit.path.length < best.path.length)) best = hit
  }
  return best
}

export const pickWitnessLeaf = (tree: DecisionNode | undefined, rawModel: string | undefined): { readonly leaf?: DecisionLeaf; readonly branchHint?: string } => {
  if (tree === undefined) return {}
  const bindings = parseBoolModel(rawModel)
  let cur: DecisionNode = tree
  let branchHint: string | undefined
  while (cur.kind === "branch") {
    let chosenIdx = -1
    for (let i = 0; i < cur.edges.length - 1; i += 1) {
      const val = bindings.get(cur.branchIndex + i)
      if (val === undefined) {
        chosenIdx = -1
        break
      }
      if (val) {
        chosenIdx = i
        break
      }
      chosenIdx = cur.edges.length - 1
    }
    if (chosenIdx < 0) break
    const chosen = cur.edges[chosenIdx]!
    if (branchHint === undefined) branchHint = `branch "${chosen.label}" from "${cur.condLabel}"`
    cur = chosen.child
  }
  if (cur.kind === "leaf" && cur.violated) return { leaf: cur, ...(branchHint !== undefined ? { branchHint } : {}) }
  const fallback = findViolatingLeaf(tree)
  return fallback !== undefined ? { leaf: fallback } : {}
}

export const collectObligations = (cfgs: readonly CfgGraph[], sabSites: readonly SabWriteSite[]): CfgObligation[] => {
  const obligations: CfgObligation[] = []
  let seq = 0
  for (const cfg of cfgs) {
    for (const [name, meta] of cfg.resources) {
      const built = buildDecisionTree(cfg, meta.nodeId, true, (n, open) => ({ state: applyResourceOps(n.ops, name, open, cfg.resources) }))
      obligations.push({ kind: "resource", methodName: `VerifyRes_${sanitizeIdent(name)}_${seq++}`, cfg, name, meta, ...built })
    }
    for (const [name, det] of cfg.detachNodes) {
      const opsAfterDetach = cfg.nodes[det.nodeId]!.ops.slice(cfg.nodes[det.nodeId]!.ops.findIndex((o) => o.kind === "detach" && o.name === name) + 1)
      const immediateUse = applyTransferOps(opsAfterDetach, name, true).used
      const built = immediateUse
        ? { tree: { kind: "leaf" as const, path: [cfg.nodes[det.nodeId]!.label], exitEdgeKind: "seq" as const, violated: true }, overBudget: false, branchCount: 0 }
        : buildDecisionTree(cfg, det.nodeId, false, (n, detached) => {
            const next = applyTransferOps(n.ops, name, detached)
            return { state: next.detached, violatedNow: next.used }
          })
      obligations.push({ kind: "transfer", methodName: `VerifyTransfer_${sanitizeIdent(name)}_${seq++}`, cfg, name, detachLine: det.line, ...built })
    }
  }
  for (const site of sabSites) {
    obligations.push({ kind: "sab", methodName: `VerifySabRace_${sanitizeIdent(site.target)}_${site.line}_${seq++}`, site })
  }
  return obligations
}
