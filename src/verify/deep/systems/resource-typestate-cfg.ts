// CFG fixed-point typestate solver, symbolic Dafny path/SAB lowering, and English counterexample formatting.
import { proveDafnyWithBayleaf } from "../../bayleaf"
import { lineOf } from "../../ast-utils"
import type { VcCache } from "../../cache"
import type { EngineReceipt } from "../../../receipt"
import { collectObligations, emitObligationMethod, pickWitnessLeaf, type CfgObligation } from "./resource-typestate-smt"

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
export interface SabWriteSite {
  readonly target: string
  readonly line: number
  readonly atomic: boolean
  readonly hasAtomics: boolean
}
export interface SolverOptions {
  readonly bayleafPath?: string
  readonly z3Path?: string
  readonly timeoutMs?: number
  readonly cache?: VcCache
  readonly signal?: AbortSignal
}
export interface ObligationSolveResult {
  readonly solverRan: boolean
  readonly usedFallback: boolean
  readonly receipts: readonly EngineReceipt[]
}

type StateMap = Map<string, Typestate>

const STATE_RANK: Readonly<Record<Typestate, number>> = { Uninit: 0, Released: 1, Live: 2, Detached: 3, Leaked: 4 }
const EXIT_CODE: Readonly<Record<string, ResourceTypestateFindingCode>> = {
  return: "resource-leak-early-return",
  throw: "resource-leak-throw-path",
  seq: "resource-leak-missing-cleanup",
  back: "resource-leak-missing-cleanup",
}
const RAW_SOLVER_RE = /\b(?:DafnyDt!|poly!|\$Heap|\$Is_|!val!|_module\.|v_\d+__\d+)\b/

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

const cleanCe = (text: string): string => (RAW_SOLVER_RE.test(text) ? text.replace(RAW_SOLVER_RE, "solver") : text)

const formatLeakCounterexample = (meta: ResourceMeta, name: string, path: readonly string[], exitKind: EdgeKind, inUseEffect: boolean, branchHint?: string): string => {
  const trace = `${path.join(" -> ")} -> exit (${name}: Live -> Leaked)`
  const reason = inUseEffect
    ? `Effect acquires ${meta.kind} '${name}' (line ${meta.line}) without returning a cleanup that releases it.`
    : exitKind === "return"
      ? `${meta.kind} '${name}' (line ${meta.line}) exits via early return without being released.`
      : exitKind === "throw"
        ? `${meta.kind} '${name}' (line ${meta.line}) leaks when an exception unwinds before release.`
        : `${meta.kind} '${name}' (line ${meta.line}) reaches exit without being released.`
  return cleanCe(branchHint !== undefined ? `Taking ${branchHint}: ${reason} Trace: ${trace}` : `${reason} Trace: ${trace}`)
}

const formatTransferCounterexample = (name: string, detachLine: number, path: readonly string[], branchHint?: string): string => {
  const trace = path.join(" -> ")
  const prefix = branchHint !== undefined ? `Taking ${branchHint}: ` : ""
  return cleanCe(`${prefix}Transferable '${name}' detached at line ${detachLine} is used again along ${trace}.`)
}

const formatSabRaceCounterexample = (site: SabWriteSite): string =>
  `2-thread interleaving: Thread 1 performs a non-atomic write to shared view '${site.target}' at line ${site.line} while Thread 2 accesses the same SharedArrayBuffer concurrently${site.hasAtomics ? " via Atomics" : ""}, causing a data race.`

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
      counterexample: formatLeakCounterexample(meta, name, path, leakPred.kind, cfg.inUseEffect),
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
        counterexample: formatTransferCounterexample(op.name, det?.line ?? 0, path),
        path,
      })
    }
  }
}

const fallbackObligation = (ob: CfgObligation, findings: ResourceTypestateFinding[]): void => {
  if (ob.kind === "sab") {
    if (!ob.site.atomic)
      pushUnique(findings, {
        code: "sab-non-atomic-shared-write",
        severity: "error",
        line: ob.site.line,
        resource: ob.site.target,
        message: `Non-atomic write to shared buffer view '${ob.site.target}' at line ${ob.site.line} races with Atomics operations.`,
        counterexample: formatSabRaceCounterexample(ob.site),
      })
    return
  }
  analyzeCfgFindings(ob.cfg, findings)
}

/** Return true if a TypeScript file imports from `@gltf-transform/`. */
export const GLTF_IMPORT_RE = /from\s+["']@gltf-transform\//
const ESCAPE_COLLECTION_METHODS = new Set(["set", "add", "push", "unshift"])

/** Collect variables known to be glTF-Transform `Document` instances or WebGPU `GPUDevice` handles. */
export const collectVarKinds = (
  ts: typeof import("typescript"),
  sf: import("typescript").SourceFile,
  hasGltfImport: boolean
): { gltfDocs: Set<string>; gpuDevices: Set<string> } => {
  const gltfDocs = new Set<string>()
  const gpuDevices = new Set<string>()
  const walk = (n: import("typescript").Node): void => {
    if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name)) {
      const t = n.type?.getText(sf) ?? ""
      if (/\bGPUDevice\b/.test(t)) gpuDevices.add(n.name.text)
      if (hasGltfImport && (/\bDocument\b/.test(t) || (n.initializer && ts.isNewExpression(n.initializer) && n.initializer.expression.getText(sf) === "Document")))
        gltfDocs.add(n.name.text)
    } else if (ts.isParameter(n) && ts.isIdentifier(n.name) && /\bGPUDevice\b/.test(n.type?.getText(sf) ?? "")) {
      gpuDevices.add(n.name.text)
    }
    ts.forEachChild(n, walk)
  }
  walk(sf)
  return { gltfDocs, gpuDevices }
}

/** Record resource ownership escapes when a tracked handle is inserted into a collection (`set`/`add`/`push`/`unshift`). */
export const addEscapedCollectionArgs = (
  ts: typeof import("typescript"),
  expr: import("typescript").Expression,
  resources: ReadonlyMap<string, ResourceMeta>,
  line: number,
  ops: CfgOp[]
): void => {
  const walk = (n: import("typescript").Node): void => {
    if (ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression) && ESCAPE_COLLECTION_METHODS.has(n.expression.name.text)) {
      for (const arg of n.arguments) {
        if (ts.isIdentifier(arg) && resources.has(arg.text)) ops.push({ kind: "escape", name: arg.text, line })
      }
    }
    ts.forEachChild(n, walk)
  }
  walk(expr)
}

const ATOMIC_WRITE_METHODS = new Set(["store", "add", "sub", "and", "or", "xor", "exchange", "compareExchange"])
const isAssignKind = (ts: typeof import("typescript"), k: import("typescript").SyntaxKind): boolean =>
  k === ts.SyntaxKind.EqualsToken || k === ts.SyntaxKind.PlusEqualsToken || k === ts.SyntaxKind.MinusEqualsToken

/** Collect SharedArrayBuffer write sites and flag main-thread `Atomics.wait()` calls. */
export const collectSabSites = (
  ts: typeof import("typescript"),
  sf: import("typescript").SourceFile,
  isWorker: boolean,
  isBrowserTarget: boolean,
  findings: ResourceTypestateFinding[]
): SabWriteSite[] => {
  const sabVars = new Set<string>()
  const sharedViews = new Set<string>()
  const atomicViews = new Set<string>()
  const atomicWrites = new Map<string, number>()
  const nonAtomicWrites: { target: string; line: number }[] = []
  const visit = (n: import("typescript").Node): void => {
    if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name) && n.initializer && ts.isNewExpression(n.initializer)) {
      const ctor = n.initializer.expression.getText(sf)
      const firstArg = n.initializer.arguments?.[0]
      if (ctor === "SharedArrayBuffer") sabVars.add(n.name.text)
      else if (firstArg && ts.isIdentifier(firstArg) && sabVars.has(firstArg.text)) sharedViews.add(n.name.text)
    }
    if (ts.isParameter(n) && ts.isIdentifier(n.name) && n.type?.getText(sf).includes("SharedArrayBuffer")) sabVars.add(n.name.text)
    if (ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression) && n.expression.expression.getText(sf) === "Atomics") {
      const m = n.expression.name.text
      const line = lineOf(sf, n)
      if (m === "wait" && !isWorker && isBrowserTarget) {
        findings.push({
          code: "sab-wait-on-main-thread",
          severity: "error",
          line,
          resource: "Atomics.wait",
          message: `Atomics.wait() called on main thread at line ${line} always throws TypeError.`,
          counterexample: `Main thread calls Atomics.wait() at line ${line}, which blocks the UI event loop and throws TypeError.`,
        })
      }
      if (n.arguments[0] && ts.isIdentifier(n.arguments[0])) {
        atomicViews.add(n.arguments[0].text)
        if (ATOMIC_WRITE_METHODS.has(m)) atomicWrites.set(n.arguments[0].text, line)
      }
    }
    ts.forEachChild(n, visit)
  }
  const checkWrite = (n: import("typescript").Node): void => {
    if (ts.isBinaryExpression(n) && isAssignKind(ts, n.operatorToken.kind) && ts.isElementAccessExpression(n.left) && ts.isIdentifier(n.left.expression)) {
      const target = n.left.expression.text
      if (sharedViews.has(target) || atomicViews.has(target)) nonAtomicWrites.push({ target, line: lineOf(sf, n) })
    }
    ts.forEachChild(n, checkWrite)
  }
  visit(sf)
  checkWrite(sf)
  const sites: SabWriteSite[] = nonAtomicWrites.map((w) => ({ target: w.target, line: w.line, atomic: false, hasAtomics: atomicViews.has(w.target) }))
  const nonAtomicTargets = new Set(nonAtomicWrites.map((w) => w.target))
  for (const [target, line] of atomicWrites) if (!nonAtomicTargets.has(target)) sites.push({ target, line, atomic: true, hasAtomics: true })
  return sites
}

/** Lower extracted CFGs and 2-thread SAB accesses to Bayleaf Dafny obligations, translating models to English counterexamples. */
export const solveResourceObligations = async (
  cfgs: readonly CfgGraph[],
  sabSites: readonly SabWriteSite[],
  findings: ResourceTypestateFinding[],
  opts: SolverOptions
): Promise<ObligationSolveResult> => {
  const obligations = collectObligations(cfgs, sabSites)
  if (obligations.length === 0) return { solverRan: false, usedFallback: false, receipts: [] }
  const inBudget = obligations.filter((o) => o.kind === "sab" || !o.overBudget)
  const overBudget = obligations.filter((o) => o.kind !== "sab" && o.overBudget)
  for (const ob of overBudget) fallbackObligation(ob, findings)
  if (inBudget.length === 0) return { solverRan: false, usedFallback: true, receipts: [] }
  const dfy = `module ResourceTypestateCheck {\n${inBudget.map(emitObligationMethod).join("\n\n")}\n}\n`
  const res = await proveDafnyWithBayleaf(dfy, {
    fileName: "resource-typestate.dfy",
    ruleId: "screenproof/resource-typestate",
    ...(opts.bayleafPath !== undefined ? { bayleafPath: opts.bayleafPath } : {}),
    ...(opts.z3Path !== undefined ? { z3Path: opts.z3Path } : {}),
    ...(opts.timeoutMs !== undefined ? { timeoutMs: opts.timeoutMs } : {}),
    ...(opts.cache !== undefined ? { cache: opts.cache } : {}),
    ...(opts.signal !== undefined ? { signal: opts.signal } : {}),
  })
  if (res.status !== "verified" && res.status !== "sat") {
    for (const ob of inBudget) fallbackObligation(ob, findings)
    return { solverRan: false, usedFallback: true, receipts: [] }
  }
  const byName = new Map(res.members.map((m) => [m.name.split(".").pop()!, m]))
  for (const ob of inBudget) {
    const member = byName.get(ob.methodName)
    const failed = member !== undefined ? member.outcome === "Errors" : res.status === "sat" && inBudget.length === 1
    if (!failed) continue
    if (ob.kind === "sab") {
      pushUnique(findings, {
        code: "sab-non-atomic-shared-write",
        severity: "error",
        line: ob.site.line,
        resource: ob.site.target,
        message: `Non-atomic write to shared buffer view '${ob.site.target}' at line ${ob.site.line} races with Atomics operations.`,
        counterexample: formatSabRaceCounterexample(ob.site),
      })
      continue
    }
    const ceModel = member?.counterexample ?? res.counterexample
    const { leaf, branchHint } = pickWitnessLeaf(ob.tree, ceModel)
    const path = leaf?.path ?? [ob.cfg.nodes[0]?.label ?? "entry"]
    if (ob.kind === "resource") {
      const exitKind = leaf?.exitEdgeKind ?? "seq"
      const code: ResourceTypestateFindingCode = ob.cfg.inUseEffect ? "resource-leak-use-effect" : (EXIT_CODE[exitKind] ?? "resource-leak-missing-cleanup")
      pushUnique(findings, {
        code,
        severity: "error",
        line: ob.meta.line,
        resource: ob.name,
        message: `${ob.meta.kind} '${ob.name}' acquired at line ${ob.meta.line} leaks on exit path (${exitKind}).`,
        counterexample: formatLeakCounterexample(ob.meta, ob.name, path, exitKind, ob.cfg.inUseEffect, branchHint),
        path,
      })
    } else {
      const useLineM = /^L(\d+)/.exec(path[path.length - 1] ?? "")
      const useLine = useLineM ? Number(useLineM[1]) : ob.detachLine
      pushUnique(findings, {
        code: "transferable-use-after-detach",
        severity: "error",
        line: useLine,
        resource: ob.name,
        message: `Transferable '${ob.name}' is used at line ${useLine} after being detached at line ${ob.detachLine}.`,
        counterexample: formatTransferCounterexample(ob.name, ob.detachLine, path, branchHint),
        path,
      })
    }
  }
  return { solverRan: true, usedFallback: overBudget.length > 0, receipts: res.receipt ? [res.receipt] : [] }
}
