// Shared symbolic Dafny emitter lowering extracted reactive graphs, async traces, cleanup CFGs, and purity ops.

export type ReactiveGuardOp = "<" | "<=" | ">" | ">=" | "==" | "!=" | "truthy" | "falsy"
export type ReactiveGuardRhs =
  | { readonly kind: "int"; readonly value: number }
  | { readonly kind: "bool"; readonly value: boolean }
  | { readonly kind: "null" }
  | { readonly kind: "node"; readonly name: string }
export type ReactiveGuard = { readonly lhs: string; readonly op: ReactiveGuardOp; readonly rhs?: ReactiveGuardRhs }
export type ReactiveUpdate =
  | { readonly kind: "int-const"; readonly value: number }
  | { readonly kind: "int-delta"; readonly value: number }
  | { readonly kind: "bool-const"; readonly value: boolean }
  | { readonly kind: "bool-not" }
  | { readonly kind: "null" }
  | { readonly kind: "node"; readonly name: string }
export interface ReactiveEdge {
  readonly from: string
  readonly to: string
  readonly guarded?: boolean
  readonly untracked?: boolean
  readonly guardLabel?: string
  readonly guard?: readonly ReactiveGuard[]
  readonly update?: ReactiveUpdate
}
export type ReactiveCycleSpec = { readonly id: string; readonly nodes: readonly string[]; readonly edges: readonly ReactiveEdge[]; readonly guards?: readonly string[] }
export type RxFlattenOp = "SwitchMap" | "ConcatMap" | "ExhaustMap" | "MergeMap"
export type RxFlattenEvent = { readonly kind: "Emit" } | { readonly kind: "Complete"; readonly reqId: number }
export type AsyncRaceStep =
  | { readonly kind: "register-cleanup" | "await" | "scope-exit" }
  | { readonly kind: "abort-check" | "epoch-check"; readonly scoped?: boolean }
  | { readonly kind: "write"; readonly target?: string }
export interface AsyncRaceSpec {
  readonly id: string
  readonly writeTarget: string
  readonly awaitCount: number
  readonly hasCleanup: boolean
  readonly hasAbortCheck: boolean
  readonly hasEpochCheck: boolean
  readonly flattenOp?: RxFlattenOp
  readonly flattenEvents?: readonly RxFlattenEvent[]
  readonly steps?: readonly AsyncRaceStep[]
}
export type CleanupOp = "acquire" | "dispose" | "await"
export type CleanupBranchSpec = {
  readonly label: string
  readonly acquires: boolean
  readonly disposes: boolean
  readonly afterAwait?: boolean
  readonly ops?: readonly CleanupOp[]
}
export type CleanupBalanceSpec = { readonly id: string; readonly resource: string; readonly branches: readonly CleanupBranchSpec[] }
export type PurityOp = { readonly kind: "read" | "write"; readonly target?: string }
export type PurityBranchSpec = { readonly label: string; readonly reads: number; readonly writes: number; readonly writeTarget?: string; readonly ops?: readonly PurityOp[] }
export type PurityCfgSpec = { readonly id: string; readonly subject: string; readonly branches: readonly PurityBranchSpec[] }
export type AsyncBoundaryOp = "read" | "await" | "cleanup" | "hook"
export type AsyncBoundaryBranchSpec = {
  readonly label: string
  readonly preAwaitReads: number
  readonly postAwaitReads: number
  readonly postAwaitCleanup: boolean
  readonly postAwaitHook?: boolean
  readonly ops?: readonly AsyncBoundaryOp[]
}
export type AsyncBoundarySpec = { readonly id: string; readonly subject: string; readonly branches: readonly AsyncBoundaryBranchSpec[] }
export type TransitionStep = "SyncWrite" | "AwaitBoundary" | "RewrapTransitionWrite"
export type TransitionBranchSpec = { readonly label: string; readonly steps: readonly TransitionStep[] }
export type TransitionCfgSpec = { readonly id: string; readonly subject: string; readonly branches: readonly TransitionBranchSpec[] }
export type ReactiveCeContext = {
  readonly kind: "cycle" | "async-race" | "cleanup" | "purity" | "async-boundary" | "transition"
  readonly subject: string
  readonly branchLabels?: readonly string[]
  readonly fallback: string
}

const RAW_DAFNY_LEAK_RE =
  /\b(?:StepMonotoneCycle|IsAcyclicFlush|ShouldBailout|EvalDerivedOp|AsyncBoundarySafe|DeliverSignal|CleanupContractSafe|WriteReactive|DerivedCycle|DirectCycle|AfterAwait|Ref\(\d+\)|DafnyDt!|poly!|\$Heap|\$Is_|!val!|_module\.)\b/
const MODEL_KV_RE = /\b(e1|e2|aborted1|val|target|start|activeCount|writes|readCount|branch|b\d+|g\d+)\s*=\s*(-?\d+|true|false)\b/g
const MAX_UNROLLED_NODES = 16

/** Sanitize an arbitrary string into a valid Dafny identifier segment. */
export const sanitizeDafnyIdent = (raw: string, fallback = "Obl"): string => {
  const cleaned = raw.replace(/[^A-Za-z0-9_]/g, "_").replace(/^_+/, "")
  return cleaned.length > 0 && !/^\d/.test(cleaned) ? cleaned : `${fallback}_${cleaned}`
}

const dafnyInt = (n: number): string => (n < 0 ? `(${n})` : String(n))
const isConstUpdate = (u: ReactiveUpdate): boolean => u.kind === "int-const" || u.kind === "bool-const" || u.kind === "null"
const hasModeledGuard = (e: ReactiveEdge): e is ReactiveEdge & { readonly guard?: readonly ReactiveGuard[]; readonly update: ReactiveUpdate } =>
  e.guarded === true && e.update !== undefined && ((e.guard !== undefined && e.guard.length > 0) || isConstUpdate(e.update))

const nodeOnCycle = (edges: readonly ReactiveEdge[], target: string): boolean => {
  const tracked = edges.filter((e) => !e.untracked)
  const seen = new Set<string>()
  const stack = tracked.filter((e) => e.from === target).map((e) => e.to)
  for (let cur = stack.pop(); cur !== undefined; cur = stack.pop()) {
    if (cur === target) return true
    if (seen.has(cur)) continue
    seen.add(cur)
    for (const e of tracked) if (e.from === cur) stack.push(e.to)
  }
  return false
}

/** Return true when any tracked cyclic guarded edge lacks a modeled guard predicate or update expression. */
export const hasUnmodeledCycleGuard = (edges: readonly ReactiveEdge[]): boolean =>
  edges.some((e) => !e.untracked && e.guarded === true && !hasModeledGuard(e) && nodeOnCycle(edges, e.from) && nodeOnCycle(edges, e.to))

const rhsToDafny = (rhs: ReactiveGuardRhs | undefined, refNode: (name: string) => string | undefined): string | undefined =>
  rhs === undefined ? undefined : rhs.kind === "int" ? dafnyInt(rhs.value) : rhs.kind === "bool" ? (rhs.value ? "1" : "0") : rhs.kind === "null" ? "0" : refNode(rhs.name)

const guardToDafny = (g: ReactiveGuard, refNode: (name: string) => string | undefined): string | undefined => {
  const lhs = refNode(g.lhs)
  if (lhs === undefined) return undefined
  if (g.op === "truthy" || g.op === "falsy") return `(${lhs} ${g.op === "truthy" ? "!=" : "=="} 0)`
  const rhs = rhsToDafny(g.rhs, refNode)
  return rhs !== undefined ? `(${lhs} ${g.op} ${rhs})` : undefined
}

const updateToDafny = (u: ReactiveUpdate, cur: string, refNode: (name: string) => string | undefined): string | undefined =>
  u.kind === "int-const"
    ? dafnyInt(u.value)
    : u.kind === "int-delta"
      ? `(${cur} + ${dafnyInt(u.value)})`
      : u.kind === "bool-const"
        ? u.value
          ? "1"
          : "0"
        : u.kind === "bool-not"
          ? `(if ${cur} == 0 then 1 else 0)`
          : u.kind === "null"
            ? "0"
            : refNode(u.name)

const findRankMeasure = (
  e: ReactiveEdge,
  written: ReadonlySet<string>,
  refNode: (name: string) => string | undefined
): { readonly r0: string; readonly r1: string } | undefined => {
  if (!hasModeledGuard(e) || e.guard === undefined || e.update.kind !== "int-delta" || e.update.value === 0) return undefined
  const u = e.update.value
  for (const g of e.guard) {
    if (g.lhs !== e.to || g.rhs === undefined || (g.rhs.kind === "node" && written.has(g.rhs.name))) continue
    const [b, x0] = [rhsToDafny(g.rhs, refNode), refNode(e.to)]
    if (b === undefined || x0 === undefined) continue
    const x1 = `(${x0} + ${dafnyInt(u)})`
    if (u > 0 && (g.op === "<" || g.op === "<=")) return { r0: `(${b} - ${x0})`, r1: `(${b} - ${x1})` }
    if (u < 0 && (g.op === ">" || g.op === ">=")) return { r0: `(${x0} - ${b})`, r1: `(${x1} - ${b})` }
  }
  return undefined
}

/** Return true when a self-loop edge's extracted guard/update strictly ranks or sets a constant with Object.is bailout. */
export const isConvergingSelfEdge = (e: ReactiveEdge, writtenNodes: ReadonlySet<string>): boolean => {
  if (!hasModeledGuard(e) || e.from !== e.to) return false
  if (findRankMeasure(e, writtenNodes, (n) => n) !== undefined || isConstUpdate(e.update)) return true
  const gs = e.guard ?? []
  if (e.update.kind === "bool-not" && gs.some((g) => g.lhs === e.to && (g.op === "truthy" || g.op === "falsy"))) return true
  return e.update.kind === "int-delta" && e.update.value !== 0 && gs.some((g) => g.lhs === e.to && g.op === "==")
}

const emitMethod = (id: string, params: string, ret: string, clauses: readonly string[], body: readonly string[]): string =>
  [`  method ${id}(${params}) returns (${ret})`, ...clauses.map((c) => `    ${c}`), "  {", ...body, "  }"].join("\n")

const emitGuardedEdgeBody = (
  e: ReactiveEdge,
  v: number,
  gParam: string,
  round: number,
  indexOf: ReadonlyMap<string, number>,
  written: ReadonlySet<string>,
  soleSelf: boolean
): readonly string[] => {
  const ref = (name: string): string | undefined => {
    const idx = indexOf.get(name)
    return idx !== undefined ? `pc${round}_${idx}` : undefined
  }
  if (!hasModeledGuard(e)) return [`      if ${gParam} { on_${v} := true; }`]
  const gs = e.guard ?? []
  const conds = gs.map((g) => guardToDafny(g, ref))
  const nextExpr = updateToDafny(e.update, `pc${round}_${v}`, ref)
  if (nextExpr === undefined || (gs.length > 0 && conds.some((c) => c === undefined))) return [`      if ${gParam} { on_${v} := true; }`]
  const cond = gs.length > 0 ? conds.join(" && ") : gParam
  const rank = soleSelf ? findRankMeasure(e, written, ref) : undefined
  if (rank !== undefined) return [`      if ${cond} {`, `        if ${rank.r0} < 0 || ${rank.r1} >= ${rank.r0} { cycleDiverged := true; }`, "      }"]
  return [`      if ${cond} {`, `        if ${nextExpr} != pc${round}_${v} { cur_${v} := ${nextExpr}; on_${v} := true; }`, "      }"]
}

const emitCycleRound = (
  nodeCount: number,
  edges: readonly ReactiveEdge[],
  indexOf: ReadonlyMap<string, number>,
  guardMap: ReadonlyMap<number, string>,
  written: ReadonlySet<string>,
  writers: ReadonlyMap<string, number>,
  round: number
): readonly string[] => {
  const lines = Array.from({ length: nodeCount }, (_, k) => [`    var p${round}_${k}: bool := on_${k};`, `    var pc${round}_${k}: int := cur_${k};`]).flat()
  for (let k = 0; k < nodeCount; k += 1) lines.push(`    on_${k} := false;`)
  edges.forEach((e, i) => {
    const [u, v] = [indexOf.get(e.from), indexOf.get(e.to)]
    if (u === undefined || v === undefined) return
    const gParam = guardMap.get(i)
    const body =
      e.guarded && gParam !== undefined
        ? emitGuardedEdgeBody(e, v, gParam, round, indexOf, written, e.from === e.to && (writers.get(e.to) ?? 0) === 1)
        : [`      cur_${v} := pc${round}_${v} - 1;`, `      on_${v} := true;`]
    lines.push(`    if e${i}Tracked && p${round}_${u} {`, ...body, "    }")
  })
  return lines
}

/** Emit a symbolic Dafny method lowering every node, guard, update, and edge of the reactive graph and checking flush termination. */
export const emitReactiveCycleMethod = (spec: ReactiveCycleSpec): string => {
  const id = sanitizeDafnyIdent(spec.id, "Cycle")
  const nodes = [...new Set(spec.edges.length > 0 ? spec.edges.flatMap((e) => [e.from, e.to]) : spec.nodes)]
  const indexOf = new Map<string, number>(nodes.map((n, i) => [n, i]))
  const written = new Set<string>(spec.edges.filter((e) => !e.untracked).map((e) => e.to))
  const writers = new Map<string, number>()
  for (const e of spec.edges) if (!e.untracked) writers.set(e.to, (writers.get(e.to) ?? 0) + 1)
  const guardMap = new Map<number, string>()
  let guardIdx = 0
  spec.edges.forEach((e, i) => {
    if (e.guarded) guardMap.set(i, `g${guardIdx++}`)
  })
  const nodeCount = nodes.length
  const extraInits = Array.from({ length: Math.max(0, nodeCount - 1) }, (_, i) => `init_${i + 1}: int`)
  const gParams = Array.from({ length: Math.max(guardIdx, spec.guards?.length ?? 0) }, (_, i) => `g${i}: bool`)
  const params = [nodeCount > 0 ? "val: int, target: int, start: nat" : "val: int, target: int", ...extraInits, ...gParams].join(", ")
  const clauses = [...(nodeCount > 0 ? [`requires start < ${nodeCount}`] : []), "ensures !cycleDiverged"]
  if (nodeCount === 0 || spec.edges.length === 0) return emitMethod(id, params, "cycleDiverged: bool", clauses, ["    cycleDiverged := false;"])
  if (nodeCount > MAX_UNROLLED_NODES)
    return emitMethod(id, params, "cycleDiverged: bool", clauses, [`    // graph exceeds unroll cap (${nodeCount} nodes)`, "    cycleDiverged := true;"])
  const body = [
    "    cycleDiverged := false;",
    ...Array.from({ length: nodeCount }, (_, k) => [`    var on_${k}: bool := start == ${k};`, `    var cur_${k}: int := ${k === 0 ? "val" : `init_${k}`};`]).flat(),
    ...spec.edges.map((e, i) => `    var e${i}Tracked: bool := ${e.untracked ? "false" : "true"};`),
    ...Array.from({ length: Math.max(2, nodeCount * 2) }, (_, r) => emitCycleRound(nodeCount, spec.edges, indexOf, guardMap, written, writers, r)).flat(),
    `    if ${Array.from({ length: nodeCount }, (_, k) => `on_${k}`).join(" || ")} { cycleDiverged := true; }`,
  ]
  return emitMethod(id, params, "cycleDiverged: bool", clauses, body)
}

const formatFlattenEvent = (ev: RxFlattenEvent): string => (ev.kind === "Emit" ? "Emit" : `Complete(${Math.max(0, Math.floor(ev.reqId))})`)

const emitFlattenRaceMethod = (id: string, op: RxFlattenOp, events: readonly RxFlattenEvent[] | undefined): string => {
  const hasConcrete = events !== undefined && events.length > 0
  const params = hasConcrete ? "e1: nat, e2: nat, aborted1: bool" : "e1: nat, e2: nat, aborted1: bool, trace: seq<FlattenEvent>"
  const body = [
    `    var op: FlattenOp := ${op};`,
    ...(hasConcrete ? [`    var trace: seq<FlattenEvent> := [${events.map(formatFlattenEvent).join(", ")}];`] : []),
    "    var end := RunFlattenTrace(InitFlatten(op), trace);",
    ...(!hasConcrete ? ["    if op != MergeMap { OrderedFlattenTraceStrictlyMonotonic(op, trace); }"] : []),
    "    staleWriteOccurred := !StrictlyIncreasing(end.committed);",
  ]
  return emitMethod(id, params, "staleWriteOccurred: bool", ["requires e1 < e2", "ensures !staleWriteOccurred"], body)
}

const expandLegacyRaceSteps = (s: AsyncRaceSpec): readonly AsyncRaceStep[] => [
  ...(s.hasCleanup ? [{ kind: "register-cleanup" as const }] : []),
  ...Array.from({ length: Math.max(1, s.awaitCount) }, (): AsyncRaceStep => ({ kind: "await" })),
  ...(s.hasAbortCheck ? [{ kind: "abort-check" as const }] : []),
  ...(s.hasEpochCheck ? [{ kind: "epoch-check" as const }] : []),
  { kind: "write", target: s.writeTarget },
]

const lowerRaceSteps = (steps: readonly AsyncRaceStep[]): readonly string[] => {
  const lines: string[] = []
  const guardStack: string[] = []
  steps.forEach((step, i) => {
    if (step.kind === "register-cleanup") lines.push("    cleanupRegistered := true;")
    else if (step.kind === "await") lines.push("    latestEpoch := e2;", "    if cleanupRegistered { req1Canceled := true; }")
    else if (step.kind === "abort-check" || step.kind === "epoch-check") {
      if (step.scoped) {
        guardStack.push(`prevGuard_${i}`)
        lines.push(`    var prevGuard_${i}: bool := guardOk;`)
      }
      lines.push(step.kind === "abort-check" ? "    guardOk := guardOk && !aborted1;" : "    guardOk := guardOk && (e1 == latestEpoch);")
    } else if (step.kind === "scope-exit") {
      const sv = guardStack.pop()
      if (sv !== undefined) lines.push(`    guardOk := ${sv};`)
    } else lines.push("    if guardOk && !req1Canceled && e1 < latestEpoch { staleWriteOccurred := true; }")
  })
  return lines
}

/** Emit a symbolic 2-request async interleaving method (`e1 < e2`) lowering real ordered async steps or RxJS flatten traces. */
export const emitAsyncRaceMethod = (spec: AsyncRaceSpec): string => {
  const id = sanitizeDafnyIdent(spec.id, "AsyncRace")
  if (spec.flattenOp !== undefined) return emitFlattenRaceMethod(id, spec.flattenOp, spec.flattenEvents)
  const steps = spec.steps !== undefined && spec.steps.length > 0 ? spec.steps : expandLegacyRaceSteps(spec)
  const body = [
    "    var latestEpoch: nat := e1;",
    "    var cleanupRegistered: bool := false;",
    "    var req1Canceled: bool := false;",
    "    var guardOk: bool := true;",
    "    staleWriteOccurred := false;",
    ...lowerRaceSteps(steps),
  ]
  return emitMethod(id, "e1: nat, e2: nat, aborted1: bool", "staleWriteOccurred: bool", ["requires e1 < e2", "ensures !staleWriteOccurred"], body)
}

const branchBoolParams = (count: number, fallback: string): string => (count === 0 ? fallback : Array.from({ length: count }, (_, i) => `b${i}: bool`).join(", "))

const emitBranchChain = <T>(branches: readonly T[], render: (b: T, i: number) => readonly string[]): readonly string[] => {
  const only = branches.length === 1 ? branches[0] : undefined
  if (branches.length <= 1) return only !== undefined ? render(only, 0) : []
  const out: string[] = []
  branches.forEach((b, i) => {
    out.push(i === 0 ? "    if b0 {" : i === branches.length - 1 ? "    } else {" : `    } else if b${i} {`)
    out.push(...render(b, i).map((l) => `  ${l}`))
  })
  out.push("    }")
  return out
}

const lowerCleanupOps = (ops: readonly CleanupOp[]): readonly string[] => [
  "    inAsyncGap := false;",
  ...ops.map((op) =>
    op === "acquire"
      ? "    activeCount := activeCount + 1;"
      : op === "await"
        ? "    inAsyncGap := true;"
        : "    if !inAsyncGap && activeCount > 0 { activeCount := activeCount - 1; }"
  ),
]

/** Emit a symbolic lifecycle mount -> cleanup -> remount -> unmount method lowering real acquire/await/dispose op sequences. */
export const emitCleanupBalanceMethod = (spec: CleanupBalanceSpec): string => {
  const branches = spec.branches.length > 0 ? spec.branches : [{ label: "effect", acquires: true, disposes: false }]
  const renderCycle = (b: CleanupBranchSpec): readonly string[] => {
    const ops: readonly CleanupOp[] = b.ops ?? [
      ...(b.acquires ? ["acquire" as const] : []),
      ...(b.afterAwait ? ["await" as const] : []),
      ...(b.disposes ? ["dispose" as const] : []),
    ]
    return [...lowerCleanupOps(ops), ...lowerCleanupOps(ops)]
  }
  const only = branches.length === 1 ? branches[0] : undefined
  const body = only !== undefined ? ["    if mounted {", ...renderCycle(only).map((l) => `  ${l}`), "    }"] : emitBranchChain(branches, renderCycle)
  return emitMethod(
    sanitizeDafnyIdent(spec.id, "Cleanup"),
    branchBoolParams(branches.length > 1 ? branches.length - 1 : 0, "mounted: bool"),
    "activeCount: int",
    ["ensures activeCount == 0"],
    ["    activeCount := 0;", "    var inAsyncGap: bool := false;", ...body]
  )
}

const lowerPurityOps = (ops: readonly PurityOp[]): readonly string[] =>
  ops.length === 0 ? ["    readCount := readCount;"] : ops.map((op) => (op.kind === "read" ? "    readCount := readCount + 1;" : "    writes := writes + 1;"))

/** Emit a symbolic computed/memo/derived branch-CFG purity method lowering individual read/write operations in order. */
export const emitPurityCfgMethod = (spec: PurityCfgSpec): string => {
  const branches = spec.branches.length > 0 ? spec.branches : [{ label: "body", reads: 1, writes: 0 }]
  const multi = branches.length > 1
  const expand = (b: PurityBranchSpec): readonly PurityOp[] => [
    ...Array.from({ length: Math.max(0, b.reads) }, (): PurityOp => ({ kind: "read" })),
    ...Array.from({ length: Math.max(0, b.writes) }, (): PurityOp => ({ kind: "write", ...(b.writeTarget !== undefined ? { target: b.writeTarget } : {}) })),
  ]
  return emitMethod(
    sanitizeDafnyIdent(spec.id, "Purity"),
    branchBoolParams(multi ? branches.length - 1 : 0, "initReads: nat"),
    "writes: nat, readCount: nat",
    ["ensures writes == 0"],
    ["    writes := 0;", `    readCount := ${multi ? "0" : "initReads"};`, ...emitBranchChain(branches, (b) => lowerPurityOps(b.ops ?? expand(b)))]
  )
}

const expandBoundaryOps = (b: AsyncBoundaryBranchSpec): readonly AsyncBoundaryOp[] => {
  const pre = Array.from({ length: Math.max(0, b.preAwaitReads) }, (): AsyncBoundaryOp => "read")
  if (b.postAwaitReads <= 0 && !b.postAwaitCleanup && b.postAwaitHook !== true) return pre
  return [
    ...pre,
    "await",
    ...Array.from({ length: Math.max(0, b.postAwaitReads) }, (): AsyncBoundaryOp => "read"),
    ...(b.postAwaitCleanup ? (["cleanup"] as const) : []),
    ...(b.postAwaitHook === true ? (["hook"] as const) : []),
  ]
}

const lowerBoundaryOps = (ops: readonly AsyncBoundaryOp[]): readonly string[] =>
  ops.map((op) =>
    op === "await"
      ? "    if e1 < e2 { trackingActive := false; }"
      : op === "read"
        ? "    if trackingActive { preReadCount := preReadCount + 1; } else { untrackedAccess := true; }"
        : "    if !trackingActive { untrackedAccess := true; }"
  )

/** Emit a symbolic async tracking boundary method (`e1 < e2`) lowering real ordered read/await/cleanup/hook ops. */
export const emitAsyncBoundaryMethod = (spec: AsyncBoundarySpec): string => {
  const branches = spec.branches.length > 0 ? spec.branches : [{ label: "body", preAwaitReads: 0, postAwaitReads: 0, postAwaitCleanup: false }]
  const extra = branches.length > 1 ? `, ${branchBoolParams(branches.length - 1, "b0: bool")}` : ""
  return emitMethod(
    sanitizeDafnyIdent(spec.id, "AsyncBoundary"),
    `e1: nat, e2: nat${extra}`,
    "untrackedAccess: bool",
    ["requires e1 < e2", "ensures !untrackedAccess"],
    [
      "    var trackingActive: bool := true;",
      "    var preReadCount: nat := 0;",
      "    untrackedAccess := false;",
      ...emitBranchChain(branches, (b) => lowerBoundaryOps(b.ops ?? expandBoundaryOps(b))),
    ]
  )
}

const lowerTransitionSteps = (steps: readonly TransitionStep[], branchIdx: number): readonly string[] =>
  steps.flatMap((s, i) => {
    if (s === "AwaitBoundary") return ["    inTransition := false;"]
    if (s === "SyncWrite") return ["    if !inTransition { escapedSetState := true; }"]
    const sv = `prevTrans_${branchIdx}_${i}`
    return [`    var ${sv}: bool := inTransition;`, "    inTransition := true;", "    if !inTransition { escapedSetState := true; }", `    inTransition := ${sv};`]
  })

/** Emit a symbolic async `startTransition` branch CFG method lowering real scope transitions and nested rewraps. */
export const emitTransitionCfgMethod = (spec: TransitionCfgSpec): string => {
  const branches = spec.branches.length > 0 ? spec.branches : [{ label: "async body", steps: [] }]
  const multi = branches.length > 1
  const clauses = [...(multi ? [] : ["requires enterTransition"]), "ensures !escapedSetState"]
  return emitMethod(sanitizeDafnyIdent(spec.id, "Transition"), branchBoolParams(multi ? branches.length - 1 : 0, "enterTransition: bool"), "escapedSetState: bool", clauses, [
    `    var inTransition: bool := ${multi ? "true" : "enterTransition"};`,
    "    escapedSetState := false;",
    ...emitBranchChain(branches, (b, i) => lowerTransitionSteps(b.steps, i)),
  ])
}

/** Wrap symbolic reactive verification methods in a standalone Dafny module. */
export const buildSymbolicReactiveModule = (moduleName: string, methods: readonly string[]): string =>
  `module ${sanitizeDafnyIdent(moduleName, "ReactiveCheck")} {\n${methods.join("\n\n")}\n}\n`

const parseBindings = (rawModel: string | undefined): ReadonlyMap<string, string> => {
  const out = new Map<string, string>()
  if (rawModel !== undefined) for (const m of rawModel.matchAll(MODEL_KV_RE)) if (m[1] !== undefined && m[2] !== undefined) out.set(m[1], m[2])
  return out
}

const describeBranch = (bindings: ReadonlyMap<string, string>, labels: readonly string[] | undefined): string => {
  if (labels === undefined || labels.length <= 1) return ""
  for (let i = 0; i < labels.length - 1; i += 1) if (bindings.get(`b${i}`) === "true") return ` on branch "${labels[i]}"`
  return ` on branch "${labels[labels.length - 1]}"`
}

const formatModelDetails = (b: ReadonlyMap<string, string>, ctx: ReactiveCeContext): string | undefined => {
  if (b.size === 0) return undefined
  const where = describeBranch(b, ctx.branchLabels)
  if (ctx.kind === "async-race") {
    const [e1, e2] = [b.get("e1") ?? "0", b.get("e2") ?? "1"]
    return `Request #${e1} resumes after newer request #${e2} started ${b.get("aborted1") === "true" ? "while abort signal was active" : `without canceling request ${e1}`}, overwriting "${ctx.subject}" with stale data.`
  }
  if (ctx.kind === "async-boundary")
    return `After resuming from await (request #${b.get("e1") ?? "0"} -> #${b.get("e2") ?? "1"})${where}, "${ctx.subject}" runs outside reactive tracking.`
  if (ctx.kind === "transition") return `After await${where}, "${ctx.subject}" runs outside startTransition and becomes an urgent update.`
  if (ctx.kind === "cleanup") return `Unmounting${where} leaves "${ctx.subject}" active across mount -> cleanup -> remount -> unmount.`
  if (ctx.kind === "purity") return `Evaluating "${ctx.subject}"${where} mutates reactive state (writes > 0) during a pure derivation.`
  return b.has("val") ? `Starting from value ${b.get("val")}, "${ctx.subject}" re-triggers without reaching a fixed point.` : undefined
}

/** Translate a Bayleaf/Z3 model into a clean English counterexample, never leaking raw Dafny kernel syntax. */
export const formatReactiveCounterexample = (rawModel: string | undefined, ctx: ReactiveCeContext): string | undefined => {
  const fromModel = formatModelDetails(parseBindings(rawModel), ctx)
  if (fromModel !== undefined && !RAW_DAFNY_LEAK_RE.test(fromModel)) return fromModel
  const fb = ctx.fallback.trim()
  return fb.length > 0 && !RAW_DAFNY_LEAK_RE.test(fb) ? fb : undefined
}
