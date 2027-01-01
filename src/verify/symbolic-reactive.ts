// Shared symbolic Dafny emitter for reactive graphs, async races, cleanup CFGs, and purity checks.

export interface ReactiveEdge {
  readonly from: string
  readonly to: string
  readonly guarded?: boolean
  readonly untracked?: boolean
  readonly guardLabel?: string
}
export interface ReactiveCycleSpec {
  readonly id: string
  readonly nodes: readonly string[]
  readonly edges: readonly ReactiveEdge[]
  readonly guards?: readonly string[]
}
export type RxFlattenOp = "SwitchMap" | "ConcatMap" | "ExhaustMap" | "MergeMap"
export interface AsyncRaceSpec {
  readonly id: string
  readonly writeTarget: string
  readonly awaitCount: number
  readonly hasCleanup: boolean
  readonly hasAbortCheck: boolean
  readonly hasEpochCheck: boolean
  readonly flattenOp?: RxFlattenOp
}
export interface CleanupBranchSpec {
  readonly label: string
  readonly acquires: boolean
  readonly disposes: boolean
  readonly afterAwait?: boolean
}
export interface CleanupBalanceSpec {
  readonly id: string
  readonly resource: string
  readonly branches: readonly CleanupBranchSpec[]
}
export interface PurityBranchSpec {
  readonly label: string
  readonly reads: number
  readonly writes: number
  readonly writeTarget?: string
}
export interface PurityCfgSpec {
  readonly id: string
  readonly subject: string
  readonly branches: readonly PurityBranchSpec[]
}
export interface AsyncBoundaryBranchSpec {
  readonly label: string
  readonly preAwaitReads: number
  readonly postAwaitReads: number
  readonly postAwaitCleanup: boolean
  readonly postAwaitHook?: boolean
}
export interface AsyncBoundarySpec {
  readonly id: string
  readonly subject: string
  readonly branches: readonly AsyncBoundaryBranchSpec[]
}
export type TransitionStep = "SyncWrite" | "AwaitBoundary" | "RewrapTransitionWrite"
export interface TransitionBranchSpec {
  readonly label: string
  readonly steps: readonly TransitionStep[]
}
export interface TransitionCfgSpec {
  readonly id: string
  readonly subject: string
  readonly branches: readonly TransitionBranchSpec[]
}
export interface ReactiveCeContext {
  readonly kind: "cycle" | "async-race" | "cleanup" | "purity" | "async-boundary" | "transition"
  readonly subject: string
  readonly branchLabels?: readonly string[]
  readonly fallback: string
}

const RAW_DAFNY_LEAK_RE =
  /\b(?:StepMonotoneCycle|IsAcyclicFlush|ShouldBailout|EvalDerivedOp|AsyncBoundarySafe|DeliverSignal|CleanupContractSafe|WriteReactive|DerivedCycle|DirectCycle|AfterAwait|Ref\(\d+\)|DafnyDt!|poly!|\$Heap|\$Is_|!val!|_module\.)\b/
const MODEL_KV_RE = /\b(e1|e2|aborted1|val|target|activeCount|writes|readCount|branch|b\d+|g\d+)\s*=\s*(-?\d+|true|false)\b/g

/** Sanitize an arbitrary string into a valid Dafny identifier segment. */
export const sanitizeDafnyIdent = (raw: string, fallback = "Obl"): string => {
  const cleaned = raw.replace(/[^A-Za-z0-9_]/g, "_").replace(/^_+/, "")
  return cleaned.length > 0 && !/^\d/.test(cleaned) ? cleaned : `${fallback}_${cleaned}`
}

const findCyclicEdgeIndices = (edges: readonly ReactiveEdge[]): Set<number> => {
  const adj = new Map<string, number[]>()
  edges.forEach((e, i) => {
    if (e.untracked) return
    const list = adj.get(e.from)
    if (list !== undefined) list.push(i)
    else adj.set(e.from, [i])
  })
  const canReach = (start: string, goal: string): boolean => {
    const seen = new Set<string>()
    const stack = [start]
    while (stack.length > 0) {
      const cur = stack.pop()!
      if (cur === goal) return true
      if (seen.has(cur)) continue
      seen.add(cur)
      for (const idx of adj.get(cur) ?? []) stack.push(edges[idx]!.to)
    }
    return false
  }
  const cyclic = new Set<number>()
  edges.forEach((e, i) => {
    if (!e.untracked && canReach(e.to, e.from)) cyclic.add(i)
  })
  return cyclic
}

/** Emit a symbolic Dafny method checking whether an extracted reactive dependency graph can diverge. */
export const emitReactiveCycleMethod = (spec: ReactiveCycleSpec): string => {
  const id = sanitizeDafnyIdent(spec.id, "Cycle")
  const cyclic = [...findCyclicEdgeIndices(spec.edges)]
  const guardCount = Math.max(spec.guards?.length ?? 0, spec.edges.filter((e) => e.guarded).length)
  const gParams = Array.from({ length: guardCount }, (_, i) => `g${i}: bool`).join(", ")
  const params = gParams.length > 0 ? `val: int, target: int, ${gParams}` : "val: int, target: int"
  const lines = [`  method ${id}(${params}) returns (cycleDiverged: bool)`, "    ensures !cycleDiverged", "  {", "    var cur: int := val;", "    cycleDiverged := false;"]
  if (cyclic.length === 0) {
    lines.push("    if cur < target { cur := target; }")
  } else {
    let gIdx = 0
    const allGuarded = cyclic.every((i) => spec.edges[i]!.guarded)
    lines.push("    var active: bool := true;")
    for (const i of cyclic) {
      if (spec.edges[i]!.guarded) {
        const g = `g${Math.min(gIdx, Math.max(0, guardCount - 1))}`
        gIdx += 1
        lines.push(`    if ${g} && cur < target { cur := target; } else { active := false; }`)
      } else {
        lines.push("    if active { cur := cur + 1; }")
      }
    }
    if (!allGuarded) {
      const gCond = guardCount > 0 ? `${Array.from({ length: guardCount }, (_, k) => `g${k}`).join(" && ")} && ` : ""
      lines.push(`    if ${gCond}cur != val { cycleDiverged := true; }`)
    } else {
      lines.push("    if active && cur < target { cycleDiverged := true; }")
    }
  }
  lines.push("  }")
  return lines.join("\n")
}

/** Emit a symbolic 2-request async interleaving method (`e1 < e2`) checking for stale writes after await. */
export const emitAsyncRaceMethod = (spec: AsyncRaceSpec): string => {
  const id = sanitizeDafnyIdent(spec.id, "AsyncRace")
  if (spec.flattenOp !== undefined) {
    return [
      `  method ${id}(e1: nat, e2: nat, aborted1: bool) returns (staleWriteOccurred: bool)`,
      "    requires e1 < e2",
      "    ensures !staleWriteOccurred",
      "  {",
      `    var op: FlattenOp := ${spec.flattenOp};`,
      "    var trace: seq<FlattenEvent> := [Emit, Emit, Complete(1), Complete(0)];",
      "    var end := RunFlattenTrace(InitFlatten(op), trace);",
      "    staleWriteOccurred := !StrictlyIncreasing(end.committed);",
      "    if staleWriteOccurred && !aborted1 && e1 < e2 { staleWriteOccurred := true; }",
      "  }",
    ].join("\n")
  }
  const awaits = Math.max(1, spec.awaitCount)
  const lines = [
    `  method ${id}(e1: nat, e2: nat, aborted1: bool) returns (staleWriteOccurred: bool)`,
    "    requires e1 < e2",
    "    ensures !staleWriteOccurred",
    "  {",
    "    var latestEpoch: nat := e1;",
    "    var req1Canceled: bool := false;",
    "    staleWriteOccurred := false;",
  ]
  for (let i = 0; i < awaits; i += 1) {
    lines.push("    latestEpoch := e2;")
    if (spec.hasCleanup) lines.push("    req1Canceled := true;")
  }
  lines.push("    var canWrite1: bool := !req1Canceled;")
  if (spec.hasAbortCheck) lines.push("    canWrite1 := canWrite1 && !aborted1;")
  if (spec.hasEpochCheck) lines.push("    canWrite1 := canWrite1 && (e1 == latestEpoch);")
  lines.push("    if canWrite1 && e1 < latestEpoch { staleWriteOccurred := true; }", "  }")
  return lines.join("\n")
}

const branchBoolParams = (count: number, fallback: string): string => (count === 0 ? fallback : Array.from({ length: count }, (_, i) => `b${i}: bool`).join(", "))

const emitBranchChain = <T>(branches: readonly T[], render: (b: T, i: number) => readonly string[]): readonly string[] => {
  if (branches.length <= 1) return branches.length === 1 ? render(branches[0]!, 0) : []
  const out: string[] = []
  branches.forEach((b, i) => {
    out.push(i === 0 ? "    if b0 {" : i === branches.length - 1 ? "    } else {" : `    } else if b${i} {`)
    out.push(...render(b, i).map((l) => `  ${l}`))
  })
  out.push("    }")
  return out
}

/** Emit a symbolic lifecycle mount -> cleanup -> remount -> unmount method ensuring `activeCount == 0`. */
export const emitCleanupBalanceMethod = (spec: CleanupBalanceSpec): string => {
  const id = sanitizeDafnyIdent(spec.id, "Cleanup")
  const branches = spec.branches.length > 0 ? spec.branches : [{ label: "effect", acquires: true, disposes: false }]
  const params = branchBoolParams(branches.length > 1 ? branches.length - 1 : 0, "mounted: bool")
  return [
    `  method ${id}(${params}) returns (activeCount: int)`,
    "    ensures activeCount == 0",
    "  {",
    "    var acquired: int := 0;",
    "    var hasSyncCleanup: bool := false;",
    ...emitBranchChain(branches, (b) => [`    acquired := ${b.acquires ? 1 : 0};`, `    hasSyncCleanup := ${!b.acquires || (b.disposes && !b.afterAwait)};`]),
    ...(branches.length === 1
      ? [
          "    if mounted {",
          "      activeCount := acquired;",
          "      if hasSyncCleanup { activeCount := 0; }",
          "      activeCount := activeCount + acquired;",
          "      if hasSyncCleanup { activeCount := 0; }",
          "    } else { activeCount := 0; }",
        ]
      : [
          "    activeCount := acquired;",
          "    if hasSyncCleanup { activeCount := 0; }",
          "    activeCount := activeCount + acquired;",
          "    if hasSyncCleanup { activeCount := 0; }",
        ]),
    "  }",
  ].join("\n")
}

/** Emit a symbolic computed/memo/derived branch-CFG purity method ensuring `writes == 0`. */
export const emitPurityCfgMethod = (spec: PurityCfgSpec): string => {
  const id = sanitizeDafnyIdent(spec.id, "Purity")
  const branches = spec.branches.length > 0 ? spec.branches : [{ label: "body", reads: 1, writes: 0 }]
  const multi = branches.length > 1
  return [
    `  method ${id}(${branchBoolParams(multi ? branches.length - 1 : 0, "initReads: nat")}) returns (writes: nat, readCount: nat)`,
    "    ensures writes == 0",
    "  {",
    "    writes := 0;",
    `    readCount := ${multi ? "0" : "initReads"};`,
    ...emitBranchChain(branches, (b) => [`    readCount := readCount + ${Math.max(0, b.reads)};`, `    writes := writes + ${Math.max(0, b.writes)};`]),
    "  }",
  ].join("\n")
}

/** Emit a symbolic async tracking boundary method (`e1 < e2` + branch flags) ensuring no post-await untracked access. */
export const emitAsyncBoundaryMethod = (spec: AsyncBoundarySpec): string => {
  const id = sanitizeDafnyIdent(spec.id, "AsyncBoundary")
  const branches = spec.branches.length > 0 ? spec.branches : [{ label: "body", preAwaitReads: 0, postAwaitReads: 0, postAwaitCleanup: false }]
  const extra = branches.length > 1 ? `, ${branchBoolParams(branches.length - 1, "b0: bool")}` : ""
  return [
    `  method ${id}(e1: nat, e2: nat${extra}) returns (untrackedAccess: bool)`,
    "    requires e1 < e2",
    "    ensures !untrackedAccess",
    "  {",
    "    var trackingActive: bool := true;",
    "    untrackedAccess := false;",
    "    if e1 < e2 { trackingActive := false; }",
    ...emitBranchChain(branches, (b) =>
      b.postAwaitReads > 0 || b.postAwaitCleanup || b.postAwaitHook === true
        ? ["    if !trackingActive { untrackedAccess := true; }"]
        : [`    var safeReads: nat := ${Math.max(0, b.preAwaitReads)};`]
    ),
    "  }",
  ].join("\n")
}

/** Emit a symbolic async `startTransition` branch CFG method ensuring no post-await `setState` escapes transition scope. */
export const emitTransitionCfgMethod = (spec: TransitionCfgSpec): string => {
  const id = sanitizeDafnyIdent(spec.id, "Transition")
  const branches = spec.branches.length > 0 ? spec.branches : [{ label: "async body", steps: [] }]
  const multi = branches.length > 1
  const lines = [
    `  method ${id}(${branchBoolParams(multi ? branches.length - 1 : 0, "enterTransition: bool")}) returns (escapedSetState: bool)`,
    ...(multi ? [] : ["    requires enterTransition"]),
    "    ensures !escapedSetState",
    "  {",
    `    var inTransition: bool := ${multi ? "true" : "enterTransition"};`,
    "    escapedSetState := false;",
    ...emitBranchChain(branches, (b) => {
      const body = b.steps.map((s) =>
        s === "AwaitBoundary" ? "    inTransition := false;" : s === "SyncWrite" ? "    if !inTransition { escapedSetState := true; }" : "    var rewrapped: bool := true;"
      )
      return body.length > 0 ? body : ["    var noop: bool := true;"]
    }),
    "  }",
  ]
  return lines.join("\n")
}

/** Wrap symbolic reactive verification methods in a standalone Dafny module. */
export const buildSymbolicReactiveModule = (moduleName: string, methods: readonly string[]): string =>
  `module ${sanitizeDafnyIdent(moduleName, "ReactiveCheck")} {\n${methods.join("\n\n")}\n}\n`

const parseBindings = (rawModel: string | undefined): ReadonlyMap<string, string> => {
  const out = new Map<string, string>()
  if (rawModel !== undefined) {
    for (const m of rawModel.matchAll(MODEL_KV_RE)) {
      if (m[1] !== undefined && m[2] !== undefined) out.set(m[1], m[2])
    }
  }
  return out
}

const describeBranch = (bindings: ReadonlyMap<string, string>, labels: readonly string[] | undefined): string => {
  if (labels === undefined || labels.length <= 1) return ""
  for (let i = 0; i < labels.length - 1; i += 1) {
    if (bindings.get(`b${i}`) === "true") return ` on branch "${labels[i]}"`
  }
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
