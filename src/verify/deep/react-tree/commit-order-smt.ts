// Post-order Dafny RenderCommit emission, event simulation, and finding builders for commit-order verification.
import type { ReactTreeDeepFinding } from "./index"
export { lineOf } from "../../ast-utils"

export type CommitPhase = "render" | "mutation-jsx" | "layout" | "passive" | "handler"
export type ActivePhase = Exclude<CommitPhase, "handler">

export interface RefWrite {
  readonly refKey: string
  readonly component: string
  readonly file: string
  readonly line: number
  readonly phase: CommitPhase
  readonly kind: "jsx-ref" | "assign-current" | "imperative-handle" | "registry-write"
}
export interface RefRead {
  readonly refKey: string
  readonly component: string
  readonly file: string
  readonly line: number
  readonly phase: CommitPhase
  readonly detail: string
}
export interface CompCommitInfo {
  readonly name: string
  readonly file: string
  readonly line: number
  readonly props: ReadonlySet<string>
  readonly forwardedRefName?: string
  readonly localRefs: ReadonlySet<string>
  readonly contextRefs: ReadonlyMap<string, string>
  readonly childLinks: readonly { readonly child: string; readonly prop: string; readonly refLocal: string; readonly line: number }[]
  readonly writes: readonly RefWrite[]
  readonly reads: readonly RefRead[]
  readonly flushSyncCalls: readonly { readonly line: number; readonly phase: CommitPhase }[]
}
export interface CommitEvent {
  readonly kind: "write" | "read"
  readonly component: string
  readonly phase: ActivePhase
  readonly line: number
  readonly fiberId: number
  readonly target?: boolean
}
export interface PendingFindingMeta {
  readonly finding: Omit<ReactTreeDeepFinding, "level">
  readonly fallbackBuggy: boolean
}

export const PHASE_ORDER: Readonly<Record<CommitPhase, number>> = { render: 0, "mutation-jsx": 1, layout: 2, passive: 3, handler: 9 }
const DAFNY_PHASE: Readonly<Record<ActivePhase, string>> = { render: "Mutation", "mutation-jsx": "Mutation", layout: "LayoutSetup", passive: "PassiveSetup" }
export const isComponentName = (name: string): boolean => /^[A-Z][A-Za-z0-9_]*$/.test(name)
export const isLayoutHook = (c: string): boolean => c === "useLayoutEffect" || c === "React.useLayoutEffect" || c === "useInsertionEffect" || c === "React.useInsertionEffect"
export const isEffectHook = (c: string): boolean => c === "useEffect" || c === "React.useEffect"
export const isImperativeHook = (c: string): boolean => c === "useImperativeHandle" || c === "React.useImperativeHandle"
export const isFlushSyncCall = (c: string): boolean => c === "flushSync" || c === "ReactDOM.flushSync"
export const phaseLabel = (p: CommitPhase): string => (p === "render" ? "render body" : p === "layout" ? "useLayoutEffect" : p === "passive" ? "useEffect" : p)

export const buildPostOrder = (
  comps: readonly CompCommitInfo[],
  childrenOf: ReadonlyMap<string, readonly string[]>,
  parentsOf: ReadonlyMap<string, ReadonlySet<string>>
): string[] => {
  const names = new Set(comps.map((c) => c.name))
  const visited = new Set<string>()
  const order: string[] = []
  const dfs = (cur: string): void => {
    if (visited.has(cur)) return
    visited.add(cur)
    for (const ch of childrenOf.get(cur) ?? []) if (names.has(ch)) dfs(ch)
    order.push(cur)
  }
  for (const n of names) if ((parentsOf.get(n)?.size ?? 0) === 0) dfs(n)
  for (const n of names) dfs(n)
  return order
}

export const emitRenderCommitOrderMethod = (id: string, events: readonly CommitEvent[], hasDomWrite: boolean): string => {
  const mutFibers = [...new Set(events.filter((e) => e.phase === "mutation-jsx" && e.kind === "write").map((e) => e.fiberId))]
  const layFibers = [...new Set(events.filter((e) => e.phase === "layout").map((e) => e.fiberId))]
  const pasFibers = [...new Set(events.filter((e) => e.phase === "passive").map((e) => e.fiberId))]
  const steps = events.flatMap((ev) => {
    const rank = ev.phase === "render" ? "-1" : `PhaseRank(${DAFNY_PHASE[ev.phase]})`
    if (ev.kind === "write") return [`      ready := true;`, `      writeRank := ${rank};`]
    return ev.target === true ? [`      if !ready { readBeforeWrite := true; readRank := ${rank}; }`] : []
  })
  return [
    `  method ${id}(isUpdate: bool, prevMounted: bool) returns (readBeforeWrite: bool, readRank: int, writeRank: int)`,
    `    ensures !readBeforeWrite`,
    `  {`,
    `    var log := BuildCommitLog(1, if isUpdate then 1 else 0, [${mutFibers.join(", ")}], [], [${layFibers.join(", ")}], [], [${pasFibers.join(", ")}]);`,
    `    var ready: bool := ${hasDomWrite ? "isUpdate && prevMounted" : "false"};`,
    `    readBeforeWrite := false;`,
    `    readRank := -1;`,
    `    writeRank := 99;`,
    `    if |log| >= 1 {`,
    ...steps,
    `    }`,
    `  }`,
  ].join("\n")
}

export const emitFlushSyncMethod = (id: string, phase: CommitPhase): string => {
  const pExpr = phase === "render" ? "-1" : phase === "handler" ? "PhaseRank(PassiveSetup) + 1" : `PhaseRank(${DAFNY_PHASE[phase]})`
  return [
    `  method ${id}(isUpdate: bool) returns (flushInLifecycle: bool)`,
    `    ensures !flushInLifecycle`,
    `  {`,
    `    var curRank: int := ${pExpr};`,
    `    if isUpdate { flushInLifecycle := curRank <= PhaseRank(PassiveSetup); }`,
    `    else { flushInLifecycle := curRank <= PhaseRank(PassiveSetup); }`,
    `  }`,
  ].join("\n")
}

export const simulateEvents = (events: readonly CommitEvent[]): boolean => {
  let ready = false
  for (const ev of events) {
    if (ev.kind === "write") ready = true
    else if (ev.target === true && !ready) return true
  }
  return false
}

export const buildReadFinding = (r: RefRead, w: RefWrite, isAncestorWrite: boolean): Omit<ReactTreeDeepFinding, "level"> => {
  if (r.phase === "layout" && w.phase === "layout" && isAncestorWrite) {
    return {
      code: "commit-order-child-reads-parent-layout",
      severity: "error",
      check: "commit-order",
      component: r.component,
      file: r.file,
      line: r.line,
      message: `Child ${r.component}.useLayoutEffect reads ${r.detail} before Parent ${w.component}.useLayoutEffect populates it (post-order: child layout runs before parent layout).`,
      counterexample: `On initial mount, ${r.component}.useLayoutEffect (line ${r.line}) reads ${r.detail} while it is still empty; ${w.component}.useLayoutEffect (line ${w.line}) assigns it afterward.`,
      witness: [
        "1. Mutation phase completes without attaching this ref",
        `2. ${r.component}.useLayoutEffect (${r.file}:${r.line}) reads ${r.detail} (still null)`,
        `3. ${w.component}.useLayoutEffect (${w.file}:${w.line}) populates ref after child layout finishes`,
      ],
    }
  }
  if (r.phase === "layout" && w.phase === "passive") {
    return {
      code: "commit-order-layout-reads-passive",
      severity: "error",
      check: "commit-order",
      component: r.component,
      file: r.file,
      line: r.line,
      message: `${r.component}.useLayoutEffect reads ${r.detail} populated in ${w.component}.useEffect (layout runs before passive effects, so the value is empty during layout).`,
      counterexample: `On initial mount, ${r.component}.useLayoutEffect (line ${r.line}) runs before ${w.component}.useEffect (line ${w.line}) populates ${r.detail}.`,
      witness: [
        `1. ${r.component}.useLayoutEffect (${r.file}:${r.line}) reads ${r.detail} during layout`,
        `2. ${w.component}.useEffect (${w.file}:${w.line}) populates it later during the passive effect phase`,
      ],
    }
  }
  return {
    code: "commit-order-render-reads-uncommitted-ref",
    severity: "error",
    check: "commit-order",
    component: r.component,
    file: r.file,
    line: r.line,
    message: `${r.component} reads ${r.detail} during render before ${w.component} populates it in ${phaseLabel(w.phase)}.`,
    counterexample: `On initial mount, ${r.component} (line ${r.line}) reads ${r.detail} during render before ${w.component} (line ${w.line}) writes it in ${phaseLabel(w.phase)}.`,
    witness: [`1. ${r.component} (${r.file}:${r.line}) reads ${r.detail} during render`, `2. ${w.component} (${w.file}:${w.line}) writes it in ${phaseLabel(w.phase)}`],
  }
}

export const pushUniqueFinding = (out: ReactTreeDeepFinding[], seen: Set<string>, f: ReactTreeDeepFinding): void => {
  const key = `${f.code}:${f.file}:${f.line}`
  if (!seen.has(key)) {
    seen.add(key)
    out.push(f)
  }
}
