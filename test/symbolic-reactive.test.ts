// Verifies real symbolic Dafny methods, Bayleaf proofs/refutations, clean counterexamples, and proofLevel reporting.
import { describe, expect, test } from "bun:test"
import { readFileSync } from "node:fs"
import { resolve } from "node:path"
import ts from "typescript"
import { buildAngularBatchModule, verifyAngularBatchWithBayleaf } from "../src/frameworks/angular/compose"
import { extractAngularObligationsFromAst } from "../src/frameworks/angular/extract"
import { buildSolidBatchModule, verifySolidObligationsWithBayleaf } from "../src/frameworks/solid/compose"
import { extractSolidFromSourceFile } from "../src/frameworks/solid/extract"
import { buildSvelteBatchModule, verifySvelteObligationsWithBayleaf } from "../src/frameworks/svelte/compose"
import { extractSvelteObligations } from "../src/frameworks/svelte/extract"
import { buildVueBatchModule, verifyVueObligationsWithBayleaf } from "../src/frameworks/vue/compose"
import { extractVueObligationsFromCodeFile, extractVueObligationsFromSfc } from "../src/frameworks/vue/extract"
import { parseSourceFile } from "../src/verify/ast-utils"
import { proveDafnyWithBayleaf } from "../src/verify/bayleaf"
import { createVcCache } from "../src/verify/cache"
import { emitReducer } from "../src/verify/deep/react-tree/bayleaf-lower"
import { verifyBailoutContracts, verifyReconcileHydration, verifyRefsLifecycle, verifySyncStore, verifyTransitionsSuspense } from "../src/verify/deep/react-tree"
import {
  buildSymbolicReactiveModule,
  emitAsyncRaceMethod,
  emitCleanupBalanceMethod,
  emitPurityCfgMethod,
  emitReactiveCycleMethod,
  emitTransitionCfgMethod,
  formatReactiveCounterexample,
} from "../src/verify/symbolic-reactive"
import { checkDafnyVacuity } from "../src/verify/vacuity"

const REPO_ROOT = resolve(import.meta.dir, "..")
const RAW_DAFNY_TOKENS = [
  "StepMonotoneCycle",
  "IsAcyclicFlush",
  "ShouldBailout",
  "EvalDerivedOp",
  "AsyncBoundarySafe",
  "DeliverSignal",
  "CleanupContractSafe",
  "WriteReactive",
  "DafnyDt!",
  "poly!",
]

const GROUND_LEMMA_PATTERNS = [
  /ensures\s+IsEffectPhaseTracked\(AfterAwait\)/,
  /ensures\s+WatchConverges\(true,\s*false\)/,
  /ensures\s+IsAcyclicFlush\(DirectCycle,\s*false\)/,
  /ensures\s+EdgeTerminates\(EffectEdge\(0,\s*0,\s*Unguarded\)\)/,
  /ensures\s+RawWriteNotifies\(RuneVal\(0,\s*0\),\s*InPlaceWrite\(1\)\)/,
]

const assertNoRawTokens = (text: string | undefined): void => {
  if (text === undefined) return
  for (const tok of RAW_DAFNY_LEAK_LIST) {
    expect(text, `leaked raw Dafny token "${tok}" in "${text}"`).not.toContain(tok)
  }
}
const RAW_DAFNY_LEAK_LIST = RAW_DAFNY_TOKENS

const assertNoGroundLemmas = (dfy: string): void => {
  for (const re of GROUND_LEMMA_PATTERNS) expect(dfy).not.toMatch(re)
}

describe("symbolic-reactive shared Dafny emitter", () => {
  test("emits real symbolic cycle, async-race, cleanup, purity, and transition methods that prove and refute via Bayleaf", async () => {
    const mod = buildSymbolicReactiveModule("SymReactiveTest", [
      emitReactiveCycleMethod({ id: "CycleSafeAcyclic", nodes: ["a", "b"], edges: [{ from: "a", to: "b" }] }),
      emitReactiveCycleMethod({
        id: "CycleSafeGuarded",
        nodes: ["a", "b"],
        edges: [
          { from: "a", to: "b", guarded: true },
          { from: "b", to: "a", guarded: true },
        ],
      }),
      emitReactiveCycleMethod({
        id: "CycleBugUnguarded",
        nodes: ["a", "b"],
        edges: [
          { from: "a", to: "b" },
          { from: "b", to: "a" },
        ],
      }),
      emitReactiveCycleMethod({
        id: "CycleBugGuardedThenUnguarded",
        nodes: ["a", "b"],
        edges: [
          { from: "a", to: "b", guarded: true },
          { from: "b", to: "a", guarded: false },
        ],
      }),
      emitAsyncRaceMethod({ id: "RaceSafe", writeTarget: "data", awaitCount: 2, hasCleanup: true, hasAbortCheck: true, hasEpochCheck: false }),
      emitAsyncRaceMethod({ id: "RaceBugNoCleanup", writeTarget: "data", awaitCount: 1, hasCleanup: false, hasAbortCheck: false, hasEpochCheck: false }),
      emitAsyncRaceMethod({ id: "RaceBugAbortOnly", writeTarget: "data", awaitCount: 1, hasCleanup: false, hasAbortCheck: true, hasEpochCheck: false }),
      emitCleanupBalanceMethod({
        id: "CleanupSafe",
        resource: "timer",
        branches: [
          { label: "a", acquires: true, disposes: true },
          { label: "b", acquires: false, disposes: false },
        ],
      }),
      emitCleanupBalanceMethod({
        id: "CleanupBugBranch",
        resource: "timer",
        branches: [
          { label: "fast", acquires: true, disposes: true },
          { label: "slow", acquires: true, disposes: false },
        ],
      }),
      emitPurityCfgMethod({
        id: "PuritySafe",
        subject: "total",
        branches: [
          { label: "a", reads: 1, writes: 0 },
          { label: "b", reads: 2, writes: 0 },
        ],
      }),
      emitPurityCfgMethod({
        id: "PurityBug",
        subject: "total",
        branches: [
          { label: "ok", reads: 1, writes: 0 },
          { label: "mutate", reads: 1, writes: 1 },
        ],
      }),
      emitTransitionCfgMethod({
        id: "TransSafe",
        subject: "Editor",
        branches: [
          { label: "ok", steps: ["AwaitBoundary", "RewrapTransitionWrite"] },
          { label: "err", steps: ["AwaitBoundary", "RewrapTransitionWrite"] },
        ],
      }),
      emitTransitionCfgMethod({
        id: "TransBug",
        subject: "Editor",
        branches: [
          { label: "ok", steps: ["AwaitBoundary", "RewrapTransitionWrite"] },
          { label: "err", steps: ["AwaitBoundary", "SyncWrite"] },
        ],
      }),
    ])

    expect(checkDafnyVacuity(mod).vacuous).toBe(false)
    expect(mod).toContain("e1: nat, e2: nat, aborted1: bool")
    expect(mod).toContain("val: int, target: int")
    expect(mod).toContain("b0: bool")
    assertNoGroundLemmas(mod)

    const res = await proveDafnyWithBayleaf(mod, { fileName: "SymReactiveTest.dfy", ruleId: "test/symbolic-reactive", timeoutMs: 25_000 })
    const byShort = new Map(res.members.map((m) => [m.name.replace(/^[^.]+\./, ""), m]))

    for (const safe of ["CycleSafeAcyclic", "CycleSafeGuarded", "RaceSafe", "CleanupSafe", "PuritySafe", "TransSafe"]) {
      expect(byShort.get(safe)?.outcome, `${safe} should prove`).toBe("Correct")
    }
    for (const bug of ["CycleBugUnguarded", "CycleBugGuardedThenUnguarded", "RaceBugNoCleanup", "RaceBugAbortOnly", "CleanupBugBranch", "PurityBug", "TransBug"]) {
      expect(byShort.get(bug)?.outcome, `${bug} should refute`).toBe("Errors")
    }

    const raceCe = formatReactiveCounterexample("e1 = 0\ne2 = 1\naborted1 = false", { kind: "async-race", subject: "data", fallback: "stale write" })
    expect(raceCe).toContain("Request #0")
    expect(raceCe).toContain("request #1")
    assertNoRawTokens(raceCe)

    const transCe = formatReactiveCounterexample("b0 = false", { kind: "transition", subject: "setError", branchLabels: ["ok", "else (ok)"], fallback: "escape" })
    expect(transCe).toContain('branch "else (ok)"')
    assertNoRawTokens(transCe)
  }, 45_000)
})

describe("Vue, Svelte, Solid, and Angular symbolic verification", () => {
  const cache = createVcCache()

  test("Vue emits symbolic params, earns smt-proved across all 5 rules, and keeps WatchAsyncLeak.vue:21 clean of cycle FP", async () => {
    const vuePath = "examples/vue/WatchAsyncLeak.vue"
    const sfc = readFileSync(resolve(REPO_ROOT, vuePath), "utf8")
    const obs = extractVueObligationsFromSfc(ts, undefined, vuePath, sfc)
    const cycleAt21 = obs.filter((o) => o.ruleId === "vue/watch-cycle-divergence" && o.line === 21)
    expect(cycleAt21).toEqual([])

    const batchDfy = buildVueBatchModule("VueSymCheck", obs)
    expect(batchDfy).toContain("e1: nat, e2: nat, aborted1: bool")
    expect(batchDfy).toContain("val: int, target: int")
    expect(batchDfy).toContain("DestructureBinding(b,")
    assertNoGroundLemmas(batchDfy)

    const res = await verifyVueObligationsWithBayleaf(obs, { cache, timeoutMs: 25_000 })
    const destr = res.findings.find((f) => f.code === "vue/reactive-destructure-loss")
    expect(destr?.level).toBe("smt-proved")
    for (const symCode of ["vue/watch-async-stale-race", "vue/watch-cycle-divergence", "vue/computed-impure-write", "vue/watch-effect-async-tracking-loss"]) {
      const f = res.findings.find((x) => x.code === symCode)
      expect(f, `expected finding for ${symCode}`).toBeDefined()
      expect(f?.level).toBe("smt-proved")
      assertNoRawTokens(f?.counterexample)
    }

    const safeObs = extractVueObligationsFromCodeFile(
      ts,
      undefined,
      "Safe.ts",
      `import { computed, reactive, ref, toRefs, watch } from "vue"
const state = reactive({ n: 0 })
const { n } = toRefs(state)
const dbl = computed(() => (n.value > 0 ? n.value * 2 : 0))
const out = ref("")
watch(n, async (next, _old, onCleanup) => {
  const ctrl = new AbortController()
  onCleanup(() => ctrl.abort())
  const r = await fetch("/api/" + next, { signal: ctrl.signal })
  if (!ctrl.signal.aborted) out.value = await r.text()
})`
    )
    const safeRes = await verifyVueObligationsWithBayleaf(safeObs, { cache, timeoutMs: 25_000 })
    expect(safeRes.findings).toEqual([])
    expect(safeRes.proved.find((p) => p.subject === "vue/reactive-destructure-loss")?.level).toBe("smt-proved")
    expect(safeRes.proved.find((p) => p.subject === "vue/watch-async-stale-race")?.level).toBe("smt-proved")
    expect(safeRes.proved.find((p) => p.subject === "vue/computed-impure-write")?.level).toBe("smt-proved")
  }, 60_000)

  test("Svelte emits symbolic methods and earns smt-proved across all 5 rules", async () => {
    const code = [
      "let count = $state(0)",
      "let items = $state.raw<number[]>([])",
      "const doubled = $derived.by(() => { if (count > 0) { count += 1; return count } return 0 })",
      "$effect(() => { count = count + 1 })",
      "$effect(() => { setInterval(() => {}, 100) })",
      "function add(x: number) { items.push(x) }",
    ].join("\n")
    const obs = extractSvelteObligations(ts, "Bug.svelte.ts", code)
    const built = buildSvelteBatchModule(obs)
    expect(built.source).toContain("val: int, target: int")
    expect(built.source).toContain("b0: bool")
    expect(built.source).toContain("activeCount: int")
    expect(built.source).toContain("RawWriteNotifies(cur,")
    assertNoGroundLemmas(built.source)

    const report = await verifySvelteObligationsWithBayleaf(obs, { cache, timeoutMs: 25_000 })
    expect(report.verified.find((v) => v.obligation.ruleId === "svelte/effect-state-cycle" && v.obligation.status === "violation")?.proofLevel).toBe("smt-proved")
    expect(report.verified.find((v) => v.obligation.ruleId === "svelte/derived-impure-write" && v.obligation.status === "violation")?.proofLevel).toBe("smt-proved")
    expect(report.verified.find((v) => v.obligation.ruleId === "svelte/effect-missing-cleanup" && v.obligation.status === "violation")?.proofLevel).toBe("smt-proved")
    expect(report.verified.find((v) => v.obligation.ruleId === "svelte/state-raw-inplace-mutation")?.proofLevel).toBe("smt-proved")
    report.verified.forEach((v) => assertNoRawTokens(v.counterexample))
  }, 45_000)

  test("Solid emits symbolic methods and earns smt-proved across all 5 rules", async () => {
    const code = `import { createEffect, createMemo, createSignal, onCleanup } from "solid-js"
export const Bad = ({ label }: { label: string }) => {
  const [n, setN] = createSignal(0)
  createEffect(() => { setN(n() + 1) })
  createMemo(() => { setN(1); return n() })
  createEffect(async () => { await Promise.resolve(); n(); onCleanup(() => {}) })
  createEffect(() => { setInterval(() => {}, 50) })
  return <div>{label}</div>
}`
    const obs = extractSolidFromSourceFile(ts, "Bad.tsx", parseSourceFile(ts, "Bad.tsx", code)).obligations
    const batch = buildSolidBatchModule(obs)
    expect(batch.source).toContain("val: int, target: int")
    expect(batch.source).toContain("e1: nat, e2: nat")
    expect(batch.source).toContain("activeCount: int")
    expect(batch.source).toContain("ReadPropSnapshot(PropUpdate(oldVal, newVal),")
    assertNoGroundLemmas(batch.source)

    const report = await verifySolidObligationsWithBayleaf(obs, { cache, timeoutMs: 25_000 })
    expect(report.findings.find((f) => f.code === "solid/props-destructure-reactivity-loss")?.level).toBe("smt-proved")
    for (const symCode of ["solid/effect-signal-cycle", "solid/memo-impure-write", "solid/async-owner-loss", "solid/effect-missing-cleanup"]) {
      const f = report.findings.find((x) => x.code === symCode)
      expect(f?.level).toBe("smt-proved")
      assertNoRawTokens(f?.counterexample)
    }
  }, 45_000)

  test("Angular emits symbolic methods and earns smt-proved across all 5 rules", async () => {
    const code = `import { ChangeDetectionStrategy, Component, Input, computed, effect, signal } from "@angular/core"
import { mergeMap, switchMap } from "rxjs"
@Component({ changeDetection: ChangeDetectionStrategy.OnPush, template: "" })
class Mixed {
  @Input() items: string[] = []
  count = signal(0)
  result = ""
  badComp = computed(() => { this.count.set(1); return this.count() })
  constructor(s$: any, api: any) {
    s$.subscribe(() => {})
    effect(() => { this.count.set(this.count() + 1) })
    s$.pipe(mergeMap((q: any) => api(q))).subscribe((r: string) => { this.result = r })
    s$.pipe(switchMap((q: any) => api(q))).subscribe((r: string) => { this.result = r })
  }
  mutate(x: string) { this.items.push(x) }
}`
    const obs = extractAngularObligationsFromAst(ts, parseSourceFile(ts, "mixed.ts", code), "mixed.ts").obligations
    const dfy = buildAngularBatchModule("AngularSymCheck", obs)
    expect(dfy).toContain("e1: nat, e2: nat, aborted1: bool")
    expect(dfy).toContain("val: int, target: int")
    expect(dfy).toContain("activeCount: int")
    expect(dfy).toContain("RunFlattenTrace(InitFlatten(op), trace)")
    expect(dfy).toContain("RunChangeDetection(OnPushCD, prevRef, cur)")
    assertNoGroundLemmas(dfy)

    const report = await verifyAngularBatchWithBayleaf(obs, { cache, timeoutMs: 25_000 })
    expect(report.verified.find((v) => v.obligation.kind === "onpush")?.proofLevel).toBe("smt-proved")
    for (const symKind of ["subscription", "computed", "effect", "flatten"] as const) {
      const entry = report.verified.find((v) => v.obligation.kind === symKind)
      expect(entry?.proofLevel).toBe("smt-proved")
      assertNoRawTokens(entry?.counterexample)
    }
  }, 45_000)
})

describe("React Deep symbolic transitions, reducers, sync-store, and leaf checks", () => {
  const cache = createVcCache()

  test("emitReducer emits ApplyReducer_<id>(branch: nat, s: Value)", () => {
    const dfy = emitReducer({
      id: "ReducerTest",
      name: "todoReducer",
      arms: [
        { label: "add", changesState: true, returnsSameRef: true, mutatesInPlace: true },
        { label: "reset", changesState: true, returnsSameRef: false, mutatesInPlace: false },
      ],
    })
    expect(dfy).toContain("function ApplyReducer_ReducerTest(branch: nat, s: Value): Value")
    expect(dfy).toContain("branch < 2")
  })

  test("transitions-suspense earns smt-proved on branched async startTransition", async () => {
    const bad = await verifyTransitionsSuspense(
      [
        {
          path: "Branched.tsx",
          code: `import { startTransition, useState } from "react"
declare const save: () => Promise<{ ok: boolean; msg: string }>
export function Editor() {
  const [, setStatus] = useState("idle")
  const [, setError] = useState("")
  const submit = () => startTransition(async () => {
    const res = await save()
    if (res.ok) { startTransition(() => setStatus("saved")) } else { setError(res.msg) }
  })
  return <button onClick={submit}>Save</button>
}`,
        },
      ],
      { cache }
    )
    expect(bad.ok).toBe(false)
    expect(bad.proofLevel).toBe("smt-proved")
    const f = bad.findings.find((x) => x.code === "react-transition-post-await-scope-loss")
    expect(f?.level).toBe("smt-proved")
    assertNoRawTokens(f?.counterexample)

    const good = await verifyTransitionsSuspense(
      [
        {
          path: "Clean.tsx",
          code: `import { startTransition, useState } from "react"
declare const save: () => Promise<{ ok: boolean; msg: string }>
export function Editor() {
  const [, setStatus] = useState("idle")
  const [, setError] = useState("")
  const submit = () => startTransition(async () => {
    const res = await save()
    if (res.ok) { startTransition(() => setStatus("saved")) } else { startTransition(() => setError(res.msg)) }
  })
  return <button onClick={submit}>Save</button>
}`,
        },
      ],
      { cache }
    )
    expect(good.ok).toBe(true)
    expect(good.proofLevel).toBe("smt-proved")
  }, 45_000)

  test("bailout-contracts earns smt-proved on reducer immutability and sync-store earns smt-proved on multi-branch Apply_<fn>", async () => {
    const badRed = await verifyBailoutContracts(
      [
        {
          path: "BadReducer.tsx",
          code: `import { useReducer } from "react"
function reducer(state: { items: string[] }, action: { type: string; item: string }) {
  switch (action.type) {
    case "add": state.items.push(action.item); return state
    default: return { ...state }
  }
}
export function Todos() { const [s] = useReducer(reducer, { items: [] }); return <div>{s.items.length}</div> }`,
        },
      ],
      { cache }
    )
    expect(badRed.ok).toBe(false)
    expect(badRed.proofLevel).toBe("smt-proved")
    expect(badRed.findings.find((f) => f.code === "react-reducer-inplace-mutation-bailout")?.level).toBe("smt-proved")

    const badStore = await verifySyncStore(
      [
        {
          path: "MultiBranchStore.tsx",
          code: `import { useSyncExternalStore } from "react"
const listeners = new Set<() => void>()
let count = 0
const subscribe = (cb: () => void) => { listeners.add(cb); return () => { listeners.delete(cb) } }
export const updateCount = (silent: boolean) => {
  if (silent) { count += 1; return }
  count += 1
  for (const l of listeners) l()
}
export const Counter = () => <div>{useSyncExternalStore(subscribe, () => ({ count }), () => ({ count: 0 })).count}</div>`,
        },
      ],
      { cache }
    )
    expect(badStore.ok).toBe(false)
    expect(badStore.proofLevel).toBe("smt-proved")
    expect(badStore.findings.find((f) => f.code === "react-sync-store-silent-mutation")?.level).toBe("smt-proved")
    expect(badStore.findings.find((f) => f.code === "react-sync-store-unstable-snapshot")?.level).toBe("static-ir-proved")
  }, 45_000)

  test("refs-lifecycle and reconcile-hydration stay static-ir-proved", async () => {
    const refs = await verifyRefsLifecycle(
      [
        {
          path: "Box.tsx",
          code: `import { useEffect, useRef } from "react"; export function Box() { const r = useRef<HTMLDivElement|null>(null); useEffect(() => { const n = r.current; return () => { n?.blur() } }, []); return <div ref={(el) => { r.current = el }} /> }`,
        },
      ],
      { cache }
    )
    expect(refs.proofLevel).toBe("static-ir-proved")

    const recon = await verifyReconcileHydration(
      [{ path: "List.tsx", code: `export function List({ items }: { items: { id: string }[] }) { return <ul>{items.map((x) => <li key={x.id}>{x.id}</li>)}</ul> }` }],
      { cache }
    )
    expect(recon.proofLevel).toBe("static-ir-proved")
  }, 30_000)
})
