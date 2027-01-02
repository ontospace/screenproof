// Verifies real symbolic Dafny methods, Bayleaf proofs/refutations, clean counterexamples, and proofLevel reporting.
import { describe, expect, test } from "bun:test"
import { readFileSync } from "node:fs"
import { resolve } from "node:path"
import * as ts from "../src/lang/ts"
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
          { from: "a", to: "b", guarded: true, guard: [{ lhs: "a", op: "==", rhs: { kind: "int", value: 1 } }], update: { kind: "int-const", value: 2 } },
          { from: "b", to: "a", guarded: true, guard: [{ lhs: "b", op: "==", rhs: { kind: "int", value: 1 } }], update: { kind: "int-const", value: 2 } },
        ],
      }),
      emitReactiveCycleMethod({
        id: "CycleBugUnmodeledGuard",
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
    for (const bug of [
      "CycleBugUnguarded",
      "CycleBugGuardedThenUnguarded",
      "CycleBugUnmodeledGuard",
      "RaceBugNoCleanup",
      "RaceBugAbortOnly",
      "CleanupBugBranch",
      "PurityBug",
      "TransBug",
    ]) {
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

  test("Vue composes ref tracking with the kernel and evaluates each watcher path separately", async () => {
    const vuePath = "examples/vue/WatchAsyncLeak.vue"
    const sfc = readFileSync(resolve(REPO_ROOT, vuePath), "utf8")
    const obs = await extractVueObligationsFromSfc(ts, undefined, vuePath, sfc)
    const cycleAt21 = obs.filter((o) => o.ruleId === "vue/watch-cycle-divergence" && o.line === 21)
    expect(cycleAt21.every((o) => o.safe)).toBe(true)

    const batchDfy = buildVueBatchModule("VueSymCheck", obs)
    expect(batchDfy).not.toContain("staleWriteOccurred")
    expect(batchDfy).toContain("DestructureBinding(b,")
    assertNoGroundLemmas(batchDfy)

    const res = await verifyVueObligationsWithBayleaf(obs, { cache, timeoutMs: 25_000 })
    const destr = res.findings.find((f) => f.code === "vue/reactive-destructure-loss")
    expect(destr?.level).toBe("smt-proved")
    for (const symCode of ["vue/watch-async-stale-race", "vue/watch-cycle-divergence", "vue/computed-impure-write", "vue/watch-effect-async-tracking-loss"]) {
      const f = res.findings.find((x) => x.code === symCode)
      expect(f, `expected finding for ${symCode}`).toBeDefined()
      expect(f?.level).toBe(symCode === "vue/watch-cycle-divergence" ? "bounded-model-checked" : "model-checked")
      assertNoRawTokens(f?.counterexample)
    }

    const safeObs = await extractVueObligationsFromCodeFile(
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
  const text = await r.text();
  if (!ctrl.signal.aborted) out.value = text;
})`
    )
    const safeRes = await verifyVueObligationsWithBayleaf(safeObs, { cache, timeoutMs: 25_000 })
    expect(safeRes.findings).toEqual([])
    expect(safeRes.proved.find((p) => p.subject === "vue/reactive-destructure-loss")?.level).toBe("smt-proved")
    expect(safeRes.proved.find((p) => p.ruleId === "vue/watch-async-stale-race")?.level).toBe("model-checked")
    expect(safeRes.proved.find((p) => p.ruleId === "vue/computed-impure-write")?.level).toBe("model-checked")
  }, 60_000)

  test("Svelte verifies lowered paths and reactive flushes at their actual proof levels", async () => {
    const code = [
      "let count = $state(0)",
      "let items = $state.raw<number[]>([])",
      "const doubled = $derived.by(() => { if (count > 0) { count += 1; return count } return 0 })",
      "$effect(() => { count = count + 1 })",
      "$effect(() => { setInterval(() => {}, 100) })",
      "function add(x: number) { items.push(x) }",
    ].join("\n")
    const obs = await extractSvelteObligations(ts, "Bug.svelte.ts", code)
    const built = buildSvelteBatchModule(obs)
    expect(built.source).not.toContain("method Check_")
    assertNoGroundLemmas(built.source)

    const report = await verifySvelteObligationsWithBayleaf(obs, { cache, timeoutMs: 25_000 })
    expect(report.verified.find((v) => v.obligation.ruleId === "svelte/effect-state-cycle" && v.obligation.status === "violation")?.proofLevel).toBe("bounded-model-checked")
    expect(report.verified.find((v) => v.obligation.ruleId === "svelte/derived-impure-write" && v.obligation.status === "violation")?.proofLevel).toBe("smt-proved")
    expect(report.verified.find((v) => v.obligation.ruleId === "svelte/effect-missing-cleanup" && v.obligation.status === "violation")?.proofLevel).toBe("model-checked")
    expect(report.verified.find((v) => v.obligation.ruleId === "svelte/state-raw-inplace-mutation")?.proofLevel).toBe("model-checked")
    report.verified.forEach((v) => assertNoRawTokens(v.counterexample))
  }, 45_000)

  test("Solid composes tracking with its kernel and checks callback execution paths", async () => {
    const code = `import { createEffect, createMemo, createSignal, onCleanup } from "solid-js"
export const Bad = ({ label }: { label: string }) => {
  const [n, setN] = createSignal(0)
  createEffect(() => { setN(n() === 0 ? 1 : 0) })
  createMemo(() => { setN(1); return n() })
  createEffect(async () => { await Promise.resolve(); n(); onCleanup(() => {}) })
  createEffect(() => { setInterval(() => {}, 50) })
  return <div>{label}</div>
}`
    const obs = (await extractSolidFromSourceFile(ts, "Bad.tsx", await parseSourceFile(ts, "Bad.tsx", code))).obligations
    const batch = buildSolidBatchModule(obs)
    expect(batch.source).toContain("ReadPropSnapshot(PropUpdate(oldVal, newVal),")
    assertNoGroundLemmas(batch.source)

    const report = await verifySolidObligationsWithBayleaf(obs, { cache, timeoutMs: 25_000 })
    expect(report.findings.find((f) => f.code === "solid/props-destructure-reactivity-loss")?.level).toBe("smt-proved")
    for (const symCode of ["solid/effect-signal-cycle", "solid/memo-impure-write", "solid/async-owner-loss", "solid/effect-missing-cleanup"]) {
      const f = report.findings.find((x) => x.code === symCode)
      expect(f?.level).toBe("model-checked")
      assertNoRawTokens(f?.counterexample)
    }
  }, 45_000)

  test("Angular composes verified RxJS operators with the kernel and executes signal paths", async () => {
    const code = `import { ChangeDetectionStrategy, Component, Input, computed, effect, signal } from "@angular/core"
import { Observable, mergeMap, switchMap } from "rxjs"
@Component({ changeDetection: ChangeDetectionStrategy.OnPush, template: "" })
class Mixed {
  @Input() items: string[] = []
  count = signal(0)
  result = ""
  badComp = computed(() => { this.count.set(1); return this.count() })
  constructor(s$: Observable<Observable<string>>) {
    s$.subscribe(() => {})

    s$.pipe(mergeMap((q: Observable<string>) => q)).subscribe((r: string) => { this.result = r })
    s$.pipe(switchMap((q: Observable<string>) => q)).subscribe((r: string) => { this.result = r })
  }
  ngOnInit() { effect(() => { this.count.set(this.count() === 0 ? 1 : 0) }) }
  mutate(x: string) { this.items.push(x) }
}`
    const obs = (await extractAngularObligationsFromAst(ts, await parseSourceFile(ts, "mixed.ts", code), "mixed.ts")).obligations
    const dfy = buildAngularBatchModule("AngularSymCheck", obs)
    expect(dfy).toContain("e1: nat, e2: nat, aborted1: bool")
    expect(dfy).toContain("RunFlattenTrace(InitFlatten(op), trace)")
    assertNoGroundLemmas(dfy)

    const report = await verifyAngularBatchWithBayleaf(obs, { cache, timeoutMs: 25_000 })
    expect(report.verified.find((v) => v.obligation.kind === "onpush")?.proofLevel).toBe("model-checked")
    for (const symKind of ["subscription", "computed", "effect", "flatten"] as const) {
      const entry = report.verified.find((v) => v.obligation.kind === symKind)
      expect(entry?.proofLevel).toBe(symKind === "flatten" ? "smt-proved" : "model-checked")
      assertNoRawTokens(entry?.counterexample)
    }
  }, 45_000)
})

describe("React Deep symbolic transitions, reducers, sync-store, and leaf checks", () => {
  const cache = createVcCache()

  test("a reducer proof must depend on the aliased heap, return identity and mutation guards", async () => {
    const check = async (branch: string) =>
      verifyBailoutContracts(
        [
          {
            path: "ReducerReplay.tsx",
            code: `import {useReducer} from "react"
        function reduce(s:{count:number},a:{reset:boolean}){
          const same=s
          if (a.reset) { ${branch} }
          return {count:s.count+1}
        }
        export function Counter(){const [state]=useReducer(reduce,{count:3});return <b>{state.count}</b>}`,
          },
        ],
        { cache }
      )
    const rule = "react-reducer-inplace-mutation-bailout"
    const wrong = await check("same.count=0; return s")
    expect(wrong.findings).toContainEqual(expect.objectContaining({ code: rule, severity: "error", level: "smt-proved" }))
    const fixed = await check("return {count:0}")
    expect(fixed.findings.filter((f) => f.code === rule)).toEqual([])
    expect(fixed.proved).toContainEqual(expect.objectContaining({ ruleId: "deep/react/" + rule, detail: expect.stringContaining("Induction over arbitrary action prefixes") }))
    expect(fixed.receipts).toContainEqual(expect.objectContaining({ ruleId: "deep/react/" + rule, engine: "bayleaf", projection: "holds" }))
  }, 30000)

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
    const res = await save().catch(() => ({ok:false,msg:"request failed"}))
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
    const res = await save().catch(() => ({ok:false,msg:"request failed"}))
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
    expect(badStore.findings.find((f) => f.code === "react-sync-store-unstable-snapshot")?.level).toBe("smt-proved")
  }, 45_000)

  test("refs-lifecycle and reconcile-hydration carry solver evidence", async () => {
    const refs = await verifyRefsLifecycle(
      [
        {
          path: "Box.tsx",
          code: `import { useEffect, useRef } from "react"; export function Box() { const r = useRef<HTMLDivElement|null>(null); useEffect(() => { const n = r.current; return () => { n?.blur() } }, []); return <div ref={(el) => { r.current = el }} /> }`,
        },
      ],
      { cache }
    )
    expect(refs.proofLevel).toBe("smt-proved")

    const recon = await verifyReconcileHydration(
      [{ path: "List.tsx", code: `export function List({ items }: { items: { id: string }[] }) { return <ul>{items.map((x) => <li key={x.id}>{x.id}</li>)}</ul> }` }],
      { cache }
    )
    expect(refs.receipts.length).toBeGreaterThan(0)
    expect(recon.receipts.length).toBeGreaterThan(0)
    expect(recon.proofLevel).toBe("smt-proved")
  }, 30_000)
})
