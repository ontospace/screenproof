// Unit and Bayleaf proof tests for the Angular framework plugin (Signals, OnPush, and RxJS).
import { afterAll, beforeAll, describe, expect, test } from "bun:test"
import { readFileSync } from "node:fs"
import { resolve } from "node:path"
import * as ts from "../src/lang/ts"
import { angularFrameworkPlugin } from "../src/frameworks/angular/plugin"
import { verifyAngularBatchWithBayleaf } from "../src/frameworks/angular/compose"
import { extractAngularObligationsFromAst } from "../src/frameworks/angular/extract"
import { getFrameworkPlugin, registerFrameworkPlugin, unregisterFrameworkPlugin } from "../src/frameworks/registry"
import { parseSourceFile } from "../src/verify/ast-utils"
import { findBayleafBinary, proveDafnyWithBayleaf } from "../src/verify/bayleaf"
import { createVcCache } from "../src/verify/cache"
import { checkDafnyVacuity } from "../src/verify/vacuity"
import type { FrameworkVerifyContext } from "../src/frameworks/types"

const REPO_ROOT = resolve(import.meta.dir, "..")
const KERNEL_PATH = resolve(REPO_ROOT, "specs/frameworks/angular/SignalsRxKernel.dfy")
const EXAMPLE_BUG_PATH = resolve(REPO_ROOT, "examples/angular/LeakedSubscription.ts")

const makeCtx = (codeFiles: readonly { readonly path: string; readonly code: string }[], backend?: "native" | "wasm"): FrameworkVerifyContext => ({
  codeFiles,
  tsxFiles: [],
  allProjectPaths: codeFiles.map((f) => f.path),
  cache: createVcCache(),
  ...(backend !== undefined ? { bayleafBackend: backend } : {}),
})

const extract = async (path: string, code: string) => await extractAngularObligationsFromAst(ts, await parseSourceFile(ts, path, code), path)

let registeredByTest = false

beforeAll(() => {
  if (getFrameworkPlugin("angular") === undefined) {
    registerFrameworkPlugin(angularFrameworkPlugin)
    registeredByTest = true
  }
})

afterAll(() => {
  if (registeredByTest) unregisterFrameworkPlugin("angular")
})

describe("Angular framework plugin", () => {
  test("plugin metadata and catalog cover all 5 angular/* rules", () => {
    expect(angularFrameworkPlugin.id).toBe("angular")
    expect(angularFrameworkPlugin.phase).toBe("extract")
    expect(angularFrameworkPlugin.packages).toContain("@angular/core")
    expect(angularFrameworkPlugin.kernels[0]?.id).toBe("angular/SignalsRxKernel")
    expect(angularFrameworkPlugin.rules.map((r) => ("id" in r ? r.id : r[0]))).toEqual([
      "angular/subscription-lifecycle-leak",
      "angular/computed-impure-write",
      "angular/effect-signal-cycle",
      "angular/onpush-inplace-mutation-bailout",
      "angular/unbounded-mergemap-state-race",
    ])
  })

  test("fast cue rejects non-Angular code in <1ms and matches @angular imports", async () => {
    const nonAngularCtx = makeCtx([{ path: "src/App.tsx", code: `import React from "react"; export const App = () => <div />` }])
    const start = performance.now()
    const nonAngular = await angularFrameworkPlugin.cue(nonAngularCtx)
    const elapsed = performance.now() - start
    expect(nonAngular).toBe(false)
    expect(elapsed).toBeLessThan(1)
    expect(await angularFrameworkPlugin.cue(makeCtx([{ path: "src/app.component.ts", code: `import { Component } from "@angular/core"` }]))).toBe(true)
    expect(await angularFrameworkPlugin.cue(makeCtx([{ path: "src/http.ts", code: `import { HttpClient } from "@angular/common/http"` }]))).toBe(true)
  })

  test("extracts positive and negative cases for all 5 Angular rules", async () => {
    // 1. Subscription leak vs safe cleanup
    const subBad = await extract(
      "sub-bad.ts",
      `import { Component } from "@angular/core"
       import { Observable } from "rxjs"
       @Component({ template: "" })
       class Feed {
         constructor(s$: Observable<number>) { s$.subscribe(() => {}) }
       }`
    )
    expect(subBad.obligations.some((o) => o.ruleId === "angular/subscription-lifecycle-leak" && !o.safe)).toBe(true)

    const subGood = await extract(
      "sub-good.ts",
      `import { Component } from "@angular/core"
       import { takeUntilDestroyed } from "@angular/core/rxjs-interop"
       import { Observable, Subject, Subscription, takeUntil } from "rxjs"
       @Component({ template: "" })
       class Feed {
         destroy$ = new Subject<void>()
         manual: Subscription
         constructor(s$: Observable<number>) {
           this.manual = s$.subscribe(() => {})
           s$.pipe(takeUntilDestroyed()).subscribe(() => {})
           s$.pipe(takeUntil(this.destroy$)).subscribe(() => {})
         }
         ngOnDestroy() { this.manual.unsubscribe(); this.destroy$.next() }
       }`
    )
    expect(subGood.obligations.filter((o) => o.ruleId === "angular/subscription-lifecycle-leak").map((o) => o.safe)).toEqual([true])

    // 2. computed() impure write vs pure read
    const compBad = await extract(
      "comp-bad.ts",
      `import { computed, signal } from "@angular/core"
       const a = signal(0)
       const b = signal(0)
       const bad = computed(() => { b.set(a() + 1); return a() })`
    )
    expect(compBad.obligations.some((o) => o.ruleId === "angular/computed-impure-write" && !o.safe)).toBe(true)

    const compGood = await extract(
      "comp-good.ts",
      `import { computed, signal } from "@angular/core"
       const a = signal(0)
       const ok = computed(() => a() * 2)`
    )
    expect(compGood.obligations.some((o) => o.ruleId === "angular/computed-impure-write" && o.safe)).toBe(true)

    // 3. effect() signal cycle vs untracked / guarded
    const effBad = await extract(
      "eff-bad.ts",
      `import { effect, signal } from "@angular/core"
       const count = signal(0)
       effect(() => { count.set(count() === 0 ? 1 : 0) })`
    )
    expect(effBad.obligations.some((o) => o.ruleId === "angular/effect-signal-cycle" && !o.safe)).toBe(true)

    const effScc = await extract(
      "eff-scc.ts",
      `import { effect, signal } from "@angular/core"
       const a = signal(0); const b = signal(0)
       effect(() => { b.set(a() + 1) })
       effect(() => { a.set(b() + 1) })`
    )
    expect(effScc.obligations.filter((o) => o.ruleId === "angular/effect-signal-cycle" && !o.safe).length).toBe(2)

    const effGood = await extract(
      "eff-good.ts",
      `import { effect, signal, untracked } from "@angular/core"
       const count = signal(0)
       effect(() => { if (count() < 5) { count.update((v) => v + 1) } })
       effect(() => { const cur = count(); untracked(() => count.set(cur)) })`
    )
    expect(effGood.obligations.filter((o) => o.ruleId === "angular/effect-signal-cycle").every((o) => o.safe)).toBe(true)

    // 4. OnPush in-place mutation vs new reference
    const onPushBad = await extract(
      "onpush-bad.ts",
      `import { ChangeDetectionStrategy, Component, Input, signal } from "@angular/core"
       @Component({ changeDetection: ChangeDetectionStrategy.OnPush, template: "" })
       class List {
         @Input() items: string[] = []
         tags = signal<string[]>([])
         addItem(x: string) { this.items.push(x) }
         addTag(t: string) { this.tags.update((xs) => { xs.push(t); return xs }) }
       }`
    )
    expect(onPushBad.obligations.filter((o) => o.ruleId === "angular/onpush-inplace-mutation-bailout" && !o.safe).length).toBe(2)

    const onPushGood = await extract(
      "onpush-good.ts",
      `import { ChangeDetectionStrategy, Component, signal } from "@angular/core"
       @Component({ changeDetection: ChangeDetectionStrategy.OnPush, template: "" })
       class List {
         items = signal<string[]>([])
         addItem(x: string) { this.items.update((xs) => [...xs, x]) }
       }`
    )
    expect(onPushGood.obligations.some((o) => o.ruleId === "angular/onpush-inplace-mutation-bailout" && o.safe)).toBe(true)

    // 5. mergeMap state race vs switchMap / exhaustMap
    const raceBad = await extract(
      "race-bad.ts",
      `import { Component } from "@angular/core"
       import { mergeMap, Observable } from "rxjs"
       @Component({ template: "" })
       class Search {
         result = ""
         init(q$: Observable<Observable<string>>) { q$.pipe(mergeMap((q: Observable<string>) => q)).subscribe((r: string) => { this.result = r }) }
       }`
    )
    expect(raceBad.obligations.some((o) => o.ruleId === "angular/unbounded-mergemap-state-race" && !o.safe)).toBe(true)

    const raceGood = await extract(
      "race-good.ts",
      `import { Component } from "@angular/core"
       import { switchMap, exhaustMap, Observable } from "rxjs"
       @Component({ template: "" })
       class Search {
         result = ""
         search(q$: Observable<Observable<string>>) { q$.pipe(switchMap((q: Observable<string>) => q)).subscribe((r: string) => { this.result = r }) }
         save(s$: Observable<Observable<string>>) { s$.pipe(exhaustMap((p: Observable<string>) => p)).subscribe((r: string) => { this.result = r }) }
       }`
    )
    expect(raceGood.obligations.filter((o) => o.ruleId === "angular/unbounded-mergemap-state-race").every((o) => o.safe)).toBe(true)
    expect(raceGood.obligations.filter((o) => o.ruleId === "angular/unbounded-mergemap-state-race").length).toBe(2)
  })

  test("SignalsRxKernel passes static Dafny vacuity guard", () => {
    const source = readFileSync(KERNEL_PATH, "utf8")
    const vacuity = checkDafnyVacuity(source)
    expect(vacuity.vacuous).toBe(false)
    expect(vacuity.reasons).toEqual([])
    expect(vacuity.assertionCount).toBeGreaterThan(10)
  })

  test("constructor parameter properties preserve the injected observable through ngOnInit and teardown", async () => {
    const rule = "angular/subscription-lifecycle-leak"
    const input = readFileSync(EXAMPLE_BUG_PATH, "utf8")
    const renamed = input
      .replaceAll("feed$", "source")
      .replace("import type { Observable }", "import type { Observable as Events }")
      .replace("Observable<string>", "Events<string>")
    const closed = renamed
      .replace('latest = ""', 'latest = ""; private handle!: { unsubscribe(): void }; ngOnDestroy() { this.handle.unsubscribe() }')
      .replace("this.source.subscribe", "this.handle = this.source.subscribe")
    const opaque = renamed.replace('"rxjs"', '"unmodeled"')
    const res = await angularFrameworkPlugin.verify(
      makeCtx([
        { path: "examples/angular/LeakedSubscription.ts", code: input },
        { path: "renamed.ts", code: renamed },
        { path: "closed.ts", code: closed },
        { path: "opaque.ts", code: opaque },
      ])
    )
    const findings = res.findings.filter((f) => f.code === rule)
    for (const file of ["examples/angular/LeakedSubscription.ts", "renamed.ts"]) {
      const leak = findings.find((f) => f.location.startsWith(file))
      expect(leak).toMatchObject({ level: "model-checked", severity: "error" })
      expect(leak?.counterexample).toContain("remain active (subscription)")
    }
    expect(findings.find((f) => f.location.startsWith("opaque.ts"))?.severity).toBe("inconclusive")
    expect(findings.some((f) => f.location.startsWith("closed.ts"))).toBe(false)
    const proved = res.proved.filter((p) => p.ruleId === rule)
    expect(proved).toHaveLength(1)
    expect(proved[0]?.level).toBe("model-checked")
    expect(proved[0]?.property).toContain("closed.ts")
  })

  test("angular cycle exploration distinguishes repetition, convergence and a long Float64 increment", async () => {
    const source = readFileSync(resolve(REPO_ROOT, "examples/angular/OnPushSignalCycle.ts"), "utf8")
    const rule = "angular/effect-signal-cycle"
    const res = await angularFrameworkPlugin.verify({
      ...makeCtx([
        { path: "toggle.ts", code: source },
        { path: "stable.ts", code: source.replace("current === 0 ? 1 : 0", "current === 0 ? 1 : current") },
        { path: "increment.ts", code: source.replace("current === 0 ? 1 : 0", "current + 1") },
      ]),
      enabledRuleIds: new Set([rule]),
    })
    const cycle = res.findings.find((f) => f.location.startsWith("toggle.ts"))
    expect(cycle).toMatchObject({ code: rule, level: "model-checked", severity: "error" })
    expect(cycle?.counterexample).toMatch(/syncVersion 0 → 1.*syncVersion 1 → 0/)
    const limit = res.findings.find((f) => f.location.startsWith("increment.ts"))
    expect(limit).toMatchObject({ code: rule, level: "unverified", severity: "inconclusive" })
    expect(limit?.message).toContain("not settled within")
    expect(res.proved.filter((p) => p.ruleId === rule)).toHaveLength(1)
    expect(res.proved.find((p) => p.ruleId === rule)?.property).toContain("stable.ts")
  })

  test("eliminates real-world false positives while preserving true bugs", async () => {
    const fpSub = await extract(
      "fp-sub.ts",
      `import { Component, Injectable, inject } from "@angular/core"
       import { Router, NavigationEnd } from "@angular/router"
       import { Subject, filter, first, take, takeUntil } from "rxjs"
       @Injectable({ providedIn: "root" })
       class Breadcrumbs {
         private readonly _router = inject(Router)
         constructor() {
           this._router.events.pipe(filter((e) => e instanceof NavigationEnd)).subscribe(() => {})
         }
         open(dialogRef: any) {
           const destroyed = new Subject<void>()
           dialogRef.closed$.subscribe(() => { destroyed.next(); destroyed.complete() })
           destroyed.subscribe(() => {})
         }
       }
       @Component({ template: "" })
       class Widget {
         private readonly _destroy$ = new Subject<void>()
         readonly showing$ = this.source$.pipe(takeUntil(this._destroy$))
         constructor(private readonly source$: any, private readonly _focusMonitor: any, private readonly _el: any, private readonly _keyManager: any) {}
         ngOnInit() {
           this.showing$.subscribe(() => {})
           this.source$.pipe(take(1)).subscribe(() => {})
           this.source$.pipe(first()).subscribe(() => {})
           this._focusMonitor.monitor(this._el, true).subscribe(() => {})
           this._keyManager.change.subscribe(() => {})
         }
         ngOnDestroy() {
           this._destroy$.next()
           this._destroy$.complete()
           this._focusMonitor.stopMonitoring(this._el)
           this._keyManager?.destroy()
         }
       }`
    )
    expect(fpSub.obligations.filter((o) => o.ruleId === "angular/subscription-lifecycle-leak").some((o) => !o.safe)).toBe(true)

    const trueSub = await extract(
      "true-sub.ts",
      `import { Component } from "@angular/core"
       @Component({ template: "" })
       class SelectLike {
         constructor(private readonly _popover: any) {
           this._popover?.closed.subscribe(() => {})
         }
       }`
    )
    expect(trueSub.obligations.filter((o) => o.ruleId === "angular/subscription-lifecycle-leak" && !o.safe).length).toBe(1)

    const fpComputed = await extract(
      "fp-computed.ts",
      `import { Component, computed, signal } from "@angular/core"
       @Component({ template: "" })
       class Cal {
         protected readonly _dateAdapter = injectDateAdapter()
         readonly focused = signal(new Date())
         readonly months = computed(() => Array.from({ length: 12 }, (_, month) => this._dateAdapter.set(this.focused(), { month, day: 1 })))
         readonly map = new Map<string, number>()
         readonly cached = computed(() => { this.map.set("k", 1); return this.focused() })
       }
       declare function injectDateAdapter(): any`
    )
    expect(fpComputed.obligations.filter((o) => o.ruleId === "angular/computed-impure-write" && !o.safe)).toHaveLength(2)

    const trueComputed = await extract(
      "true-computed.ts",
      `import { Component, computed, model, untracked } from "@angular/core"
       @Component({ template: "" })
       class Pager {
         readonly currentPage = model.required<number>()
         readonly pages = computed(() => {
           untracked(() => this.currentPage.set(1))
           return [1]
         })
       }`
    )
    expect(trueComputed.obligations.filter((o) => o.ruleId === "angular/computed-impure-write" && !o.safe).length).toBe(1)

    const fpEffect = await extract(
      "fp-effect.ts",
      `import { Component, effect, signal } from "@angular/core"
       @Component({ template: "" })
       class Form {
         private readonly _initialized = signal(false)
         private readonly _pendingFocus = signal<{ name: string } | null>(null)
         private readonly _copied = signal(false)
         constructor() {
           effect(() => {
             if (this._initialized()) { return }
             this._initialized.set(true)
           })
           effect(() => {
             const pendingFocus = this._pendingFocus()
             if (!pendingFocus || pendingFocus.name !== "a") {
               if (true) { this._pendingFocus.set(null) }
               return
             }
             this._pendingFocus.set(null)
           })
           effect(() => {
             if (!this._copied()) return;
             const cur = this._copied();
             this._copied.set(cur);
           })
         }
       }`
    )
    expect(fpEffect.obligations.filter((o) => o.ruleId === "angular/effect-signal-cycle" && !o.safe)).toEqual([])

    const exampleCycle = readFileSync(resolve(REPO_ROOT, "examples/angular/OnPushSignalCycle.ts"), "utf8")
    const cycleRes = await extract("examples/angular/OnPushSignalCycle.ts", exampleCycle)
    expect(cycleRes.obligations.some((o) => o.ruleId === "angular/computed-impure-write" && !o.safe)).toBe(true)
    expect(cycleRes.obligations.some((o) => o.ruleId === "angular/effect-signal-cycle" && !o.safe)).toBe(true)
    expect(cycleRes.obligations.some((o) => o.ruleId === "angular/onpush-inplace-mutation-bailout" && !o.safe)).toBe(true)
  })

  const nativeBayleaf = findBayleafBinary()
  const describeNative = nativeBayleaf !== undefined ? describe : describe.skip

  describeNative("native Bayleaf verification", () => {
    test("SignalsRxKernel verifies with 0 errors in native Bayleaf", async () => {
      const source = readFileSync(KERNEL_PATH, "utf8")
      const res = await proveDafnyWithBayleaf(source, {
        fileName: "angular_SignalsRxKernel.dfy",
        ruleId: "screenproof/framework-spec/angular/SignalsRxKernel",
        backend: "native",
        bayleafPath: nativeBayleaf,
        timeoutMs: 30_000,
      })
      expect(res.status).toBe("verified")
      expect(res.backendUsed).toBe("native")
      expect(res.assertionCount).toBeGreaterThan(10)
      expect(res.receipt).toBeDefined()
    }, 45_000)

    test("SignalsRxKernel refutes DestroyRef leak and SwitchMap stale-completion mutants", async () => {
      const source = readFileSync(KERNEL_PATH, "utf8")
      const destroyMut = source.replace("var unmanaged := s.activeSubs - s.managedSubs;", "var unmanaged := s.activeSubs;")
      expect(destroyMut).not.toBe(source)
      const badDestroy = await proveDafnyWithBayleaf(destroyMut, {
        fileName: "angular_destroy_mutant.dfy",
        ruleId: "screenproof/framework-spec/angular/SignalsRxKernel/destroy-mutant",
        backend: "native",
        bayleafPath: nativeBayleaf,
        timeoutMs: 30_000,
      })
      expect(badDestroy.status).toBe("sat")

      const switchMut = source.replace("if reqId !in s.inFlight then s", "if false then s")
      expect(switchMut).not.toBe(source)
      const badSwitch = await proveDafnyWithBayleaf(switchMut, {
        fileName: "angular_switch_mutant.dfy",
        ruleId: "screenproof/framework-spec/angular/SignalsRxKernel/switch-mutant",
        backend: "native",
        bayleafPath: nativeBayleaf,
        timeoutMs: 30_000,
      })
      expect(badSwitch.status).toBe("sat")
    }, 60_000)

    test("batched plugin verify proves safe rules and refutes all 5 buggy rules in native Bayleaf", async () => {
      const code = `
import { ChangeDetectionStrategy, Component, Input, computed, effect, signal } from "@angular/core"
import { takeUntilDestroyed } from "@angular/core/rxjs-interop"
import { mergeMap, switchMap, Observable } from "rxjs"
@Component({ changeDetection: ChangeDetectionStrategy.OnPush, template: "" })
class Mixed {
  @Input() items: string[] = []
  safeList = signal<string[]>([])
  count = signal(0)
  result = ""
  badComputed = computed(() => { this.count.set(1); return this.count() })
  goodComputed = computed(() => this.count() * 2)
  constructor(s$: Observable<Observable<string>>) {
    s$.subscribe(() => {})
    s$.pipe(takeUntilDestroyed()).subscribe(() => {})

    s$.pipe(mergeMap((q: Observable<string>) => q), takeUntilDestroyed()).subscribe((r: string) => { this.result = r })
    s$.pipe(switchMap((q: Observable<string>) => q), takeUntilDestroyed()).subscribe((r: string) => { this.result = r })
  }
  ngOnInit() { effect(() => { this.count.set(this.count() === 0 ? 1 : 0) }) }
  mutateBad(x: string) { this.items.push(x) }
  updateGood(x: string) { this.safeList.update((xs) => [...xs, x]) }
}
`
      const out = await angularFrameworkPlugin.verify(makeCtx([{ path: "src/mixed.component.ts", code }], "native"))
      expect(out.findings.map((f) => f.code).sort()).toEqual([
        "angular/computed-impure-write",
        "angular/effect-signal-cycle",
        "angular/onpush-inplace-mutation-bailout",
        "angular/subscription-lifecycle-leak",
        "angular/unbounded-mergemap-state-race",
      ])
      expect(out.findings.every((f) => f.level === "smt-proved" || f.level === "model-checked")).toBe(true)
      expect(out.proved.every((p) => p.ruleId !== undefined && (p.level === "smt-proved" || p.level === "model-checked"))).toBe(true)
      expect(out.proved.some((p) => p.ruleId === "angular/onpush-inplace-mutation-bailout" && p.level === "model-checked")).toBe(true)
    }, 60_000)

    test("concatMap flatten obligation is proved and never refuted", async () => {
      const report = await verifyAngularBatchWithBayleaf(
        [
          {
            ruleId: "angular/unbounded-mergemap-state-race",
            kind: "flatten",
            file: "src/ordered.component.ts",
            line: 10,
            symbol: "concatMap",
            flattenOp: "ConcatMap",
            safe: true,
            detail: "concatMap() preserves FIFO order across inner observables.",
          },
        ],
        { backend: "native", cache: createVcCache() }
      )
      expect(report.verified).toHaveLength(1)
      expect(report.verified[0]?.outcome).toBe("proved")
      expect(report.verified[0]?.verified).toBe(true)
      expect(report.verified[0]?.proofLevel).toBe("smt-proved")
    }, 60_000)
  })

  test("batched plugin verify runs under WASM backend", async () => {
    const code = `
import { Component, computed, signal } from "@angular/core"
import { Observable } from "rxjs"
@Component({ template: "" })
class Counter {
  count = signal(0)
  doubled = computed(() => this.count() * 2)
  bad = computed(() => { this.count.set(1); return this.count() })
  constructor(s$: Observable<number>) { s$.subscribe(() => {}) }
}
`
    const out = await angularFrameworkPlugin.verify(makeCtx([{ path: "src/counter.component.ts", code }], "wasm"))
    expect(out.findings.map((f) => f.code).sort()).toEqual(["angular/computed-impure-write", "angular/subscription-lifecycle-leak"])
    expect(out.proved.some((p) => p.ruleId === "angular/computed-impure-write" && p.level === "model-checked")).toBe(true)
    expect(out.findings.every((f) => f.level === "smt-proved" || f.level === "model-checked")).toBe(true)
  }, 60_000)

  test("models RxJS take/first completion semantics soundly without false positives or false proofs", async () => {
    const code = `
import { Component, DestroyRef } from "@angular/core"
import { takeUntilDestroyed } from "@angular/core/rxjs-interop"
import { BehaviorSubject, Observable, ReplaySubject, Subject, first, interval, of, switchMap, take } from "rxjs"

@Component({ template: "" })
class TakeSemantics {
  constructor(private readonly store: { playlistId$: Observable<string> }, private readonly destroyRef: DestroyRef) {}

  syncOf() { of(1, 2).pipe(take(1)).subscribe(() => {}) }
  zeroExternal() { this.store.playlistId$.pipe(take(0)).subscribe(() => {}) }
  negSubject() { const s$ = new Subject<number>(); s$.pipe(take(-1)).subscribe(() => {}) }
  behaviorOne() { const b$ = new BehaviorSubject(1); b$.pipe(take(1)).subscribe(() => {}) }
  behaviorFirst() { const b$ = new BehaviorSubject(1); b$.pipe(first()).subscribe(() => {}) }
  externalTakeWithDestroy() { this.store.playlistId$.pipe(take(1), takeUntilDestroyed(this.destroyRef)).subscribe(() => {}) }

  behaviorTwo() { const b$ = new BehaviorSubject(1); b$.pipe(take(2)).subscribe(() => {}) }
  replayOne() { const r$ = new ReplaySubject<number>(1); r$.pipe(take(1)).subscribe(() => {}) }
  subjectOne() { const s$ = new Subject<number>(); s$.pipe(take(1)).subscribe(() => {}) }
  subjectFirst() { const s$ = new Subject<number>(); s$.pipe(first()).subscribe(() => {}) }
  intervalOne() { interval(100).pipe(take(1)).subscribe(() => {}) }
  subjectInfinity() { const s$ = new Subject<number>(); s$.pipe(take(Infinity)).subscribe(() => {}) }
  behaviorInfinity() { const b$ = new BehaviorSubject(1); b$.pipe(take(Infinity)).subscribe(() => {}) }
  flattenedBehavior() { const b$ = new BehaviorSubject(1); b$.pipe(switchMap(() => of(2)), take(1)).subscribe(() => {}) }

  dynamicCount(n: number) { const s$ = new Subject<number>(); s$.pipe(take(n)).subscribe(() => {}) }
  nanCount() { const s$ = new Subject<number>(); s$.pipe(take(NaN)).subscribe(() => {}) }
  firstPredicate() { const b$ = new BehaviorSubject(1); b$.pipe(first((x: number) => x > 0)).subscribe(() => {}) }
  externalTakeOne() { this.store.playlistId$.pipe(take(1)).subscribe(() => {}) }
  shadowedTake() {
    const take = (_n: number) => (s: Observable<number>) => s
    const s$ = new Subject<number>()
    s$.pipe(take(1)).subscribe(() => {})
  }
}
`
    const out = await angularFrameworkPlugin.verify(makeCtx([{ path: "src/take.component.ts", code }], "wasm"))
    const lineOf = (needle: string) => code.split("\n").findIndex((l) => l.includes(needle)) + 1
    const byMethod = (needle: string) => {
      const line = lineOf(needle)
      const findings = out.findings.filter((f) => f.code === "angular/subscription-lifecycle-leak" && f.location.endsWith(`:${line}`))
      const proved = out.proved.filter((p) => p.ruleId === "angular/subscription-lifecycle-leak" && p.property.includes(`:${line} `))
      return { findings, proved }
    }
    for (const m of ["syncOf()", "zeroExternal()", "negSubject()", "behaviorOne()", "behaviorFirst()", "externalTakeWithDestroy()"]) {
      const r = byMethod(m)
      expect(r.findings, m).toEqual([])
      expect(r.proved.length, m).toBeGreaterThan(0)
    }
    for (const m of ["behaviorTwo()", "replayOne()", "subjectOne()", "subjectFirst()", "intervalOne()", "subjectInfinity()", "behaviorInfinity()", "flattenedBehavior()"]) {
      const r = byMethod(m)
      expect(
        r.findings.map((f) => f.severity),
        m
      ).toEqual(["error"])
      expect(r.proved, m).toEqual([])
    }
    for (const m of ["dynamicCount(", "nanCount()", "firstPredicate()", "externalTakeOne()", "shadowedTake()"]) {
      const r = byMethod(m)
      expect(r.proved, m).toEqual([])
      expect(
        r.findings.map((f) => f.severity),
        m
      ).toEqual(["inconclusive"])
    }
  }, 60_000)
})
