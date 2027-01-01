// Unit and Bayleaf proof tests for the Angular framework plugin (Signals, OnPush, and RxJS).
import { afterAll, beforeAll, describe, expect, test } from "bun:test"
import { readFileSync } from "node:fs"
import { resolve } from "node:path"
import ts from "typescript"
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

const extract = (path: string, code: string) => extractAngularObligationsFromAst(ts, parseSourceFile(ts, path, code), path)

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

  test("fast cue rejects non-Angular code in <1ms and matches @angular imports", () => {
    const nonAngularCtx = makeCtx([{ path: "src/App.tsx", code: `import React from "react"; export const App = () => <div />` }])
    const start = performance.now()
    const nonAngular = angularFrameworkPlugin.cue(nonAngularCtx)
    const elapsed = performance.now() - start
    expect(nonAngular).toBe(false)
    expect(elapsed).toBeLessThan(1)
    expect(angularFrameworkPlugin.cue(makeCtx([{ path: "src/app.component.ts", code: `import { Component } from "@angular/core"` }]))).toBe(true)
    expect(angularFrameworkPlugin.cue(makeCtx([{ path: "src/http.ts", code: `import { HttpClient } from "@angular/common/http"` }]))).toBe(true)
  })

  test("extracts positive and negative cases for all 5 Angular rules", () => {
    // 1. Subscription leak vs safe cleanup
    const subBad = extract(
      "sub-bad.ts",
      `import { Component } from "@angular/core"
       @Component({ template: "" })
       class Feed {
         constructor(s$: any) { s$.subscribe(() => {}) }
       }`
    )
    expect(subBad.obligations.some((o) => o.ruleId === "angular/subscription-lifecycle-leak" && !o.safe && o.counterexample !== undefined)).toBe(true)

    const subGood = extract(
      "sub-good.ts",
      `import { Component, DestroyRef, inject } from "@angular/core"
       import { takeUntilDestroyed } from "@angular/core/rxjs-interop"
       @Component({ template: "" })
       class Feed {
         constructor(s$: any) {
           s$.pipe(takeUntilDestroyed()).subscribe(() => {})
           s$.pipe(takeUntil(this.destroy$)).subscribe(() => {})
         }
         ngOnDestroy() { this.manual.unsubscribe() }
         init(x$: any) { this.manual = x$.subscribe(() => {}) }
       }`
    )
    expect(subGood.obligations.filter((o) => o.ruleId === "angular/subscription-lifecycle-leak").every((o) => o.safe)).toBe(true)
    expect(subGood.obligations.filter((o) => o.ruleId === "angular/subscription-lifecycle-leak").length).toBe(3)

    // 2. computed() impure write vs pure read
    const compBad = extract(
      "comp-bad.ts",
      `import { computed, signal } from "@angular/core"
       const a = signal(0)
       const b = signal(0)
       const bad = computed(() => { b.set(a() + 1); return a() })`
    )
    expect(compBad.obligations.some((o) => o.ruleId === "angular/computed-impure-write" && !o.safe)).toBe(true)

    const compGood = extract(
      "comp-good.ts",
      `import { computed, signal } from "@angular/core"
       const a = signal(0)
       const ok = computed(() => a() * 2)`
    )
    expect(compGood.obligations.some((o) => o.ruleId === "angular/computed-impure-write" && o.safe)).toBe(true)

    // 3. effect() signal cycle vs untracked / guarded
    const effBad = extract(
      "eff-bad.ts",
      `import { effect, signal } from "@angular/core"
       const count = signal(0)
       effect(() => { count.set(count() + 1) })`
    )
    expect(effBad.obligations.some((o) => o.ruleId === "angular/effect-signal-cycle" && !o.safe)).toBe(true)

    const effScc = extract(
      "eff-scc.ts",
      `import { effect, signal } from "@angular/core"
       const a = signal(0); const b = signal(0)
       effect(() => { b.set(a() + 1) })
       effect(() => { a.set(b() + 1) })`
    )
    expect(effScc.obligations.filter((o) => o.ruleId === "angular/effect-signal-cycle" && !o.safe).length).toBe(2)

    const effGood = extract(
      "eff-good.ts",
      `import { effect, signal, untracked } from "@angular/core"
       const count = signal(0)
       effect(() => { if (count() < 5) { count.update((v) => v + 1) } })
       effect(() => { const cur = count(); untracked(() => count.set(cur)) })`
    )
    expect(effGood.obligations.filter((o) => o.ruleId === "angular/effect-signal-cycle").every((o) => o.safe)).toBe(true)

    // 4. OnPush in-place mutation vs new reference
    const onPushBad = extract(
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

    const onPushGood = extract(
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
    const raceBad = extract(
      "race-bad.ts",
      `import { Component } from "@angular/core"
       import { mergeMap } from "rxjs"
       @Component({ template: "" })
       class Search {
         result = ""
         init(q$: any, api: any) { q$.pipe(mergeMap((q) => api(q))).subscribe((r: string) => { this.result = r }) }
       }`
    )
    expect(raceBad.obligations.some((o) => o.ruleId === "angular/unbounded-mergemap-state-race" && !o.safe)).toBe(true)

    const raceGood = extract(
      "race-good.ts",
      `import { Component } from "@angular/core"
       import { switchMap, exhaustMap } from "rxjs"
       @Component({ template: "" })
       class Search {
         result = ""
         search(q$: any, api: any) { q$.pipe(switchMap((q) => api(q))).subscribe((r: string) => { this.result = r }) }
         save(s$: any, api: any) { s$.pipe(exhaustMap((p) => api(p))).subscribe((r: string) => { this.result = r }) }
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

  test("examples/angular/LeakedSubscription.ts is flagged", async () => {
    const code = readFileSync(EXAMPLE_BUG_PATH, "utf8")
    const res = await angularFrameworkPlugin.verify(makeCtx([{ path: "examples/angular/LeakedSubscription.ts", code }]))
    expect(res.findings.some((f) => f.code === "angular/subscription-lifecycle-leak")).toBe(true)
  }, 60_000)

  test("eliminates real-world false positives while preserving true bugs", () => {
    const fpSub = extract(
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
    expect(fpSub.obligations.filter((o) => o.ruleId === "angular/subscription-lifecycle-leak" && !o.safe)).toEqual([])

    const trueSub = extract(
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

    const fpComputed = extract(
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
    expect(fpComputed.obligations.filter((o) => o.ruleId === "angular/computed-impure-write" && !o.safe)).toEqual([])

    const trueComputed = extract(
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

    const fpEffect = extract(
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
           effect((onCleanup) => {
             if (!this._copied()) return
             const t = setTimeout(() => this._copied.set(false), 2000)
             onCleanup(() => clearTimeout(t))
           })
         }
       }`
    )
    expect(fpEffect.obligations.filter((o) => o.ruleId === "angular/effect-signal-cycle" && !o.safe)).toEqual([])

    const exampleCycle = readFileSync(resolve(REPO_ROOT, "examples/angular/OnPushSignalCycle.ts"), "utf8")
    const cycleRes = extract("examples/angular/OnPushSignalCycle.ts", exampleCycle)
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
import { mergeMap, switchMap } from "rxjs"
@Component({ changeDetection: ChangeDetectionStrategy.OnPush, template: "" })
class Mixed {
  @Input() items: string[] = []
  safeList = signal<string[]>([])
  count = signal(0)
  result = ""
  badComputed = computed(() => { this.count.set(1); return this.count() })
  goodComputed = computed(() => this.count() * 2)
  constructor(s$: any, api: any) {
    s$.subscribe(() => {})
    s$.pipe(takeUntilDestroyed()).subscribe(() => {})
    effect(() => { this.count.set(this.count() + 1) })
    s$.pipe(mergeMap((q: any) => api(q)), takeUntilDestroyed()).subscribe((r: string) => { this.result = r })
    s$.pipe(switchMap((q: any) => api(q)), takeUntilDestroyed()).subscribe((r: string) => { this.result = r })
  }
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
      expect(out.findings.every((f) => f.level === "smt-proved")).toBe(true)
      expect(out.proved.every((p) => p.level === "smt-proved")).toBe(true)
      expect(out.proved.some((p) => p.subject === "angular/onpush-inplace-mutation-bailout" && p.level === "smt-proved")).toBe(true)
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
            strategy: "concatMap",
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
@Component({ template: "" })
class Counter {
  count = signal(0)
  doubled = computed(() => this.count() * 2)
  bad = computed(() => { this.count.set(1); return this.count() })
  constructor(s$: any) { s$.subscribe(() => {}) }
}
`
    const out = await angularFrameworkPlugin.verify(makeCtx([{ path: "src/counter.component.ts", code }], "wasm"))
    expect(out.findings.map((f) => f.code).sort()).toEqual(["angular/computed-impure-write", "angular/subscription-lifecycle-leak"])
    expect(out.proved.some((p) => p.subject === "angular/computed-impure-write" && p.level === "smt-proved")).toBe(true)
    expect(out.findings.every((f) => f.level === "smt-proved")).toBe(true)
  }, 60_000)
})
