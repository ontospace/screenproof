// Unit, extractor, native Bayleaf, and WASM 0.6.1 tests for the SolidJS framework plugin.
import { describe, expect, test } from "bun:test"
import { readFileSync } from "node:fs"
import { resolve } from "node:path"
import * as ts from "../src/lang/ts"
import { getFrameworkPlugin, runFrameworkPlugins, solidFrameworkPlugin } from "../src/frameworks/index"
import { buildSolidBatchModule, verifySolidObligationsWithBayleaf } from "../src/frameworks/solid/compose"
import { extractSolidFromSourceFile } from "../src/frameworks/solid/extract"
import { parseSourceFile } from "../src/verify/ast-utils"
import { findBayleafBinary, proveDafnyWithBayleaf } from "../src/verify/bayleaf"
import { checkDafnyVacuity } from "../src/verify/vacuity"

const REPO_ROOT = resolve(import.meta.dir, "..")
const KERNEL_PATH = resolve(REPO_ROOT, "specs/frameworks/solid/SignalsKernel.dfy")
const EXAMPLE_BUG_PATH = resolve(REPO_ROOT, "examples/solid/SignalDestructure.tsx")

const extract = async (file: string, code: string) => await extractSolidFromSourceFile(ts, file, await parseSourceFile(ts, file, code))

const nativeBayleaf = findBayleafBinary()
const describeNative = nativeBayleaf !== undefined ? describe : describe.skip

describe("SolidJS framework plugin", () => {
  test("kernel passes vacuity guard", () => {
    const source = readFileSync(KERNEL_PATH, "utf8")
    const vac = checkDafnyVacuity(source)
    expect(vac.vacuous).toBe(false)
    expect(vac.reasons).toEqual([])
    expect(vac.assertionCount).toBeGreaterThan(10)
  })

  test("plugin metadata registers all 5 rules and kernel spec", () => {
    expect(solidFrameworkPlugin.id).toBe("solid")
    expect(solidFrameworkPlugin.phase).toBe("extract")
    expect(solidFrameworkPlugin.packages).toEqual(["solid-js"])
    expect(solidFrameworkPlugin.kernels).toEqual([{ id: "solid/SignalsKernel", moduleName: "SolidSignalsKernel", specPath: "specs/frameworks/solid/SignalsKernel.dfy" }])
    expect(solidFrameworkPlugin.rules.map((r) => ("id" in r ? r.id : r[0]))).toEqual([
      "solid/props-destructure-reactivity-loss",
      "solid/effect-signal-cycle",
      "solid/memo-impure-write",
      "solid/async-owner-loss",
      "solid/effect-missing-cleanup",
    ])
  })

  test("cue returns false quickly when no file imports solid-js or @solidjs/", async () => {
    const files = Array.from({ length: 40 }, (_, i) => ({
      path: `src/comp${i}.tsx`,
      code: `import { useState } from "react"\nexport const C${i} = () => { const [x] = useState(0); return <div>{x}</div> }`,
    }))
    const start = performance.now()
    const hit = await solidFrameworkPlugin.cue({ codeFiles: files, tsxFiles: files, allProjectPaths: files.map((f) => f.path) })
    const elapsed = performance.now() - start
    expect(hit).toBe(false)
    expect(elapsed).toBeLessThan(10)

    expect(
      await solidFrameworkPlugin.cue({
        codeFiles: [{ path: "src/Nav.tsx", code: `import { A } from "@solidjs/router"\nexport const Nav = () => <A href="/">Home</A>` }],
        tsxFiles: [],
        allProjectPaths: ["src/Nav.tsx"],
      })
    ).toBe(true)
  })

  test("Rule 1: props destructure & top-level signal read (example bug + safe component)", async () => {
    const exampleSrc = readFileSync(EXAMPLE_BUG_PATH, "utf8")
    const bad = await extract("examples/solid/SignalDestructure.tsx", exampleSrc)
    const badObs = bad.obligations.filter((o) => o.ruleId === "solid/props-destructure-reactivity-loss")
    expect(badObs.some((o) => !o.ok && o.detailKind === "destructured-param")).toBe(true)
    expect(badObs.some((o) => !o.ok && o.detailKind === "top-level-signal")).toBe(true)

    const safe = await extract(
      "src/Good.tsx",
      `import { createSignal } from "solid-js"
export const GoodCard = (props: { label: string }) => {
  const [count, setCount] = createSignal(0)
  return <button onClick={() => setCount((n) => n + 1)}>{props.label}: {count()}</button>
}`
    )
    const safeObs = safe.obligations.filter((o) => o.ruleId === "solid/props-destructure-reactivity-loss")
    expect(safeObs.length).toBe(1)
    expect(safeObs[0]!.ok).toBe(true)

    const helpers = await extract(
      "src/SplitMerge.tsx",
      `import { createSignal, mergeProps, splitProps } from "solid-js"
export const helperFn = ({ a }: { a: number }) => a + 1
export const SplitCard = (rawProps: { label: string; class?: string }) => {
  const props = mergeProps({ class: "card" }, rawProps)
  const [local, rest] = splitProps(props, ["label"])
  const [count] = createSignal(0)
  const readLater = () => count()
  return <div {...rest}>{local.label}:{readLater()}</div>
}`
    )
    expect(helpers.obligations.filter((o) => o.ruleId === "solid/props-destructure-reactivity-loss" && !o.ok)).toEqual([])

    const spreadSafe = await extract(
      "src/SpreadSafe.tsx",
      `import { createMemo } from "solid-js"
export const SpreadCard = (props: { disabled?: boolean }) => {
  const dataset = createMemo(() => ({ "data-disabled": props.disabled ? "" : undefined }))
  return <div {...dataset()} />
}`
    )
    const spreadSafeObs = spreadSafe.obligations.filter((o) => o.ruleId === "solid/props-destructure-reactivity-loss")
    expect(spreadSafeObs.length).toBe(1)
    expect(spreadSafeObs[0]!.ok).toBe(true)

    const spreadBad = await extract(
      "src/SpreadBad.tsx",
      `import { createMemo } from "solid-js"
export const SpreadCardBad = (props: { disabled?: boolean }) => {
  const dataset = createMemo(() => ({ "data-disabled": props.disabled ? "" : undefined }))
  const snap = dataset()
  return <div {...snap} />
}`
    )
    expect(spreadBad.obligations.some((o) => o.ruleId === "solid/props-destructure-reactivity-loss" && !o.ok && o.detailKind === "top-level-signal")).toBe(true)

    const stateMachine = await extract(
      "src/StateMachine.tsx",
      `import { createSignal } from "solid-js"
const states = {
  Reading(props: { title: string }, next: { Editing: (p: { title: string }) => void }) {
    const { title } = props
    const [ok] = createSignal(true)
    return <div onClick={() => next.Editing(props)}>{ok() ? title : ""}</div>
  }
}`
    )
    expect(stateMachine.obligations.filter((o) => o.ruleId === "solid/props-destructure-reactivity-loss")).toEqual([])

    const componentBad = await extract(
      "src/RealCompBad.tsx",
      `import { createSignal } from "solid-js"
export const View = ({ label }: { label: string }) => {
  const [n] = createSignal(0)
  return <div>{label}:{n()}</div>
}`
    )
    expect(componentBad.obligations.some((o) => o.ruleId === "solid/props-destructure-reactivity-loss" && !o.ok && o.detailKind === "destructured-param")).toBe(true)
  })

  test("Rule 2: createEffect direct cycle, 2-node SCC cycle, and guarded/untracked safe cases", async () => {
    const direct = await extract(
      "src/Direct.ts",
      `import { createEffect, createSignal } from "solid-js"
const [count, setCount] = createSignal(0)
createEffect(() => { setCount(count() + 1) })`
    )
    expect(direct.obligations.some((o) => o.ruleId === "solid/effect-signal-cycle" && !o.ok && o.detailKind === "direct-cycle")).toBe(true)

    const scc = await extract(
      "src/Scc.ts",
      `import { createEffect, createSignal } from "solid-js"
const [a, setA] = createSignal(0)
const [b, setB] = createSignal(0)
createEffect(() => { setB(a() + 1) })
createEffect(() => { setA(b() + 1) })`
    )
    expect(scc.obligations.some((o) => o.ruleId === "solid/effect-signal-cycle" && !o.ok && o.detailKind === "two-node-cycle")).toBe(true)

    const safe = await extract(
      "src/SafeCycle.ts",
      `import { createEffect, createSignal, untrack } from "solid-js"
const [count, setCount] = createSignal(0)
createEffect(() => { const prev = untrack(() => count()); setCount(prev + 1) })
createEffect(() => { if (count() < 10) setCount(count() + 1) })`
    )
    const safeObs = safe.obligations.filter((o) => o.ruleId === "solid/effect-signal-cycle")
    expect(safeObs.length).toBeGreaterThanOrEqual(2)
    expect(safeObs.every((o) => o.ok)).toBe(true)
  })

  test("Rule 3: createMemo impure write vs pure derivation", async () => {
    const bad = await extract(
      "src/BadMemo.ts",
      `import { createMemo, createSignal } from "solid-js"
const [a, setA] = createSignal(1)
const [b, setB] = createSignal(0)
const doubled = createMemo(() => { setB(a() * 2); return a() * 2 })`
    )
    expect(bad.obligations.some((o) => o.ruleId === "solid/memo-impure-write" && !o.ok && o.detail.includes('reactive state "b"'))).toBe(true)

    const safe = await extract(
      "src/GoodMemo.ts",
      `import { createMemo, createSignal } from "solid-js"
const [a] = createSignal(1)
const doubled = createMemo(() => a() * 2)`
    )
    expect(safe.obligations.some((o) => o.ruleId === "solid/memo-impure-write" && o.ok)).toBe(true)
  })

  test("Rule 4: async Owner loss after await vs safe pre-await access", async () => {
    const bad = await extract(
      "src/BadAsync.ts",
      `import { createEffect, createSignal, onCleanup } from "solid-js"
const [id] = createSignal(1)
createEffect(async () => {
  await fetch("/api")
  const latest = id()
  onCleanup(() => console.log(latest))
})`
    )
    const badObs = bad.obligations.filter((o) => o.ruleId === "solid/async-owner-loss")
    expect(badObs.some((o) => !o.ok && o.detailKind === "async-read")).toBe(true)

    const safe = await extract(
      "src/GoodAsync.ts",
      `import { createEffect, createSignal, onCleanup } from "solid-js"
const [id] = createSignal(1)
createEffect(async () => {
  const current = id()
  const ctrl = new AbortController()
  onCleanup(() => ctrl.abort())
  await fetch("/api/" + current, { signal: ctrl.signal })
})`
    )
    const safeObs = safe.obligations.filter((o) => o.ruleId === "solid/async-owner-loss")
    expect(safeObs.length).toBe(1)
    expect(safeObs[0]!.ok).toBe(true)
  })

  test("Rule 5: missing onCleanup for timer, listener, and subscription vs paired teardown", async () => {
    const bad = await extract(
      "src/BadCleanup.ts",
      `import { createEffect } from "solid-js"
import { Subject } from "rxjs";
const stream = new Subject()
createEffect(() => {
  setInterval(() => {}, 1000)
  window.addEventListener("resize", () => {})
  stream.subscribe(() => {})
})`
    )
    const badObs = bad.obligations.filter((o) => o.ruleId === "solid/effect-missing-cleanup")
    expect(badObs.length).toBe(1)
    expect(badObs[0]!.ok).toBe(false)

    const safe = await extract(
      "src/GoodCleanup.ts",
      `import { createEffect, onCleanup } from "solid-js"
createEffect(() => {
  const id = setInterval(() => {}, 1000)
  onCleanup(() => clearInterval(id))
})`
    )
    const safeObs = safe.obligations.filter((o) => o.ruleId === "solid/effect-missing-cleanup")
    expect(safeObs.length).toBe(1)
    expect(safeObs[0]!.ok).toBe(true)
  })

  describeNative("native Bayleaf proofs and mutant refutation", () => {
    test("SolidSignalsKernel verifies with 0 errors and refutes mutant", async () => {
      const source = readFileSync(KERNEL_PATH, "utf8")
      const ok = await proveDafnyWithBayleaf(source, {
        fileName: "SignalsKernel.dfy",
        ruleId: "screenproof/framework-spec/solid/SignalsKernel",
        backend: "native",
        bayleafPath: nativeBayleaf,
        timeoutMs: 30_000,
      })
      expect(ok.status).toBe("verified")
      expect(ok.backendUsed).toBe("native")
      expect(ok.assertionCount).toBeGreaterThan(0)

      const mutated = source.replace("case DestructuredParam => false", "case DestructuredParam => true")
      expect(mutated).not.toBe(source)
      const bad = await proveDafnyWithBayleaf(mutated, {
        fileName: "SignalsKernel_mutant.dfy",
        ruleId: "screenproof/framework-spec/solid/SignalsKernel/mutant",
        backend: "native",
        bayleafPath: nativeBayleaf,
        timeoutMs: 30_000,
      })
      expect(bad.status).toBe("sat")

      const ownerMut = source.replace("var selfRan := if t.disposed then 0 else t.cleanups;", "var selfRan := 0;")
      expect(ownerMut).not.toBe(source)
      const ownerBad = await proveDafnyWithBayleaf(ownerMut, {
        fileName: "SignalsKernel_owner_mutant.dfy",
        ruleId: "screenproof/framework-spec/solid/SignalsKernel/owner-mutant",
        backend: "native",
        bayleafPath: nativeBayleaf,
        timeoutMs: 30_000,
      })
      expect(ownerBad.status).toBe("sat")

      const untrackMut = source.replace("edges - {DepEdge(u, v, true)} + {DepEdge(u, v, false)}", "edges + {DepEdge(u, v, false)}")
      expect(untrackMut).not.toBe(source)
      const untrackBad = await proveDafnyWithBayleaf(untrackMut, {
        fileName: "SignalsKernel_untrack_mutant.dfy",
        ruleId: "screenproof/framework-spec/solid/SignalsKernel/untrack-mutant",
        backend: "native",
        bayleafPath: nativeBayleaf,
        timeoutMs: 30_000,
      })
      expect(untrackBad.status).toBe("sat")
    }, 60_000)

    test("built-in plugin checks all 5 rules with native Bayleaf and reactive state exploration", async () => {
      expect(getFrameworkPlugin("solid")).toBe(solidFrameworkPlugin)
      const files = [
        { path: "examples/solid/SignalDestructure.tsx", code: readFileSync(EXAMPLE_BUG_PATH, "utf8") },
        {
          path: "src/AllViolations.ts",
          code: `import { createEffect, createMemo, createSignal, onCleanup } from "solid-js"
const [count, setCount] = createSignal(0)
createEffect(() => { setCount(count() === 0 ? 1 : 0) })
createMemo(() => { setCount(1); return count() })
createEffect(async () => { await Promise.resolve(); count(); onCleanup(() => {}) })
createEffect(() => { setInterval(() => {}, 100) })`,
        },
        {
          path: "src/Clean.tsx",
          code: `import { createEffect, createMemo, createSignal, onCleanup, untrack } from "solid-js"
export const Clean = (props: { title: string }) => {
  const [n, setN] = createSignal(0)
  const doubled = createMemo(() => n() * 2)
  createEffect(() => { const prev = untrack(() => n()); const id = setInterval(() => setN(prev + 1), 1000); onCleanup(() => clearInterval(id)) })
  return <div>{props.title}:{doubled()}</div>
}`,
        },
      ]
      const out = await runFrameworkPlugins(
        {
          enabledRuleIds: new Set(solidFrameworkPlugin.rules.map((r) => r.id)),
          codeFiles: files,
          tsxFiles: [files[0]!, files[2]!],
          allProjectPaths: files.map((f) => f.path),
          bayleafBackend: "native",
        },
        "extract"
      )
      expect(out.coveredRuleIds.size).toBe(5)
      const props = "solid/props-destructure-reactivity-loss"
      const snapshots = out.findings.filter((f) => f.code === props)
      expect(snapshots.map((f) => f.location)).toEqual([
        "examples/solid/SignalDestructure.tsx:9",
        "examples/solid/SignalDestructure.tsx:9",
        "examples/solid/SignalDestructure.tsx:21",
      ])
      expect(snapshots.every((f) => f.level === "smt-proved" && f.severity === "error")).toBe(true)
      for (const [code, line, trace] of [
        ["solid/effect-signal-cycle", 3, "count 0 → 1) → line 3 (count 1 → 0"],
        ["solid/memo-impure-write", 4, 'writes reactive state "count"'],
        ["solid/async-owner-loss", 5, "without the original reactive scope"],
        ["solid/effect-missing-cleanup", 6, "remain active (interval)"],
      ] as const) {
        const finding = out.findings.find((f) => f.code === code)
        expect(finding).toMatchObject({ level: "model-checked", location: `src/AllViolations.ts:${line}` })
        expect(finding?.counterexample).toContain(trace)
      }
      expect(out.findings).toHaveLength(7)
      const clean = out.proved.filter((p) => p.property.includes("src/Clean.tsx:"))
      expect(clean.map((p) => p.ruleId).sort()).toEqual(["solid/effect-missing-cleanup", "solid/effect-signal-cycle", "solid/memo-impure-write", props])
      expect(out.proved.every((p) => p.ruleId !== undefined && p.level === (p.ruleId === props ? "smt-proved" : "model-checked"))).toBe(true)
    }, 60_000)
  })

  test("batched WASM 0.6.1 verification works against SolidSignalsKernel", async () => {
    const safe = await extract(
      "src/Safe.tsx",
      `import { createEffect, createMemo, createSignal, onCleanup } from "solid-js"
export const Safe = (props: { label: string }) => {
  const [count] = createSignal(0)
  const doubled = createMemo(() => count() * 2)
  createEffect(() => { const id = setInterval(() => {}, 1000); onCleanup(() => clearInterval(id)) })
  return <div>{props.label}: {doubled()}</div>
}`
    )
    const batch = buildSolidBatchModule(safe.obligations)
    expect(checkDafnyVacuity(batch.source).vacuous).toBe(false)
    const report = await verifySolidObligationsWithBayleaf(safe.obligations, { backend: "wasm", timeoutMs: 30_000 })
    expect(report.kernelResult?.backendUsed).toBe("wasm")
    expect(report.ok).toBe(true)
    expect(report.proved.length).toBe(safe.obligations.length)
    expect(report.proved.every((p) => p.ruleId !== undefined && (p.level === "smt-proved" || p.level === "model-checked"))).toBe(true)
  }, 60_000)
})
