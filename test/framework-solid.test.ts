// Unit, extractor, native Bayleaf, and WASM 0.6.1 tests for the SolidJS framework plugin.
import { describe, expect, test } from "bun:test"
import { readFileSync } from "node:fs"
import { resolve } from "node:path"
import ts from "typescript"
import { getFrameworkPlugin, registerFrameworkPlugin, runFrameworkPlugins, unregisterFrameworkPlugin } from "../src/frameworks/registry"
import { buildSolidBatchModule, verifySolidObligationsWithBayleaf } from "../src/frameworks/solid/compose"
import { extractSolidFromSourceFile } from "../src/frameworks/solid/extract"
import { solidFrameworkPlugin } from "../src/frameworks/solid/plugin"
import { parseSourceFile } from "../src/verify/ast-utils"
import { findBayleafBinary, proveDafnyWithBayleaf } from "../src/verify/bayleaf"
import { checkDafnyVacuity } from "../src/verify/vacuity"

const REPO_ROOT = resolve(import.meta.dir, "..")
const KERNEL_PATH = resolve(REPO_ROOT, "specs/frameworks/solid/SignalsKernel.dfy")
const EXAMPLE_BUG_PATH = resolve(REPO_ROOT, "examples/solid/SignalDestructure.tsx")

const extract = (file: string, code: string) => extractSolidFromSourceFile(ts, file, parseSourceFile(ts, file, code))

const withSolidPlugin = async <T>(fn: () => Promise<T>): Promise<T> => {
  const registeredByTest = getFrameworkPlugin("solid") === undefined
  if (registeredByTest) registerFrameworkPlugin(solidFrameworkPlugin)
  try {
    return await fn()
  } finally {
    if (registeredByTest) unregisterFrameworkPlugin("solid")
  }
}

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

  test("cue returns false quickly when no file imports solid-js or @solidjs/", () => {
    const files = Array.from({ length: 40 }, (_, i) => ({
      path: `src/comp${i}.tsx`,
      code: `import { useState } from "react"\nexport const C${i} = () => { const [x] = useState(0); return <div>{x}</div> }`,
    }))
    const start = performance.now()
    const hit = solidFrameworkPlugin.cue({ codeFiles: files, tsxFiles: files, allProjectPaths: files.map((f) => f.path) })
    const elapsed = performance.now() - start
    expect(hit).toBe(false)
    expect(elapsed).toBeLessThan(10)

    expect(
      solidFrameworkPlugin.cue({
        codeFiles: [{ path: "src/Nav.tsx", code: `import { A } from "@solidjs/router"\nexport const Nav = () => <A href="/">Home</A>` }],
        tsxFiles: [],
        allProjectPaths: ["src/Nav.tsx"],
      })
    ).toBe(true)
  })

  test("Rule 1: props destructure & top-level signal read (example bug + safe component)", () => {
    const exampleSrc = readFileSync(EXAMPLE_BUG_PATH, "utf8")
    const bad = extract("examples/solid/SignalDestructure.tsx", exampleSrc)
    const badObs = bad.obligations.filter((o) => o.ruleId === "solid/props-destructure-reactivity-loss")
    expect(badObs.some((o) => !o.ok && o.detailKind === "destructured-param")).toBe(true)
    expect(badObs.some((o) => !o.ok && o.detailKind === "top-level-signal")).toBe(true)

    const safe = extract(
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

    const helpers = extract(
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
  })

  test("Rule 2: createEffect direct cycle, 2-node SCC cycle, and guarded/untracked safe cases", () => {
    const direct = extract(
      "src/Direct.ts",
      `import { createEffect, createSignal } from "solid-js"
const [count, setCount] = createSignal(0)
createEffect(() => { setCount(count() + 1) })`
    )
    expect(direct.obligations.some((o) => o.ruleId === "solid/effect-signal-cycle" && !o.ok && o.detailKind === "direct-cycle")).toBe(true)

    const scc = extract(
      "src/Scc.ts",
      `import { createEffect, createSignal } from "solid-js"
const [a, setA] = createSignal(0)
const [b, setB] = createSignal(0)
createEffect(() => { setB(a() + 1) })
createEffect(() => { setA(b() + 1) })`
    )
    expect(scc.obligations.some((o) => o.ruleId === "solid/effect-signal-cycle" && !o.ok && o.detailKind === "two-node-cycle")).toBe(true)

    const safe = extract(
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

  test("Rule 3: createMemo impure write vs pure derivation", () => {
    const bad = extract(
      "src/BadMemo.ts",
      `import { createMemo, createSignal } from "solid-js"
const [a, setA] = createSignal(1)
const [b, setB] = createSignal(0)
const doubled = createMemo(() => { setB(a() * 2); return a() * 2 })`
    )
    expect(bad.obligations.some((o) => o.ruleId === "solid/memo-impure-write" && !o.ok && o.symbol === "setB")).toBe(true)

    const safe = extract(
      "src/GoodMemo.ts",
      `import { createMemo, createSignal } from "solid-js"
const [a] = createSignal(1)
const doubled = createMemo(() => a() * 2)`
    )
    expect(safe.obligations.some((o) => o.ruleId === "solid/memo-impure-write" && o.ok)).toBe(true)
  })

  test("Rule 4: async Owner loss after await vs safe pre-await access", () => {
    const bad = extract(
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
    expect(badObs.some((o) => !o.ok && o.detailKind === "async-cleanup")).toBe(true)

    const safe = extract(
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

  test("Rule 5: missing onCleanup for timer, listener, and subscription vs paired teardown", () => {
    const bad = extract(
      "src/BadCleanup.ts",
      `import { createEffect } from "solid-js"
declare const stream: { subscribe: (fn: () => void) => () => void }
createEffect(() => {
  setInterval(() => {}, 1000)
  window.addEventListener("resize", () => {})
  stream.subscribe(() => {})
})`
    )
    const badObs = bad.obligations.filter((o) => o.ruleId === "solid/effect-missing-cleanup")
    expect(badObs.length).toBe(3)
    expect(badObs.every((o) => !o.ok)).toBe(true)
    expect(badObs.map((o) => o.detailKind).sort()).toEqual(["listener", "subscription", "timer"])

    const safe = extract(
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

    test("batched plugin verification proves safe obligations and refutes all 5 rules in ONE Bayleaf call (native)", async () => {
      await withSolidPlugin(async () => {
        const files = [
          { path: "examples/solid/SignalDestructure.tsx", code: readFileSync(EXAMPLE_BUG_PATH, "utf8") },
          {
            path: "src/AllViolations.ts",
            code: `import { createEffect, createMemo, createSignal, onCleanup } from "solid-js"
const [count, setCount] = createSignal(0)
createEffect(() => { setCount(count() + 1) })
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
          { codeFiles: files, tsxFiles: [files[0]!, files[2]!], allProjectPaths: files.map((f) => f.path), bayleafBackend: "native" },
          "extract"
        )
        expect(out.coveredRuleIds.size).toBe(5)
        expect(out.findings.some((f) => f.code === "solid/props-destructure-reactivity-loss")).toBe(true)
        expect(out.findings.some((f) => f.code === "solid/effect-signal-cycle")).toBe(true)
        expect(out.findings.some((f) => f.code === "solid/memo-impure-write")).toBe(true)
        expect(out.findings.some((f) => f.code === "solid/async-owner-loss")).toBe(true)
        expect(out.findings.some((f) => f.code === "solid/effect-missing-cleanup")).toBe(true)
        expect(out.findings.every((f) => f.level === "smt-proved")).toBe(true)
        expect(out.proved.length).toBeGreaterThanOrEqual(4)
        expect(out.proved.every((p) => p.level === "smt-proved")).toBe(true)
      })
    }, 60_000)
  })

  test("batched WASM 0.6.1 verification works against SolidSignalsKernel", async () => {
    await withSolidPlugin(async () => {
      const safe = extract(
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
      expect(report.proved.every((p) => p.level === "smt-proved")).toBe(true)
    })
  }, 60_000)
})
