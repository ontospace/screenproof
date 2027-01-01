import { afterAll, beforeAll, describe, expect, test } from "bun:test"
import { readFileSync } from "node:fs"
import { resolve } from "node:path"
import * as ts from "../src/lang/ts"
import { getFrameworkPlugin, registerFrameworkPlugin, unregisterFrameworkPlugin } from "../src/frameworks/registry"
import { buildSvelteBatchModule, verifySvelteObligationsWithBayleaf } from "../src/frameworks/svelte/compose"
import { extractSvelteObligations } from "../src/frameworks/svelte/extract"
import { svelteFrameworkPlugin } from "../src/frameworks/svelte/plugin"
import { extractSvelteScripts, mapScriptLineToSfc } from "../src/frameworks/svelte/sfc"
import type { ProjectSnapshot } from "../src/kernel/types"
import { findBayleafBinary, proveDafnyWithBayleaf } from "../src/verify/bayleaf"
import { createVcCache } from "../src/verify/cache"
import { checkDafnyVacuity } from "../src/verify/vacuity"

const ROOT = resolve(import.meta.dir, "..")
const KERNEL_PATH = resolve(ROOT, "specs/frameworks/svelte/RunesKernel.dfy")
const EXAMPLE_CYCLE_PATH = resolve(ROOT, "examples/svelte/EffectCycle.svelte")

const makeProject = (files: Readonly<Record<string, string>>): ProjectSnapshot => ({
  rootDir: "/tmp/svelte-test",
  files: Object.keys(files),
  readFile: (rel) => files[rel],
  frameworks: ["svelte"],
})

let registeredByTest = false
beforeAll(() => {
  registeredByTest = getFrameworkPlugin(svelteFrameworkPlugin.id) === undefined
  if (registeredByTest) registerFrameworkPlugin(svelteFrameworkPlugin)
})

afterAll(() => {
  if (registeredByTest) unregisterFrameworkPlugin(svelteFrameworkPlugin.id)
})

describe("svelte/RunesKernel Dafny spec", () => {
  test("passes vacuity check and native Bayleaf verification", async () => {
    const source = readFileSync(KERNEL_PATH, "utf8")
    const vac = checkDafnyVacuity(source)
    expect(vac.vacuous).toBe(false)
    expect(vac.assertionCount).toBeGreaterThanOrEqual(20)
    if (findBayleafBinary() === undefined) return
    const res = await proveDafnyWithBayleaf(source, {
      fileName: "RunesKernel.dfy",
      ruleId: "screenproof/test/svelte-kernel",
      backend: "native",
      timeoutMs: 15_000,
    })
    expect(res.status).toBe("verified")
    expect(res.members.every((m) => m.outcome === "Correct")).toBe(true)
  }, 25_000)

  test("refutes mutants breaking $state.raw fresh-alloc notification and push-pull dirty marking", async () => {
    const nativeBayleaf = findBayleafBinary()
    if (nativeBayleaf === undefined) return
    const source = readFileSync(KERNEL_PATH, "utf8")

    const rawTarget = "HeapStore(s.heap[newRef := obj], s.bindings[sig := newRef], newRef + 1, {sig})"
    const rawReplacement = "HeapStore(s.heap[newRef := obj], s.bindings[sig := newRef], newRef + 1, {})"
    expect(source.split(rawTarget).length - 1).toBe(1)
    const rawRes = await proveDafnyWithBayleaf(source.replace(rawTarget, rawReplacement), {
      fileName: "RunesKernel_raw_mutant.dfy",
      ruleId: "screenproof/test/svelte-kernel/raw-mutant",
      backend: "native",
      bayleafPath: nativeBayleaf,
      timeoutMs: 30_000,
    })
    expect(rawRes.status).toBe("sat")

    const pushTarget = "SignalNode(nodes[k].id, true, Dirty, nodes[k].epoch, nodes[k].value, nodes[k].deps, nodes[k].depEpochs)"
    const pushReplacement = "SignalNode(nodes[k].id, true, Clean, nodes[k].epoch, nodes[k].value, nodes[k].deps, nodes[k].depEpochs)"
    expect(source.split(pushTarget).length - 1).toBe(1)
    const pushRes = await proveDafnyWithBayleaf(source.replace(pushTarget, pushReplacement), {
      fileName: "RunesKernel_push_mutant.dfy",
      ruleId: "screenproof/test/svelte-kernel/push-mutant",
      backend: "native",
      bayleafPath: nativeBayleaf,
      timeoutMs: 30_000,
    })
    expect(pushRes.status).toBe("sat")
  }, 45_000)
})

describe("svelte SFC extractor", () => {
  test("extracts <script module> and <script lang='ts'> with exact line offsets and skips comments", async () => {
    const sfc = [
      "<!-- <script>const ignored = $state(0)</script> -->",
      '<script module lang="ts">',
      "  export const shared = $state(1)",
      "</script>",
      "",
      '<script lang="ts">',
      "  let count = $state(0)",
      "  const doubled = $derived(count * 2)",
      "  $effect(() => {",
      "    console.log(doubled)",
      "    count += 1",
      "  })",
      "</script>",
      "<p>{count}</p>",
    ].join("\n")

    const blocks = extractSvelteScripts(sfc)
    expect(blocks.length).toBe(2)
    expect(blocks[0]!.isModule).toBe(true)
    expect(blocks[0]!.scriptKind).toBe("ts")
    expect(blocks[0]!.startLine).toBe(2)
    expect(blocks[1]!.isModule).toBe(false)
    expect(blocks[1]!.scriptKind).toBe("ts")
    expect(blocks[1]!.startLine).toBe(6)
    expect(mapScriptLineToSfc(blocks[1]!, 6)).toBe(11)

    const obligations = await extractSvelteObligations(ts, "Counter.svelte", sfc)
    const cycle = obligations.find((o) => o.ruleId === "svelte/effect-state-cycle" && o.status === "violation")
    expect(cycle).toBeDefined()
    expect(cycle!.line).toBe(9)
  })
})

describe("svelte plugin cue", () => {
  test("returns false quickly when no svelte files or runes exist", async () => {
    const started = performance.now()
    const hit = await svelteFrameworkPlugin.cue({
      codeFiles: [{ path: "src/app.ts", code: "export const add = (a: number, b: number) => a + b" }],
      tsxFiles: [],
      allProjectPaths: ["src/app.ts", "src/App.tsx"],
    })
    const elapsed = performance.now() - started
    expect(hit).toBe(false)
    expect(elapsed).toBeLessThan(20)
  })

  test("returns true for .svelte, .svelte.ts, .svelte.js, and rune calls", async () => {
    expect(await svelteFrameworkPlugin.cue({ codeFiles: [], tsxFiles: [], allProjectPaths: ["src/Counter.svelte"] })).toBe(true)
    expect(await svelteFrameworkPlugin.cue({ codeFiles: [], tsxFiles: [], allProjectPaths: ["src/store.svelte.ts"] })).toBe(true)
    expect(await svelteFrameworkPlugin.cue({ codeFiles: [], tsxFiles: [], allProjectPaths: ["src/store.svelte.js"] })).toBe(true)
    expect(
      await svelteFrameworkPlugin.cue({
        codeFiles: [{ path: "src/mod.ts", code: "const count = $state(0)" }],
        tsxFiles: [],
        allProjectPaths: ["src/mod.ts"],
      })
    ).toBe(true)
  })
})

describe("svelte rune rules extraction", () => {
  test("detects and passes svelte/effect-state-cycle (direct, derived, guarded, untrack, fixture)", async () => {
    const exampleSrc = readFileSync(EXAMPLE_CYCLE_PATH, "utf8")
    const exampleObs = await extractSvelteObligations(ts, "examples/svelte/EffectCycle.svelte", exampleSrc)
    const exampleCycle = exampleObs.find((o) => o.ruleId === "svelte/effect-state-cycle" && o.status === "violation")
    expect(exampleCycle).toBeDefined()
    expect(exampleCycle!.line).toBe(5)
    expect(exampleCycle!.detail.kind).toBe("effect-cycle")

    const directBug = `
      let count = $state(0)
      $effect(() => {
        count = count + 1
      })
    `
    const directObs = await extractSvelteObligations(ts, "direct.svelte.ts", directBug)
    expect(directObs.some((o) => o.ruleId === "svelte/effect-state-cycle" && o.status === "violation")).toBe(true)

    const guardedOk = `
      let count = $state(0)
      $effect(() => {
        if (count < 5) {
          count += 1
        }
      })
    `
    const guardedObs = await extractSvelteObligations(ts, "guarded.svelte.ts", guardedOk)
    expect(guardedObs.some((o) => o.ruleId === "svelte/effect-state-cycle" && o.status === "violation")).toBe(false)
    expect(guardedObs.some((o) => o.ruleId === "svelte/effect-state-cycle" && o.status === "safe")).toBe(true)

    const untrackOk = `
      import { untrack } from "svelte";
      let count = $state(0)
      $effect(() => {
        const prev = untrack(() => count)
        count = prev + 1
      })
    `
    const untrackObs = await extractSvelteObligations(ts, "untrack.svelte.ts", untrackOk)
    expect(untrackObs.some((o) => o.ruleId === "svelte/effect-state-cycle" && o.status === "violation")).toBe(false)

    const propAccessOk = `
      let isOpen = $state(false)
      const sidebarUi = { isOpen: false }
      $effect(() => {
        isOpen = sidebarUi.isOpen
      })
    `
    const propAccessObs = await extractSvelteObligations(ts, "prop-access.svelte.ts", propAccessOk)
    expect(propAccessObs.some((o) => o.ruleId === "svelte/effect-state-cycle" && o.status === "violation")).toBe(false)

    const derivedPropOk = `
      let count = $state(0)
      const other = { count: 1 }
      const derived = $derived(other.count * 2)
      $effect(() => {
        console.log(derived)
        count = 1
      })
    `
    const derivedPropObs = await extractSvelteObligations(ts, "derived-prop.svelte.ts", derivedPropOk)
    expect(derivedPropObs.some((o) => o.ruleId === "svelte/effect-state-cycle" && o.status === "violation")).toBe(false)

    const propKeyOk = `
      let isOpen = $state(false)
      $effect(() => {
        const obj = { isOpen: true }
        isOpen = obj.isOpen
      })
    `
    const propKeyObs = await extractSvelteObligations(ts, "prop-key.svelte.ts", propKeyOk)
    expect(propKeyObs.some((o) => o.ruleId === "svelte/effect-state-cycle" && o.status === "violation")).toBe(false)

    const shorthandBug = `
      let count = $state(0)
      $effect(() => {
        console.log({ count })
        count += 1
      })
    `
    const shorthandObs = await extractSvelteObligations(ts, "shorthand.svelte.ts", shorthandBug)
    expect(shorthandObs.some((o) => o.ruleId === "svelte/effect-state-cycle" && o.status === "violation")).toBe(true)

    const selfAssignBug = `
      let pages = $state([{ active: false }])
      $effect(() => {
        pages.forEach((p) => { p.active = true })
        pages = pages
      })
    `
    const selfAssignObs = await extractSvelteObligations(ts, "self-assign.svelte.ts", selfAssignBug)
    expect(selfAssignObs.some((o) => o.ruleId === "svelte/effect-state-cycle" && o.status === "violation")).toBe(true)

    const falseGuardBug = `
      let count = $state(0)
      const other = { count: 1 }
      $effect(() => {
        if (other.count < 5) {
          count = count + 1
        }
      })
    `
    const falseGuardObs = await extractSvelteObligations(ts, "false-guard.svelte.ts", falseGuardBug)
    expect(falseGuardObs.some((o) => o.ruleId === "svelte/effect-state-cycle" && o.status === "violation")).toBe(true)
  })

  test("detects and passes svelte/derived-impure-write", async () => {
    const bad = `
      let count = $state(0)
      const total = $derived.by(() => {
        count += 1
        return count * 2
      })
    `
    const badObs = await extractSvelteObligations(ts, "bad-derived.svelte.ts", bad)
    expect(badObs.some((o) => o.ruleId === "svelte/derived-impure-write" && o.status === "violation")).toBe(true)

    const good = `
      let count = $state(0)
      const total = $derived.by(() => {
        return () => { count += 1 }
      })
    `
    const goodObs = await extractSvelteObligations(ts, "good-derived.svelte.ts", good)
    expect(goodObs.some((o) => o.ruleId === "svelte/derived-impure-write" && o.status === "violation")).toBe(false)
    expect(goodObs.some((o) => o.ruleId === "svelte/derived-impure-write" && o.status === "safe")).toBe(true)
  })

  test("JSON guards retain the post-await signal read and its concrete truthiness witness", async () => {
    const rule = "svelte/effect-async-tracking-loss"
    const source = readFileSync(resolve(ROOT, "examples/svelte/RawStateBailout.svelte"), "utf8")
    const snapshot = source.replace("const query = activeFilter", "const query = activeFilter; const before = items").replace('await:", items.length', 'await:", before.length')
    const files = {
      "raw.svelte": source,
      "renamed.svelte": source.replaceAll("items", "lines").replaceAll("data.ok", "data.loaded"),
      "snapshot.svelte": snapshot,
      "dead.svelte": source.replace("if (data.ok)", "if (data.ok && !data.ok)"),
      "opaque.svelte": source.replace("if (data.ok)", "if (data.ok === 7)"),
    }
    const verify = async (skipSmt: boolean) =>
      svelteFrameworkPlugin.verify({
        project: makeProject(files),
        codeFiles: [],
        tsxFiles: [],
        allProjectPaths: Object.keys(files),
        enabledRuleIds: new Set([rule]),
        skipSmt,
      })
    const out = await verify(false)
    for (const [file, key, signal] of [
      ["raw", "ok", "items"],
      ["renamed", "loaded", "lines"],
    ] as const) {
      const finding = out.findings.find((f) => f.code === rule && f.location === `${file}.svelte:23`)
      expect(finding).toMatchObject({ severity: "error", level: "smt-proved" })
      expect(finding?.counterexample).toContain(`JSON.${key} is truthy = true`)
      expect(finding?.counterexample).toContain(`After suspension, "${signal}"`)
    }
    expect(out.findings.find((f) => f.code === rule && f.location.startsWith("opaque.svelte"))?.severity).toBe("inconclusive")
    const claims = out.proved.filter((p) => p.ruleId === rule)
    expect(claims).toHaveLength(2)
    for (const file of ["snapshot", "dead"]) expect(claims.some((p) => p.property.includes(`${file}.svelte:`))).toBe(true)
    const withoutSolver = await verify(true)
    expect(withoutSolver.findings.find((f) => f.code === rule && f.location.startsWith("raw.svelte"))?.severity).toBe("inconclusive")
    expect(withoutSolver.proved.some((p) => p.property.includes("raw.svelte"))).toBe(false)
  })

  test("detects and passes svelte/effect-async-tracking-loss", async () => {
    const badRead = `
      let userId = $state(1)
      let filter = $state("all")
      $effect(() => {
        (async () => {
          await fetch("/api/" + userId)
          console.log(filter)
        })()
      })
    `
    const badReadObs = await extractSvelteObligations(ts, "async-read.svelte.ts", badRead)
    expect(badReadObs.some((o) => o.ruleId === "svelte/effect-async-tracking-loss" && o.status === "violation")).toBe(true)

    const badCleanup = `
      let userId = $state(1)
      $effect(async () => {
        await fetch("/api/" + userId)
        return () => console.log("late cleanup")
      })
    `
    const badCleanupObs = await extractSvelteObligations(ts, "async-cleanup.svelte.ts", badCleanup)
    expect(badCleanupObs.some((o) => o.ruleId === "svelte/effect-async-tracking-loss" && o.status === "violation")).toBe(true)

    const good = `
      let userId = $state(1)
      $effect(() => {
        (async () => {
          const id = userId
          await fetch("/api/" + id)
        })()
      })
    `
    const goodObs = await extractSvelteObligations(ts, "async-ok.svelte.ts", good)
    expect(goodObs.some((o) => o.ruleId === "svelte/effect-async-tracking-loss" && o.status === "violation")).toBe(false)
    expect(goodObs.some((o) => o.ruleId === "svelte/effect-async-tracking-loss" && o.status === "safe")).toBe(true)

    const postAwaitPropOk = `
      let name = $state("Ada")
      $effect(() => {
        (async () => {
          const res = await fetch("/api/user")
          const user = await res.json()
          console.log(user.name)
        })()
      })
    `
    const propObs = await extractSvelteObligations(ts, "async-prop-ok.svelte.ts", postAwaitPropOk)
    expect(propObs.some((o) => o.ruleId === "svelte/effect-async-tracking-loss" && o.status === "violation")).toBe(false)
  })

  test("detects and passes svelte/state-raw-inplace-mutation", async () => {
    const bad = `
      let items = $state.raw<number[]>([1, 2])
      function add(x: number) {
        items.push(x)
      }
    `
    const badObs = await extractSvelteObligations(ts, "raw-bad.svelte.ts", bad)
    expect(badObs.some((o) => o.ruleId === "svelte/state-raw-inplace-mutation" && o.status === "violation")).toBe(true)

    const good = `
      let items = $state.raw<number[]>([1, 2])
      function add(x: number) {
        items = [...items, x]
      }
    `
    const goodObs = await extractSvelteObligations(ts, "raw-good.svelte.ts", good)
    expect(goodObs.some((o) => o.ruleId === "svelte/state-raw-inplace-mutation" && o.status === "violation")).toBe(false)
  })

  test("detects and passes svelte/effect-missing-cleanup", async () => {
    const bad = `
      let tick = $state(0)
      $effect(() => {
        setInterval(() => { tick += 1 }, 1000)
      })
    `
    const badObs = await extractSvelteObligations(ts, "leak.svelte.ts", bad)
    expect(badObs.some((o) => o.ruleId === "svelte/effect-missing-cleanup" && o.status === "violation")).toBe(true)

    const good = `
      let tick = $state(0)
      $effect(() => {
        const id = setInterval(() => { tick += 1 }, 1000)
        return () => clearInterval(id)
      })
    `
    const goodObs = await extractSvelteObligations(ts, "cleanup.svelte.ts", good)
    expect(goodObs.some((o) => o.ruleId === "svelte/effect-missing-cleanup" && o.status === "violation")).toBe(false)
    expect(goodObs.some((o) => o.ruleId === "svelte/effect-missing-cleanup" && o.status === "safe")).toBe(true)

    const onDestroyInsideEffect = `
      import { onDestroy } from "svelte";
      let tick = $state(0)
      $effect(() => {
        window.addEventListener("resize", () => { tick += 1 })
        onDestroy(() => window.removeEventListener("resize", () => {}))
      })
    `
    const onDestroyObs = await extractSvelteObligations(ts, "ondestroy-leak.svelte.ts", onDestroyInsideEffect)
    expect(onDestroyObs.some((o) => o.ruleId === "svelte/effect-missing-cleanup" && o.status === "violation")).toBe(true)
  })
})

describe("svelte batched Bayleaf composition", () => {
  test("verifies mixed safe and buggy obligations in one batched Bayleaf call", async () => {
    const buggySfc = readFileSync(EXAMPLE_CYCLE_PATH, "utf8")
    const safeModule = [
      "let count = $state(0)",
      "const doubled = $derived.by(() => count * 2)",
      "$effect(() => {",
      "  const id = setInterval(() => console.log(doubled), 1000)",
      "  return () => clearInterval(id)",
      "})",
    ].join("\n")
    const allObs = [...(await extractSvelteObligations(ts, "Bug.svelte", buggySfc)), ...(await extractSvelteObligations(ts, "Safe.svelte.ts", safeModule))]
    const built = buildSvelteBatchModule(allObs)
    expect(built.source).not.toContain("method Check_")

    const batch = await verifySvelteObligationsWithBayleaf(allObs, { cache: createVcCache(), timeoutMs: 12_000 })
    const cycleEntry = batch.verified.find((v) => v.obligation.ruleId === "svelte/effect-state-cycle" && v.obligation.status === "violation")
    const safeDerivedEntry = batch.verified.find((v) => v.obligation.ruleId === "svelte/derived-impure-write" && v.obligation.status === "safe")
    const safeCleanupEntry = batch.verified.find((v) => v.obligation.ruleId === "svelte/effect-missing-cleanup" && v.obligation.status === "safe")
    expect(cycleEntry?.outcome).toBe("refuted")
    expect(cycleEntry?.proofLevel).toBe("bounded-model-checked")
    expect(safeDerivedEntry?.outcome).toBe("proved")
    expect(safeDerivedEntry?.proofLevel).toBe("model-checked")
    expect(safeCleanupEntry?.outcome).toBe("proved")
    expect(safeCleanupEntry?.proofLevel).toBe("model-checked")
  }, 25_000)

  test("plugin.verify runs end-to-end across .svelte and .svelte.ts files", async () => {
    const files: Record<string, string> = {
      "src/Bug.svelte": readFileSync(EXAMPLE_CYCLE_PATH, "utf8"),
      "src/Safe.svelte.ts": [
        "let n = $state(0)",
        "let list = $state.raw<number[]>([])",
        "export function pushSafe(v: number) { list = [...list, v] }",
        "$effect(() => {",
        "  if (n < 3) n += 1",
        "})",
      ].join("\n"),
    }
    const out = await svelteFrameworkPlugin.verify({
      project: makeProject(files),
      codeFiles: [{ path: "src/Safe.svelte.ts", code: files["src/Safe.svelte.ts"]! }],
      tsxFiles: [],
      allProjectPaths: Object.keys(files),
      cache: createVcCache(),
    })
    expect(out.findings.some((f) => f.code === "svelte/effect-state-cycle")).toBe(true)
    expect(out.findings.some((f) => f.code === "svelte/state-raw-inplace-mutation")).toBe(false)
    expect(out.proved.length).toBeGreaterThanOrEqual(1)
  }, 25_000)
})
