// Tests Vue 3 SFC extraction, AST rules, batched Bayleaf kernel verification, and ReactivityKernel vacuity/soundness.
import { afterAll, beforeAll, describe, expect, test } from "bun:test"
import { readFileSync } from "node:fs"
import { resolve } from "node:path"
import * as ts from "../src/lang/ts"
import { getFrameworkPlugin, registerFrameworkPlugin, unregisterFrameworkPlugin } from "../src/frameworks/registry"
import { extractVueObligationsFromCodeFile, extractVueObligationsFromSfc, VUE_RULE_IDS } from "../src/frameworks/vue/extract"
import { vueFrameworkPlugin } from "../src/frameworks/vue/plugin"
import { extractVueScriptBlocks, mapSfcLine, syntheticSfcPath } from "../src/frameworks/vue/sfc"
import type { ProjectSnapshot } from "../src/kernel/types"
import { findBayleafBinary, proveDafnyWithBayleaf } from "../src/verify/bayleaf"
import { checkDafnyVacuity } from "../src/verify/vacuity"

const REPO_ROOT = resolve(import.meta.dir, "..")
const KERNEL_PATH = resolve(REPO_ROOT, "specs/frameworks/vue/ReactivityKernel.dfy")
const EXAMPLE_VUE_PATH = resolve(REPO_ROOT, "examples/vue/WatchAsyncLeak.vue")

const makeProject = (files: Readonly<Record<string, string>>): ProjectSnapshot => ({
  rootDir: REPO_ROOT,
  files: Object.keys(files),
  readFile: (rel: string) => files[rel],
})

describe("Vue 3 framework plugin", () => {
  let registeredByTest = false
  beforeAll(() => {
    registeredByTest = getFrameworkPlugin(vueFrameworkPlugin.id) === undefined
    if (registeredByTest) registerFrameworkPlugin(vueFrameworkPlugin)
  })

  afterAll(() => {
    if (registeredByTest) unregisterFrameworkPlugin(vueFrameworkPlugin.id)
  })

  test("ReactivityKernel.dfy passes static Dafny vacuity guard", () => {
    const source = readFileSync(KERNEL_PATH, "utf8")
    const vacuity = checkDafnyVacuity(source)
    expect(vacuity.vacuous).toBe(false)
    expect(vacuity.reasons).toEqual([])
    expect(vacuity.assertionCount).toBeGreaterThanOrEqual(15)
  })

  test("SFC extractor maps exact line offsets and skips comments", () => {
    const sfc = [
      "<!--",
      '<script lang="ts">const ignored = 1</script>',
      "-->",
      "",
      '<script lang="ts">',
      "export interface Props { count: number }",
      "</script>",
      '<script setup lang="ts" generic="T extends Record<string, unknown>">',
      'import { ref } from "vue"',
      "const count = ref(0)",
      "</script>",
      "<template><div>{{ count }}</div></template>",
    ].join("\n")

    const blocks = extractVueScriptBlocks(sfc)
    expect(blocks.length).toBe(2)
    expect(blocks[0]!.isSetup).toBe(false)
    expect(blocks[0]!.lang).toBe("ts")
    expect(mapSfcLine(blocks[0]!, 2)).toBe(6)
    expect(blocks[1]!.isSetup).toBe(true)
    expect(blocks[1]!.lang).toBe("ts")
    expect(mapSfcLine(blocks[1]!, 3)).toBe(10)
    expect(syntheticSfcPath("src/App.vue", blocks[1]!)).toBe("src/App.vue.__script1.ts")
    expect(extractVueScriptBlocks('<script src="./external.ts"></script>\n<template><p /></template>')).toEqual([])
    // Vue permits one normal script, so a src script beside an inline script is an invalid component.
    expect(() => extractVueScriptBlocks('<script src="./external.ts"></script>\n<script>\nexport default {}\n</script>')).toThrow("rejected this component")
  })

  test("cue returns false quickly on non-Vue projects and true for .vue or Pinia imports", async () => {
    const start = performance.now()
    const noCue = await vueFrameworkPlugin.cue({
      codeFiles: [{ path: "src/app.ts", code: 'import { useState } from "react"\nexport const x = 1' }],
      tsxFiles: [],
      allProjectPaths: ["src/app.ts", "src/utils.ts"],
    })
    const elapsedMs = performance.now() - start
    expect(noCue).toBe(false)
    expect(elapsedMs).toBeLessThan(10)

    expect(
      await vueFrameworkPlugin.cue({
        codeFiles: [],
        tsxFiles: [],
        allProjectPaths: ["src/App.vue"],
      })
    ).toBe(true)

    expect(
      await vueFrameworkPlugin.cue({
        codeFiles: [{ path: "src/useUser.ts", code: 'import { storeToRefs } from "pinia"' }],
        tsxFiles: [],
        allProjectPaths: ["src/useUser.ts"],
      })
    ).toBe(true)
  })

  test("rule 1: reactive-destructure-loss detects raw destructure and proves toRefs/storeToRefs safe", async () => {
    const bad = [
      'import { reactive } from "vue"',
      'import { defineStore } from "pinia"',
      'const useUserStore = defineStore("user", { state: () => ({name: "Ada"}) })',
      "const state = reactive({ count: 0 })",
      "const { count } = state",
      "const { name } = useUserStore()",
    ].join("\n")
    const badObs = (await extractVueObligationsFromCodeFile(ts, undefined, "bad.ts", bad)).filter((o) => o.ruleId === "vue/reactive-destructure-loss")
    expect(badObs.filter((o) => !o.safe).length).toBe(2)

    const good = [
      'import { reactive, toRefs } from "vue"',
      'import { storeToRefs, defineStore } from "pinia"',
      'const useUserStore = defineStore("user", { state: () => ({name: "Ada"}) })',
      "const state = reactive({ count: 0 })",
      "const { count } = toRefs(state)",
      "const store = useUserStore()",
      "const { name } = storeToRefs(store)",
    ].join("\n")
    const goodObs = (await extractVueObligationsFromCodeFile(ts, undefined, "good.ts", good)).filter((o) => o.ruleId === "vue/reactive-destructure-loss")
    expect(goodObs.filter((o) => !o.safe)).toEqual([])
    expect(goodObs.filter((o) => o.safe).length).toBe(2)

    const insideTracked = [
      'import { computed, reactive, watch, watchEffect } from "vue"',
      "export function usePagination() {",
      "  const pagination = reactive({ page: 1, pageSize: 10 })",
      "  const params = computed(() => {",
      "    const { page, pageSize } = pagination",
      "    return { page, pageSize }",
      "  })",
      "  const paramsAssign = computed({",
      "    get: () => { const { page } = pagination; return page },",
      "  })",
      "  const paramsMethod = computed({",
      "    get() { const { pageSize } = pagination; return pageSize },",
      "  })",
      "  watch(() => { const { page } = pagination; return page }, () => {})",
      "  watchEffect(() => { const { page } = pagination; console.log(page) })",
      "  return { params, paramsAssign, paramsMethod }",
      "}",
    ].join("\n")
    const trackedObs = (await extractVueObligationsFromCodeFile(ts, undefined, "tracked.ts", insideTracked)).filter((o) => o.ruleId === "vue/reactive-destructure-loss")
    expect(trackedObs.filter((o) => !o.safe)).toEqual([])

    const composableTopLevel = [
      'import { reactive } from "vue"',
      "export function useCounter() {",
      "  const state = reactive({ count: 0 })",
      "  const { count } = state",
      "  return { count }",
      "}",
    ].join("\n")
    const compObs = (await extractVueObligationsFromCodeFile(ts, undefined, "composable.ts", composableTopLevel)).filter((o) => o.ruleId === "vue/reactive-destructure-loss")
    expect(compObs.filter((o) => !o.safe).length).toBe(1)

    const storeLoopSource = readFileSync(resolve(REPO_ROOT, "examples/vue/ReactiveStoreLoop.vue"), "utf8")
    const storeLoopObs = await extractVueObligationsFromSfc(ts, undefined, "examples/vue/ReactiveStoreLoop.vue", storeLoopSource)
    expect(storeLoopObs.filter((o) => o.ruleId === "vue/reactive-destructure-loss" && !o.safe).length).toBe(3)
    expect(storeLoopObs.filter((o) => o.ruleId === "vue/watch-cycle-divergence" && !o.safe).length).toBe(2)
  })

  test("the immediate tax watcher repeats the same state, while the rounded tax calculation converges", async () => {
    const rule = "vue/watch-cycle-divergence"
    const code = readFileSync(resolve(REPO_ROOT, "examples/vue/ReactiveStoreLoop.vue"), "utf8")
    const rounded = code.replace("next >= 100 ? 8 : 0", "Math.round(next * 0.08)").replace("100 - next", "next * 12")
    const files = {
      "loop.vue": code,
      "rounded.vue": rounded.replace("subtotal.value += 10", "void subtotal.value"),
      "external.vue": rounded.replace(", { immediate: true }", ""),
    }
    const out = await vueFrameworkPlugin.verify({ project: makeProject(files), codeFiles: [], tsxFiles: [], allProjectPaths: Object.keys(files), enabledRuleIds: new Set([rule]) })
    const cycles = out.findings.filter((f) => f.code === rule && f.location.startsWith("loop.vue"))
    expect(cycles).toHaveLength(2)
    for (const cycle of cycles) {
      expect(cycle).toMatchObject({ severity: "error", level: "model-checked" })
      expect(cycle.counterexample).toMatch(/subtotal 100 → 92.*tax 8 → 0.*subtotal 92 → 100.*tax 0 → 8/)
    }
    const safe = out.proved.filter((p) => p.ruleId === rule)
    expect(safe).toHaveLength(2)
    expect(safe.every((p) => p.level === "model-checked" && p.property.includes("rounded.vue"))).toBe(true)
    const external = out.findings.filter((f) => f.code === rule && f.location.startsWith("external.vue"))
    expect(external).toHaveLength(2)
    expect(external.every((f) => f.severity === "inconclusive" && f.message.includes("outside the modeled flush"))).toBe(true)
  })

  test("rule 2: watch-effect-async-tracking-loss flags post-await reads and late lifecycle hooks", async () => {
    const bad = [
      '<script setup lang="ts">',
      'import { onMounted, ref, watchEffect } from "vue"',
      "const userId = ref(1)",
      "watchEffect(async () => {",
      "  await Promise.resolve()",
      "  console.log(userId.value)",
      "})",
      "await Promise.resolve()",
      "onMounted(() => {})",
      "</script>",
    ].join("\n")
    const badObs = (await extractVueObligationsFromSfc(ts, undefined, "Bad.vue", bad)).filter((o) => o.ruleId === "vue/watch-effect-async-tracking-loss")
    expect(badObs.filter((o) => !o.safe).map((o) => o.line)).toEqual([4])

    const good = [
      '<script setup lang="ts">',
      'import { onMounted, ref, watchEffect } from "vue"',
      "const userId = ref(1)",
      "onMounted(() => {})",
      "watchEffect(async () => {",
      "  const id = userId.value",
      "  await fetch(`/api/${id}`)",
      "})",
      "</script>",
    ].join("\n")
    const goodObs = (await extractVueObligationsFromSfc(ts, undefined, "Good.vue", good)).filter((o) => o.ruleId === "vue/watch-effect-async-tracking-loss")
    expect(goodObs.filter((o) => !o.safe)).toEqual([])
  })

  test("rule 3: watch-async-stale-race flags unguarded post-await write and accepts onCleanup/AbortSignal", async () => {
    const bad = [
      'import { ref, watch } from "vue"',
      "const id = ref(1)",
      "const data = ref('')",
      "watch(id, async (next) => {",
      "  const res = await fetch(`/api/${next}`)",
      "  data.value = await res.text()",
      "})",
    ].join("\n")
    const badObs = (await extractVueObligationsFromCodeFile(ts, undefined, "race.ts", bad)).filter((o) => o.ruleId === "vue/watch-async-stale-race")
    expect(badObs.filter((o) => !o.safe).length).toBe(1)

    const good = [
      'import { ref, watch, watchEffect } from "vue"',
      "const id = ref(1)",
      "const data = ref('')",
      "watch(id, async (next, _prev, onCleanup) => {",
      "  const ctrl = new AbortController()",
      "  onCleanup(() => ctrl.abort())",
      "  const res = await fetch(`/api/${next}`, { signal: ctrl.signal })",
      "  const content = await res.text()",
      "  if (!ctrl.signal.aborted) data.value = content",
      "})",
      "watchEffect(async (onCleanup) => {",
      "  let cancelled = false",
      "  onCleanup(() => { cancelled = true })",
      "  const cur = id.value",
      "  const res = await fetch(`/api/${cur}`)",
      "  const content = await res.text()",
      "  if (!cancelled) data.value = content",
      "})",
    ].join("\n")
    const goodObs = (await extractVueObligationsFromCodeFile(ts, undefined, "safe-race.ts", good)).filter((o) => o.ruleId === "vue/watch-async-stale-race")
    expect(goodObs.filter((o) => !o.safe)).toEqual([])
    expect(goodObs.filter((o) => o.safe).length).toBe(2)
  })

  test("rule 4: watch-cycle-divergence flags unguarded SCC cycle and allows guarded or acyclic watchers", async () => {
    const bad = [
      'import { ref, watch } from "vue"',
      "const a = ref(0)",
      "const b = ref(0)",
      "watch(a, () => { b.value = a.value + 1 })",
      "watch(b, () => { a.value = b.value + 1 })",
    ].join("\n")
    const badObs = (await extractVueObligationsFromCodeFile(ts, undefined, "cycle.ts", bad)).filter((o) => o.ruleId === "vue/watch-cycle-divergence")
    expect(badObs.filter((o) => !o.safe).length).toBe(2)

    const good = [
      'import { ref, watch } from "vue"',
      "const a = ref(0)",
      "const b = ref(0)",
      "watch(a, () => { if (b.value < a.value) b.value = a.value })",
      "watch(b, () => { if (a.value < b.value) a.value = b.value })",
    ].join("\n")
    const goodObs = (await extractVueObligationsFromCodeFile(ts, undefined, "guarded.ts", good)).filter((o) => o.ruleId === "vue/watch-cycle-divergence")
    expect(goodObs.filter((o) => !o.safe)).toEqual([])
    expect(goodObs.filter((o) => o.safe).length).toBe(2)
  })

  test("rule 5: computed-impure-write flags getter mutation and ignores writable computed setter", async () => {
    const bad = [
      'import { computed, ref } from "vue"',
      "const a = ref(1)",
      "const hits = ref(0)",
      "const doubled = computed(() => {",
      "  hits.value += 1",
      "  return a.value * 2",
      "})",
    ].join("\n")
    const badObs = (await extractVueObligationsFromCodeFile(ts, undefined, "impure.ts", bad)).filter((o) => o.ruleId === "vue/computed-impure-write")
    expect(badObs.filter((o) => !o.safe).length).toBe(1)

    const good = [
      'import { computed, ref } from "vue"',
      "const a = ref(1)",
      "const writable = computed({",
      "  get: () => a.value * 2,",
      "  set: (v: number) => { a.value = v / 2 },",
      "})",
    ].join("\n")
    const goodObs = (await extractVueObligationsFromCodeFile(ts, undefined, "pure.ts", good)).filter((o) => o.ruleId === "vue/computed-impure-write")
    expect(goodObs.filter((o) => !o.safe)).toEqual([])
    expect(goodObs.filter((o) => o.safe).length).toBe(1)
  })

  test("plugin checks all five rules on WatchAsyncLeak.vue", async () => {
    const vueSource = readFileSync(EXAMPLE_VUE_PATH, "utf8")
    const out = await vueFrameworkPlugin.verify({
      project: makeProject({ "examples/vue/WatchAsyncLeak.vue": vueSource }),
      codeFiles: [],
      tsxFiles: [],
      allProjectPaths: ["examples/vue/WatchAsyncLeak.vue"],
      timeoutMs: 15_000,
    })

    for (const ruleId of VUE_RULE_IDS) {
      expect(out.coveredRuleIds.has(ruleId)).toBe(true)
      expect(out.findings.some((f) => f.code === ruleId)).toBe(true)
    }

    const destructure = out.findings.find((f) => f.code === "vue/reactive-destructure-loss")
    expect(destructure?.location).toBe("examples/vue/WatchAsyncLeak.vue:10")
    expect(destructure?.level).toBe("smt-proved")

    const impure = out.findings.find((f) => f.code === "vue/computed-impure-write")
    expect(impure?.location).toBe("examples/vue/WatchAsyncLeak.vue:16")
    expect(impure?.level).toBe("model-checked")

    const asyncRace = out.findings.find((f) => f.code === "vue/watch-async-stale-race")
    expect(asyncRace?.location).toBe("examples/vue/WatchAsyncLeak.vue:21")
    expect(asyncRace?.level).toBe("model-checked")
  }, 45_000)

  test("plugin proves clean Vue SFC safe via Bayleaf", async () => {
    const cleanSfc = [
      '<script setup lang="ts">',
      'import { computed, onMounted, reactive, ref, toRefs, watch } from "vue"',
      "const state = reactive({ count: 0 })",
      "const { count } = toRefs(state)",
      "const doubled = computed(() => count.value * 2)",
      "const out = ref('')",
      "onMounted(() => {})",
      "watch(count, async (next, _old, onCleanup) => {",
      "  const ctrl = new AbortController()",
      "  onCleanup(() => ctrl.abort())",
      "  const res = await fetch(`/api/${next}`, { signal: ctrl.signal })",
      "  const content = await res.text()",
      "  if (!ctrl.signal.aborted) out.value = content",
      "})",
      "</script>",
      "<template><p>{{ doubled }} {{ out }}</p></template>",
    ].join("\n")

    const out = await vueFrameworkPlugin.verify({
      project: makeProject({ "src/Clean.vue": cleanSfc }),
      codeFiles: [],
      tsxFiles: [],
      allProjectPaths: ["src/Clean.vue"],
      timeoutMs: 15_000,
    })

    expect(out.findings).toEqual([])
    expect(out.proved.length).toBeGreaterThanOrEqual(4)
    expect(out.proved.every((p) => p.ruleId !== undefined && (p.level === "smt-proved" || p.level === "model-checked"))).toBe(true)
  }, 45_000)

  test("watch-async-stale-race catches undefined-initialized ref with negation, equality branch, and .map()", async () => {
    const buggy = [
      '<script setup lang="ts">',
      'import { ref, watch } from "vue"',
      "declare const localItems: { value: { name: string }[] }",
      "const selectedId = ref<string | undefined>(undefined)",
      "const loading = ref(false)",
      "const rows = ref<{ id: string; title: string }[]>([])",
      "watch(",
      "  selectedId,",
      "  async () => {",
      "    if (!selectedId.value) {",
      "      rows.value = []",
      "      return",
      "    }",
      '    if (selectedId.value === "personal") {',
      "      rows.value = localItems.value.map((item, idx) => ({ id: `${idx}`, title: item.name }))",
      "      return",
      "    }",
      "    loading.value = true",
      "    const res = await fetch(`/api/items/${selectedId.value}`)",
      "    const data = await res.json()",
      "    rows.value = data",
      "    loading.value = false",
      "  },",
      "  { immediate: true }",
      ")",
      "</script>",
      "<template><div>{{ loading }} {{ rows.length }}</div></template>",
    ].join("\n")

    const renamed = buggy.replaceAll("selectedId", "activeGroup").replaceAll("loading", "isFetching").replaceAll("rows", "entries").replaceAll("localItems", "cachedGroups")

    const safe = [
      '<script setup lang="ts">',
      'import { ref, watch } from "vue"',
      "declare const localItems: { value: { name: string }[] }",
      "const selectedId = ref<string | undefined>(undefined)",
      "const loading = ref(false)",
      "const rows = ref<{ id: string; title: string }[]>([])",
      "watch(",
      "  selectedId,",
      "  async (_next, _prev, onCleanup) => {",
      "    let cancelled = false",
      "    onCleanup(() => {",
      "      cancelled = true",
      "    })",
      "    if (!selectedId.value) {",
      "      rows.value = []",
      "      return",
      "    }",
      '    if (selectedId.value === "personal") {',
      "      rows.value = localItems.value.map((item, idx) => ({ id: `${idx}`, title: item.name }))",
      "      return",
      "    }",
      "    loading.value = true",
      "    const res = await fetch(`/api/items/${selectedId.value}`)",
      "    if (cancelled) return",
      "    const data = await res.json()",
      "    if (cancelled) return",
      "    rows.value = data",
      "    loading.value = false",
      "  },",
      "  { immediate: true }",
      ")",
      "</script>",
      "<template><div>{{ loading }} {{ rows.length }}</div></template>",
    ].join("\n")

    const run = async (name: string, src: string) =>
      await vueFrameworkPlugin.verify({
        project: makeProject({ [`src/${name}`]: src }),
        codeFiles: [],
        tsxFiles: [],
        allProjectPaths: [`src/${name}`],
        timeoutMs: 15_000,
      })

    const buggyOut = await run("BuggySelect.vue", buggy)
    const buggyRace = buggyOut.findings.filter((f) => f.code === "vue/watch-async-stale-race")
    expect(buggyRace.length).toBe(1)
    expect(buggyRace[0]?.severity).toBe("error")
    expect(buggyRace[0]?.level).toBe("smt-proved")

    const renamedOut = await run("RenamedSelect.vue", renamed)
    const renamedRace = renamedOut.findings.filter((f) => f.code === "vue/watch-async-stale-race")
    expect(renamedRace.length).toBe(1)
    expect(renamedRace[0]?.severity).toBe("error")
    expect(renamedRace[0]?.level).toBe("smt-proved")

    const safeOut = await run("SafeSelect.vue", safe)
    expect(safeOut.findings.filter((f) => f.code === "vue/watch-async-stale-race")).toEqual([])
    expect(safeOut.proved.some((p) => p.ruleId === "vue/watch-async-stale-race" && p.level === "model-checked")).toBe(true)
  }, 60_000)

  test("watch-async-stale-race deferred Either model keeps .map() sibling branch supported", async () => {
    const base = (guarded: boolean, prefix: string) =>
      [
        '<script setup lang="ts">',
        'import { ref, watch } from "vue"',
        'import * as E from "fp-ts/Either"',
        'import { runQuery } from "./api"',
        "declare const localItems: { value: { name: string }[] }",
        `const ${prefix}Id = ref<string | undefined>(undefined)`,
        `const ${prefix}Loading = ref(false)`,
        `const ${prefix}Rows = ref<{ id: string; title: string }[]>([])`,
        "let seq = 0",
        "const fetchRows = async (id: string) => {",
        "  const res = await runQuery({ id })",
        "  if (E.isLeft(res)) return E.left(res.left)",
        "  return E.right(res.right.items)",
        "}",
        "watch(",
        `  ${prefix}Id,`,
        "  async () => {",
        guarded ? "    const run = ++seq" : "",
        `    if (!${prefix}Id.value) {`,
        `      ${prefix}Rows.value = []`,
        "      return",
        "    }",
        `    if (${prefix}Id.value === "personal") {`,
        `      ${prefix}Rows.value = localItems.value.map((item, idx) => ({ id: String(idx), title: item.name }))`,
        "      return",
        "    }",
        `    ${prefix}Loading.value = true`,
        `    const res = await fetchRows(${prefix}Id.value)`,
        guarded ? "    if (run !== seq) return" : "",
        "    if (E.isLeft(res)) {",
        `      ${prefix}Loading.value = false`,
        "      return",
        "    }",
        `    ${prefix}Rows.value = res.right`,
        `    ${prefix}Loading.value = false`,
        "  },",
        "  { immediate: true }",
        ")",
        "</script>",
        `<template><div>{{ ${prefix}Loading }} {{ ${prefix}Rows.length }}</div></template>`,
      ]
        .filter((line) => line !== "")
        .join("\n")

    const run = async (name: string, src: string) =>
      await vueFrameworkPlugin.verify({
        project: makeProject({ [`src/${name}`]: src }),
        codeFiles: [],
        tsxFiles: [],
        allProjectPaths: [`src/${name}`],
        timeoutMs: 15_000,
      })

    const buggyOut = await run("EitherBuggy.vue", base(false, "sel"))
    const buggyRace = buggyOut.findings.filter((f) => f.code === "vue/watch-async-stale-race")
    expect(buggyRace.length).toBe(1)
    expect(buggyRace[0]?.severity).toBe("error")
    expect(buggyRace[0]?.level).toBe("bounded-model-checked")

    const renamedOut = await run("EitherRenamed.vue", base(false, "grp"))
    const renamedRace = renamedOut.findings.filter((f) => f.code === "vue/watch-async-stale-race")
    expect(renamedRace.length).toBe(1)
    expect(renamedRace[0]?.severity).toBe("error")
    expect(renamedRace[0]?.level).toBe("bounded-model-checked")

    const safeOut = await run("EitherSafe.vue", base(true, "sel"))
    expect(safeOut.findings.filter((f) => f.code === "vue/watch-async-stale-race")).toEqual([])
    expect(safeOut.proved.some((p) => p.ruleId === "vue/watch-async-stale-race" && p.level === "bounded-model-checked")).toBe(true)
  }, 60_000)

  const nativeBayleaf = findBayleafBinary()
  const describeNative = nativeBayleaf !== undefined ? describe : describe.skip

  describeNative("native Bayleaf ReactivityKernel proof and mutation refutation", () => {
    test("vue/ReactivityKernel verifies with 0 errors in native Bayleaf", async () => {
      const source = readFileSync(KERNEL_PATH, "utf8")
      const res = await proveDafnyWithBayleaf(source, {
        fileName: "VueReactivityKernel.dfy",
        ruleId: "screenproof/framework-spec/vue/ReactivityKernel",
        backend: "native",
        bayleafPath: nativeBayleaf,
        timeoutMs: 30_000,
      })
      expect(res.status).toBe("verified")
      expect(res.backendUsed).toBe("native")
      expect(res.assertionCount).toBeGreaterThan(0)
      expect(res.receipt).toBeDefined()
    }, 45_000)

    test("vue/ReactivityKernel refutes mutant dropping prior in-flight cleanup cancellation", async () => {
      const source = readFileSync(KERNEL_PATH, "utf8")
      const target = "s.canceledEpochs + s.inFlight.Keys"
      const replacement = "s.canceledEpochs"
      expect(source.split(target).length - 1).toBe(1)
      const mutated = source.replace(target, replacement)
      const res = await proveDafnyWithBayleaf(mutated, {
        fileName: "VueReactivityKernel_mutant.dfy",
        ruleId: "screenproof/framework-spec/vue/ReactivityKernel/mutant",
        backend: "native",
        bayleafPath: nativeBayleaf,
        timeoutMs: 30_000,
      })
      expect(res.status).toBe("sat")
      expect(res.backendUsed).toBe("native")
    }, 45_000)

    test("vue/ReactivityKernel refutes mutant dropping computed cache invalidation on dependency mutation", async () => {
      const source = readFileSync(KERNEL_PATH, "utf8")
      const target = "ComputedCache(c.deps, c.depVersions, c.cachedValue, true)"
      const replacement = "ComputedCache(c.deps, c.depVersions, c.cachedValue, false)"
      expect(source.split(target).length - 1).toBe(1)
      const mutated = source.replace(target, replacement)
      const res = await proveDafnyWithBayleaf(mutated, {
        fileName: "VueReactivityKernel_cache_mutant.dfy",
        ruleId: "screenproof/framework-spec/vue/ReactivityKernel/cache-mutant",
        backend: "native",
        bayleafPath: nativeBayleaf,
        timeoutMs: 30_000,
      })
      expect(res.status).toBe("sat")
      expect(res.backendUsed).toBe("native")
    }, 45_000)
  })
})
