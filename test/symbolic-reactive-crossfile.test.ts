// Paired safe/buggy regressions, rename invariance, and soundness checks for cross-file symbolic-reactive lowering.
import { describe, expect, test } from "bun:test"
import * as ts from "../src/lang/ts"
import { angularFrameworkPlugin } from "../src/frameworks/angular/plugin"
import { svelteFrameworkPlugin } from "../src/frameworks/svelte/plugin"
import { vueFrameworkPlugin } from "../src/frameworks/vue/plugin"
import type { ProjectSnapshot } from "../src/kernel/types"
import { all, any, encodeTerms, not } from "../src/verify/auto-proof/float-terms"
import { runZ3Smt2 } from "../src/verify/smt"
import { decideReactiveEvidence, decideReactiveObligation, collectReactivePathEvidence, getReactiveCheck, reactiveSourceChecks } from "../src/verify/symbolic-reactive-evidence"
import { parseSourceFile } from "../src/verify/ast-utils"
import { lowerReactiveProgram } from "../src/verify/symbolic-reactive-source"
import { evaluate, reactiveRuntime } from "../src/verify/symbolic-reactive-runtime"
import { ensureValueAxioms, pathBinary, pathIntrinsic, pathUnary, pathValue, truthy, valueNullish, type ValueEnv } from "../src/verify/symbolic-reactive-path-values"

const makeProject = (files: Readonly<Record<string, string>>, frameworks?: readonly string[]): ProjectSnapshot => ({
  rootDir: "/tmp/symbolic-reactive-crossfile",
  files: Object.keys(files),
  readFile: (rel: string) => files[rel],
  ...(frameworks !== undefined ? { frameworks } : {}),
})

const runZ3Bool = async (env: ValueEnv, query: import("../src/verify/auto-proof/float-terms").Term) => {
  const encoded = encodeTerms([], all([...(env.state?.facts ?? []), query]))
  return await runZ3Smt2(encoded.script(), { ruleId: "test/crossfile", logic: "QF_FP", timeoutMs: 10_000 })
}

const makeEnv = (): ValueEnv => ({ symbols: new Map(), state: { facts: [], axiomKeys: new Set() } })

describe("Guardrail 1: JS typeof / nullish / Array.isArray consistency", () => {
  test("typeof x === 'string' && typeof x === 'number' is UNSAT in Z3", async () => {
    const env = makeEnv()
    const x = { kind: "unknown" as const, valueId: "arg:x", reason: "param x" }
    const t = pathUnary("typeof", x, env)
    const isStr = pathBinary("===", t, pathValue("string"), env)
    const isNum = pathBinary("===", t, pathValue("number"), env)
    expect(isStr.kind).toBe("scalar")
    expect(isNum.kind).toBe("scalar")
    if (isStr.kind !== "scalar" || isNum.kind !== "scalar") throw new Error("expected scalar")
    const res = await runZ3Bool(env, all([isStr.term, isNum.term]))
    expect(res.status).toBe("unsat")
  })

  test("typeof x === 'object' && x === null is SAT in Z3", async () => {
    const env = makeEnv()
    const x = { kind: "unknown" as const, valueId: "arg:x", reason: "param x" }
    const isObj = pathBinary("===", pathUnary("typeof", x, env), pathValue("object"), env)
    const isNull = pathBinary("===", x, pathValue(null), env)
    if (isObj.kind !== "scalar" || isNull.kind !== "scalar") throw new Error("expected scalar")
    const res = await runZ3Bool(env, all([isObj.term, isNull.term]))
    expect(res.status).toBe("sat")
  })

  test("Array.isArray(x) && x === null is UNSAT in Z3", async () => {
    const env = makeEnv()
    const x = { kind: "unknown" as const, valueId: "arg:x", reason: "param x" }
    const isArr = pathIntrinsic("Array.isArray", [x], env)
    const isNull = pathBinary("===", x, pathValue(null), env)
    if (isArr.kind !== "scalar" || isNull.kind !== "scalar") throw new Error("expected scalar")
    const res = await runZ3Bool(env, all([isArr.term, isNull.term]))
    expect(res.status).toBe("unsat")
  })

  test("typeof x === 'undefined' iff x === undefined, and nullish implies undefined or object", async () => {
    const env = makeEnv()
    const x = { kind: "unknown" as const, valueId: "arg:x", reason: "param x" }
    const isUndefType = pathBinary("===", pathUnary("typeof", x, env), pathValue("undefined"), env)
    const isNullish = valueNullish(env, "arg:x", false)
    const isObjType = pathBinary("===", pathUnary("typeof", x, env), pathValue("object"), env)
    const isStrType = pathBinary("===", pathUnary("typeof", x, env), pathValue("string"), env)
    if (isUndefType.kind !== "scalar" || isObjType.kind !== "scalar" || isStrType.kind !== "scalar") throw new Error("expected scalar")
    // typeof x === 'undefined' && !(x == null) must be UNSAT
    expect((await runZ3Bool(env, all([isUndefType.term, not(isNullish)]))).status).toBe("unsat")
    // x == null && !(typeof x === 'undefined' || typeof x === 'object') must be UNSAT
    expect((await runZ3Bool(env, all([isNullish, isStrType.term]))).status).toBe("unsat")
    // x == null && typeof x === 'object' must be SAT (witness: x = null)
    expect((await runZ3Bool(env, all([isNullish, isObjType.term]))).status).toBe("sat")
  })
})

describe("Task 1 & Guardrail 2/3: Vue Promise.all stale-race & allowOpaqueAwait soundness", () => {
  const buggySfc = [
    '<script setup lang="ts">',
    'import { computed, ref, watchEffect } from "vue"',
    "declare const route: { params: Record<string, string | string[] | undefined> }",
    "declare const storeA: { getItem(a: string, b: string): Promise<string> }",
    "declare const storeB: { fetchMeta(a: string): Promise<string> }",
    'const selectedItem = ref("")',
    'const loadedMeta = ref("")',
    "const normalizeParam = (name: string): string => {",
    "  const param = route.params[name]",
    '  if (typeof param === "string") return param',
    '  return param?.[0] ?? ""',
    "}",
    'const itemId = computed(() => normalizeParam("itemId"))',
    'const versionId = computed(() => normalizeParam("versionId"))',
    "watchEffect(async () => {",
    "  if (!versionId.value) return",
    "  const [item, meta] = await Promise.all([",
    "    storeA.getItem(itemId.value, versionId.value),",
    "    storeB.fetchMeta(itemId.value),",
    "  ])",
    "  selectedItem.value = item",
    "  loadedMeta.value = meta",
    "})",
    "</script>",
    "<template><div>{{ selectedItem }} {{ loadedMeta }}</div></template>",
  ].join("\n")

  const renamedBuggySfc = buggySfc
    .replaceAll("normalizeParam", "readRouteSegment")
    .replaceAll("selectedItem", "activeDoc")
    .replaceAll("loadedMeta", "docSummary")
    .replaceAll("storeA", "historyClient")
    .replaceAll("storeB", "metaClient")
    .replaceAll("versionId", "revId")
    .replaceAll("itemId", "docId")

  const guardedFetchSfc = [
    '<script setup lang="ts">',
    'import { onWatcherCleanup, ref, watchEffect } from "vue"',
    'const itemId = ref("item-1")',
    'const versionId = ref("v1")',
    'const selectedItem = ref("")',
    'const loadedMeta = ref("")',
    "watchEffect(async () => {",
    "  if (!versionId.value) return",
    "  let cancelled = false",
    "  onWatcherCleanup(() => { cancelled = true })",
    "  const [a, b] = await Promise.all([",
    "    fetch(`/api/items/${itemId.value}`),",
    "    fetch(`/api/meta/${versionId.value}`),",
    "  ])",
    "  if (cancelled) return",
    "  selectedItem.value = String(a.status)",
    "  loadedMeta.value = String(b.status)",
    "})",
    "</script>",
    "<template><div>{{ selectedItem }} {{ loadedMeta }}</div></template>",
  ].join("\n")

  const guardedOpaqueSfc = [
    '<script setup lang="ts">',
    'import { computed, onWatcherCleanup, ref, watchEffect } from "vue"',
    "declare const route: { params: Record<string, string | string[] | undefined> }",
    "declare const storeA: { getItem(a: string, b: string): Promise<string> }",
    "declare const storeB: { fetchMeta(a: string): Promise<string> }",
    'const selectedItem = ref("")',
    'const loadedMeta = ref("")',
    'const versionId = computed(() => { const p = route.params["versionId"]; return typeof p === "string" ? p : "" })',
    "watchEffect(async () => {",
    "  if (!versionId.value) return",
    "  let cancelled = false",
    "  onWatcherCleanup(() => { cancelled = true })",
    "  const [item, meta] = await Promise.all([storeA.getItem(versionId.value, versionId.value), storeB.fetchMeta(versionId.value)])",
    "  if (cancelled) return",
    "  selectedItem.value = item",
    "  loadedMeta.value = meta",
    "})",
    "</script>",
    "<template><div>{{ selectedItem }} {{ loadedMeta }}</div></template>",
  ].join("\n")

  const opaqueWithAbortSignalSfc = [
    '<script setup lang="ts">',
    'import { onWatcherCleanup, ref, watchEffect } from "vue"',
    "declare const api: { fetchDoc(id: string, signal: AbortSignal): Promise<string> }",
    'const docId = ref("a")',
    'const doc = ref("")',
    "watchEffect(async () => {",
    "  const controller = new AbortController()",
    "  onWatcherCleanup(() => controller.abort())",
    "  const res = await api.fetchDoc(docId.value, controller.signal)",
    "  doc.value = res",
    "})",
    "</script>",
    "<template><div>{{ doc }}</div></template>",
  ].join("\n")

  test("refutes unguarded Promise.all watchEffect (and renamed variant) with explicit assumptions", async () => {
    for (const [name, src] of [
      ["src/History.vue", buggySfc],
      ["src/Renamed.vue", renamedBuggySfc],
    ] as const) {
      const out = await vueFrameworkPlugin.verify({
        project: makeProject({ [name]: src }, ["vue"]),
        codeFiles: [],
        tsxFiles: [],
        allProjectPaths: [name],
        timeoutMs: 15_000,
      })
      const races = out.findings.filter((f) => f.code === "vue/watch-async-stale-race")
      expect(races.length).toBe(1)
      expect(races[0]!.severity).toBe("error")
      expect(races[0]!.counterexample).toContain("assuming external call(s) resolve")
    }
  }, 45_000)

  test("proves guarded Promise.all([fetch, fetch]) safe and keeps guarded opaque call inconclusive", async () => {
    const safeOut = await vueFrameworkPlugin.verify({
      project: makeProject({ "src/Safe.vue": guardedFetchSfc }, ["vue"]),
      codeFiles: [],
      tsxFiles: [],
      allProjectPaths: ["src/Safe.vue"],
      timeoutMs: 15_000,
    })
    const safeRaceErr = safeOut.findings.filter((f) => f.code === "vue/watch-async-stale-race" && f.severity === "error")
    expect(safeRaceErr).toEqual([])
    expect(safeOut.proved.some((p) => p.ruleId === "vue/watch-async-stale-race")).toBe(true)

    const opaqueOut = await vueFrameworkPlugin.verify({
      project: makeProject({ "src/OpaqueGuarded.vue": guardedOpaqueSfc }, ["vue"]),
      codeFiles: [],
      tsxFiles: [],
      allProjectPaths: ["src/OpaqueGuarded.vue"],
      timeoutMs: 15_000,
    })
    const opaqueRace = opaqueOut.findings.filter((f) => f.code === "vue/watch-async-stale-race")
    expect(opaqueRace.every((f) => f.severity === "inconclusive")).toBe(true)
    expect(opaqueOut.proved.some((p) => p.ruleId === "vue/watch-async-stale-race")).toBe(false)
  }, 45_000)

  test("Guardrail 2: opaque call receiving AbortSignal stays inconclusive (never falsely refuted)", async () => {
    const out = await vueFrameworkPlugin.verify({
      project: makeProject({ "src/AbortOpaque.vue": opaqueWithAbortSignalSfc }, ["vue"]),
      codeFiles: [],
      tsxFiles: [],
      allProjectPaths: ["src/AbortOpaque.vue"],
      timeoutMs: 15_000,
    })
    const races = out.findings.filter((f) => f.code === "vue/watch-async-stale-race")
    expect(races.length).toBeGreaterThanOrEqual(1)
    expect(races.every((f) => f.severity === "inconclusive")).toBe(true)
    expect(out.proved.some((p) => p.ruleId === "vue/watch-async-stale-race")).toBe(false)
  }, 45_000)
})

describe("Task 2 & Guardrails 4/5: .map/.reduce, Array.isArray, Object.getPrototypeOf, Either", () => {
  test("Angular computed purity proves pure .map on signal([]) and refutes impure signal write inside .map / .reduce", async () => {
    const code = [
      'import { computed, signal } from "@angular/core"',
      "const items = signal<{ message: string }[]>([])",
      "const count = signal(0)",
      "const safeMessages = computed(() => items().map((item) => item.message))",
      "const safeReduced = computed(() => [1, 2, 3].reduce((acc, n) => acc + n, 0))",
      "const badMap = computed(() => items().map((item) => { count.set(1); return item.message }))",
      "const badReduce = computed(() => [1, 2].reduce((acc, n) => { count.set(n); return acc + n }, 0))",
      "export { safeMessages, safeReduced, badMap, badReduce }",
    ].join("\n")

    const out = await angularFrameworkPlugin.verify({
      project: makeProject({ "src/app.ts": code }, ["angular"]),
      codeFiles: [{ path: "src/app.ts", code }],
      tsxFiles: [],
      allProjectPaths: ["src/app.ts"],
      timeoutMs: 15_000,
    })
    const errMsgs = out.findings.filter((f) => f.code === "angular/computed-impure-write" && f.severity === "error")
    expect(errMsgs.length).toBe(2)
    expect(out.proved.filter((p) => p.ruleId === "angular/computed-impure-write").length).toBe(2)
  }, 45_000)

  test("Svelte derived purity verifies pure .map with builtin encodeURIComponent and refutes impure write", async () => {
    const sfc = [
      '<script lang="ts">',
      "let segments = $state<string[]>([])",
      "let hits = $state(0)",
      'const encoded = $derived(["a b", "c"].map(encodeURIComponent))',
      "const mapped = $derived(segments.map((s) => s))",
      "const impure = $derived.by(() => segments.map((s) => { hits = 1; return s }))",
      "</script>",
      "<p>{{ encoded }} {{ mapped }} {{ impure }}</p>",
    ].join("\n")

    const out = await svelteFrameworkPlugin.verify({
      project: makeProject({ "src/Comp.svelte": sfc }, ["svelte"]),
      codeFiles: [],
      tsxFiles: [],
      allProjectPaths: ["src/Comp.svelte"],
      timeoutMs: 15_000,
    })
    const errs = out.findings.filter((f) => f.code === "svelte/derived-impure-write" && f.severity === "error")
    expect(errs.length).toBe(1)
    expect(out.proved.filter((p) => p.ruleId === "svelte/derived-impure-write").length).toBe(2)
  }, 45_000)

  test("runtime and path engine agree on sparse holes, empty .reduce TypeError, Object.getPrototypeOf, and Either", async () => {
    const code = [
      'import { computed, signal } from "@angular/core"',
      "const arr = computed(() => { const x = [1, , 3]; return x.map((v) => v + 1) })",
      "const emptyReduce = computed(() => { try { return ([] as number[]).reduce((a, b) => a + b) } catch { return -1 } })",
      "const protoObj = computed(() => Object.getPrototypeOf({ a: 1 }) === Object.prototype)",
      "const protoArr = computed(() => Object.getPrototypeOf([1]) === Array.prototype)",
      "const protoNull = computed(() => { try { return Object.getPrototypeOf(null) } catch { return 0 } })",
      "const isArr = computed(() => Array.isArray([1]) && !Array.isArray({}))",
      "export { arr, emptyReduce, protoObj, protoArr, protoNull, isArr }",
    ].join("\n")
    const sf = await parseSourceFile(ts, "runtime-parity.ts", code)
    const program = await lowerReactiveProgram(ts, sf, "angular")
    const checks = reactiveSourceChecks(program)
    expect(checks.length).toBe(6)
    for (const c of checks) {
      const dec = await decideReactiveEvidence(collectReactivePathEvidence(c.check), "angular/computed-impure-write", { solve: runZ3Smt2, timeoutMs: 10_000 }, "pure")
      expect(dec.status).toBe("proved")
    }
    const rt = reactiveRuntime(program)
    const byName = new Map(checks.map((c) => [c.site.nodeName, c.site.fn]))
    const evalFn = async (name: string) => {
      const fn = program.derived.get(name)!
      return await evaluate(fn.body[0]!.kind === "return" ? fn.body[0]!.value : { kind: "call", fn, args: [] }, rt)
    }
    const keys = [...program.derived.keys()]
    expect(await evalFn(keys.find((k) => k.endsWith(":emptyReduce"))!)).toBe(-1)
    expect(await evalFn(keys.find((k) => k.endsWith(":protoObj"))!)).toBe(true)
    expect(await evalFn(keys.find((k) => k.endsWith(":protoArr"))!)).toBe(true)
    expect(await evalFn(keys.find((k) => k.endsWith(":protoNull"))!)).toBe(0)
    expect(await evalFn(keys.find((k) => k.endsWith(":isArr"))!)).toBe(true)
    const sparseRes = await evalFn(keys.find((k) => k.endsWith(":arr"))!)
    expect(typeof sparseRes === "object" && sparseRes !== null && sparseRes.array).toBe(true)
    if (typeof sparseRes === "object" && sparseRes !== null) {
      expect(sparseRes.fields.get("0")).toBe(2)
      expect(sparseRes.fields.has("1")).toBe(false)
      expect(sparseRes.fields.get("2")).toBe(4)
      expect(sparseRes.fields.get("length")).toBe(3)
    }
    void byName
  }, 30_000)

  test("operation: 'either' models Left/Right/isLeft/isRight and fails closed on unknown", async () => {
    const vueSrc = [
      '<script setup lang="ts">',
      'import * as E from "fp-ts/Either"',
      'import { computed, ref } from "vue"',
      "declare const mystery: unknown",
      "const count = ref(0)",
      "const safeRight = computed(() => { const x = E.right(1); return E.isRight(x) ? x.right : 0 })",
      "const badLeft = computed(() => { const x = E.left(1); if (E.isLeft(x)) { count.value = 1 } return 0 })",
      "const unknownEither = computed(() => E.isLeft(mystery as E.Either<unknown, unknown>))",
      "</script>",
      "<template>{{ safeRight }} {{ badLeft }} {{ unknownEither }}</template>",
    ].join("\n")

    const out = await vueFrameworkPlugin.verify({
      project: makeProject({ "src/Either.vue": vueSrc }, ["vue"]),
      codeFiles: [],
      tsxFiles: [],
      allProjectPaths: ["src/Either.vue"],
      timeoutMs: 15_000,
    })
    expect(out.proved.some((p) => p.ruleId === "vue/computed-impure-write" && p.property?.includes("safeRight"))).toBe(true)
    expect(out.findings.some((f) => f.code === "vue/computed-impure-write" && f.severity === "error")).toBe(true)
    expect(out.findings.some((f) => f.code === "vue/computed-impure-write" && f.severity === "inconclusive" && f.message.includes("Unknown Either argument"))).toBe(true)
    void getReactiveCheck
    void decideReactiveObligation
    void any
  }, 30_000)
})

describe("JS truthiness, primitive equality, and boolean/string completeness in Z3", () => {
  test("all JS falsy literals exclude truthiness and allow negation; bigint allows both", async () => {
    const falsyValues: readonly (boolean | number | string | null | undefined)[] = [false, 0, -0, "", null, undefined, NaN]
    for (const val of falsyValues) {
      const env = makeEnv()
      const x = { kind: "unknown" as const, valueId: "arg:x", reason: "param x" }
      const eq = pathIntrinsic("Object.is", [x, pathValue(val)], env)
      const isT = truthy(x, env)
      const isF = pathUnary("!", x, env)
      expect(eq.kind).toBe("scalar")
      expect(isT).toBeDefined()
      expect(isF.kind).toBe("scalar")
      if (eq.kind !== "scalar" || isT === undefined || isF.kind !== "scalar") throw new Error("expected scalar")
      expect((await runZ3Bool(env, all([eq.term, isT]))).status).toBe("unsat")
      expect((await runZ3Bool(env, all([eq.term, isF.term]))).status).toBe("sat")
    }
    const env = makeEnv()
    const b = { kind: "unknown" as const, valueId: "arg:b", reason: "param b" }
    const isBigInt = pathBinary("===", pathUnary("typeof", b, env), pathValue("bigint"), env)
    const isT = truthy(b, env)
    const isF = pathUnary("!", b, env)
    if (isBigInt.kind !== "scalar" || isT === undefined || isF.kind !== "scalar") throw new Error("expected scalar")
    expect((await runZ3Bool(env, all([isBigInt.term, isF.term]))).status).toBe("sat")
    expect((await runZ3Bool(env, all([isBigInt.term, isT]))).status).toBe("sat")
  }, 30_000)

  test("non-null objects, symbols, and functions are always truthy", async () => {
    const env = makeEnv()
    const x = { kind: "unknown" as const, valueId: "arg:x", reason: "param x" }
    const isObj = pathBinary("===", pathUnary("typeof", x, env), pathValue("object"), env)
    const notNull = pathBinary("!==", x, pathValue(null), env)
    const isSym = pathBinary("===", pathUnary("typeof", x, env), pathValue("symbol"), env)
    const isFn = pathBinary("===", pathUnary("typeof", x, env), pathValue("function"), env)
    const isF = pathUnary("!", x, env)
    if (isObj.kind !== "scalar" || notNull.kind !== "scalar" || isSym.kind !== "scalar" || isFn.kind !== "scalar" || isF.kind !== "scalar") {
      throw new Error("expected scalar")
    }
    expect((await runZ3Bool(env, all([isObj.term, notNull.term, isF.term]))).status).toBe("unsat")
    expect((await runZ3Bool(env, all([isSym.term, isF.term]))).status).toBe("unsat")
    expect((await runZ3Bool(env, all([isFn.term, isF.term]))).status).toBe("unsat")
  }, 30_000)

  test("primitive strict equality vs Object.is preserves +0/-0, NaN, and mutual exclusion", async () => {
    const env = makeEnv()
    const x = { kind: "unknown" as const, valueId: "arg:x", reason: "param x" }
    const eqPersonal = pathBinary("===", x, pathValue("personal"), env)
    const eqOther = pathBinary("===", x, pathValue("other"), env)
    const isF = pathUnary("!", x, env)
    const eqPos0 = pathBinary("===", x, pathValue(0), env)
    const eqNeg0 = pathBinary("===", x, pathValue(-0), env)
    const isPos0 = pathIntrinsic("Object.is", [x, pathValue(0)], env)
    const isNeg0 = pathIntrinsic("Object.is", [x, pathValue(-0)], env)
    const eqNaN = pathBinary("===", x, pathValue(NaN), env)
    const isNaN = pathIntrinsic("Object.is", [x, pathValue(NaN)], env)
    if (
      eqPersonal.kind !== "scalar" ||
      eqOther.kind !== "scalar" ||
      isF.kind !== "scalar" ||
      eqPos0.kind !== "scalar" ||
      eqNeg0.kind !== "scalar" ||
      isPos0.kind !== "scalar" ||
      isNeg0.kind !== "scalar" ||
      eqNaN.kind !== "scalar" ||
      isNaN.kind !== "scalar"
    ) {
      throw new Error("expected scalar")
    }
    expect(eqNaN.term).toEqual({ kind: "literal", sort: "Bool", value: false })
    expect((await runZ3Bool(env, all([eqPersonal.term, isF.term]))).status).toBe("unsat")
    expect((await runZ3Bool(env, all([eqPersonal.term, eqOther.term]))).status).toBe("unsat")
    expect((await runZ3Bool(env, all([eqPos0.term, eqNeg0.term]))).status).toBe("sat")
    expect((await runZ3Bool(env, all([isPos0.term, isNeg0.term]))).status).toBe("unsat")
    expect((await runZ3Bool(env, all([isNaN.term, not(isF.term)]))).status).toBe("unsat")
  }, 30_000)

  test("knownString biconditional with empty string holds in both axiom call orders", async () => {
    // Order 1: unknown value first, then knownString
    const env1 = makeEnv()
    const id1 = "arg:s1"
    ensureValueAxioms(env1, id1, false)
    const s1 = { kind: "unknown" as const, valueId: id1, stringId: id1, reason: "string s1" }
    const isEmpty1 = pathBinary("===", s1, pathValue(""), env1)
    const isT1 = truthy(s1, env1)
    const isF1 = pathUnary("!", s1, env1)
    const nonStr1 = pathBinary("===", s1, pathValue(0), env1)
    if (isEmpty1.kind !== "scalar" || isT1 === undefined || isF1.kind !== "scalar" || nonStr1.kind !== "scalar") throw new Error("expected scalar")
    expect(nonStr1.term).toEqual({ kind: "literal", sort: "Bool", value: false })
    expect((await runZ3Bool(env1, all([isT1, isEmpty1.term]))).status).toBe("unsat")
    expect((await runZ3Bool(env1, all([isF1.term, not(isEmpty1.term)]))).status).toBe("unsat")

    // Order 2: litSame("") before knownString axiom
    const env2 = makeEnv()
    const id2 = "arg:s2"
    const v2 = { kind: "unknown" as const, valueId: id2, reason: "val s2" }
    const isEmpty2 = pathBinary("===", v2, pathValue(""), env2)
    ensureValueAxioms(env2, id2, true)
    const s2 = { kind: "unknown" as const, valueId: id2, stringId: id2, reason: "string s2" }
    const isT2 = truthy(s2, env2)
    const isF2 = pathUnary("!", s2, env2)
    if (isEmpty2.kind !== "scalar" || isT2 === undefined || isF2.kind !== "scalar") throw new Error("expected scalar")
    expect((await runZ3Bool(env2, all([isT2, isEmpty2.term]))).status).toBe("unsat")
    expect((await runZ3Bool(env2, all([isF2.term, not(isEmpty2.term)]))).status).toBe("unsat")
  }, 30_000)

  test("boolean typeof completeness: typeof b === 'boolean' && !b proves b === false", async () => {
    const env = makeEnv()
    const b = { kind: "unknown" as const, valueId: "arg:b", reason: "param b" }
    const isBool = pathBinary("===", pathUnary("typeof", b, env), pathValue("boolean"), env)
    const eqTrue = pathBinary("===", b, pathValue(true), env)
    const eqFalse = pathBinary("===", b, pathValue(false), env)
    const isT = truthy(b, env)
    const isF = pathUnary("!", b, env)
    if (isBool.kind !== "scalar" || eqTrue.kind !== "scalar" || eqFalse.kind !== "scalar" || isT === undefined || isF.kind !== "scalar") {
      throw new Error("expected scalar")
    }
    expect((await runZ3Bool(env, all([isBool.term, isF.term, not(eqFalse.term)]))).status).toBe("unsat")
    expect((await runZ3Bool(env, all([isBool.term, isT, not(eqTrue.term)]))).status).toBe("unsat")
  }, 30_000)

  test("length-framed literal keys do not collide across prefix-related valueIds", async () => {
    const env = makeEnv()
    const x = { kind: "unknown" as const, valueId: "arg:x", reason: "param x" }
    const y = { kind: "unknown" as const, valueId: "arg:x:prop", reason: "param x.prop" }
    const eqX = pathBinary("===", x, pathValue("a"), env)
    const eqY = pathBinary("===", y, pathValue("a"), env)
    if (eqX.kind !== "scalar" || eqY.kind !== "scalar") throw new Error("expected scalar")
    expect((await runZ3Bool(env, all([eqX.term, eqY.term]))).status).toBe("sat")
  }, 30_000)
})
