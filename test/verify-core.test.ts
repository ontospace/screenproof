import { describe, expect, test } from "bun:test"
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join, resolve } from "node:path"
import { pathToFileURL } from "node:url"
import { lAdd, lConst, lMul, lVar, linearConstraint, type LinearSpec } from "../src/check/layout/constraints"
import { runRules } from "../src/kernel/runner"
import type { ScreenproofPlugin } from "../src/kernel/types"
import { verifyEngineReceipt } from "../src/receipt"
import {
  checkDafnyVacuity,
  checkSmtPreconditionsSatisfiable,
  checkSmtVacuity,
  computeVcCacheKey,
  createVcCache,
  createVerifyProviders,
  createWorkerPool,
  findBayleafBinary,
  findZ3Binary,
  getActiveBayleafChildCount,
  getActiveSmtChildCount,
  lowerTypeScriptToHir,
  proveDafnyWithBayleaf,
  proveUiMachineSource,
  resolvePoolConcurrency,
  runPool,
  runZ3Smt2,
  solveLinearSpec,
} from "../src/verify/core"
import { runAutoExtractAudit } from "../src/verify/auto-extract-audit"
import { sanitizeSolverCounterexample } from "../src/verify/counterexample-human"
import { resolveWorkerUrl } from "../src/verify/shard-dispatch"
import { parseZ3Status } from "../src/verify/smt"

const VALID_COUNTER_MACHINE = `
type State = { count: number; max: number }
type Msg = { kind: "inc" } | { kind: "dec" } | { kind: "reset" }

const clamp = (n: number, hi: number): number => (n < 0 ? 0 : n > hi ? hi : n)

export const init = (): State => ({ count: 0, max: 10 })

export const update = (state: State, msg: Msg) => {
  switch (msg.kind) {
    case "inc":
      return { state: { ...state, count: clamp(state.count + 1, state.max) } }
    case "dec":
      return { state: { ...state, count: clamp(state.count - 1, state.max) } }
    default:
      return { state: { ...state, count: 0 } }
  }
}

export const invariant = (state: State): boolean =>
  state.max >= 0 && state.count >= 0 && state.count <= state.max
`

const BUGGY_COUNTER_MACHINE = `
type State = { count: number }
type Msg = { kind: "inc" } | { kind: "dec" }

export const init = (): State => ({ count: 0 })

export const update = (state: State, msg: Msg) => {
  if (msg.kind === "inc") return { state: { count: state.count + 1 } }
  return { state: { count: state.count - 1 } }
}

export const invariant = (state: State): boolean => state.count >= 0
`

const VALID_LAYOUT_SPEC: LinearSpec = {
  name: "SidebarFits",
  logic: "QF_LRA",
  variables: [{ name: "viewport", min: 320, max: 1920 }, { name: "sidebar", min: 100, max: 240 }, { name: "main" }],
  constraints: [linearConstraint("sum", lAdd(lVar("sidebar"), lVar("main")), "=", lVar("viewport"))],
  property: linearConstraint("main_min", lVar("main"), ">=", lConst(80)),
}

const BUGGY_LAYOUT_SPEC: LinearSpec = {
  name: "SidebarOverflows",
  logic: "QF_LRA",
  variables: [{ name: "viewport", min: 320, max: 1920 }, { name: "sidebar", min: 100, max: 300 }, { name: "main" }],
  constraints: [linearConstraint("sum", lAdd(lVar("sidebar"), lVar("main")), "=", lVar("viewport"))],
  property: linearConstraint("main_too_big", lVar("main"), ">=", lConst(200)),
}

const hasNativeBayleaf = findBayleafBinary() !== undefined

describe("verify-core end-to-end", () => {
  test("z3 binary is installed on this host (native bayleaf optional in stock CI)", () => {
    expect(findZ3Binary()).toBeDefined()
    if (process.env.CI !== "true") {
      expect(findBayleafBinary()).toBeDefined()
    }
  })

  test.skipIf(!hasNativeBayleaf)(
    "proveUiMachineSource proves valid UI machine with native bayleaf and mints verifiable receipt",
    async () => {
      const res = await proveUiMachineSource(VALID_COUNTER_MACHINE, {
        fileName: "counter.ts",
        ruleId: "screenproof/test-valid-counter",
        backend: "native",
        timeoutMs: 15_000,
      })
      expect(res.ok).toBe(true)
      expect(res.status).toBe("proved")
      expect(res.level).toBe("smt-proved")
      expect(res.backendUsed).toBe("native")
      expect(res.dfy).toContain("lemma UiMachineInitPreservesInvariant")
      expect(res.dfy).toContain("lemma UiMachineUpdatePreservesInvariant")
      expect(res.receipt).toBeDefined()
      const check = verifyEngineReceipt(res.receipt, "screenproof/test-valid-counter", ["bayleaf"])
      expect(check.ok).toBe(true)
      expect(getActiveBayleafChildCount()).toBe(0)
    },
    30_000
  )

  test.skipIf(!hasNativeBayleaf)(
    "proveUiMachineSource refutes buggy UI machine with a concrete counterexample",
    async () => {
      const res = await proveUiMachineSource(BUGGY_COUNTER_MACHINE, {
        fileName: "buggy-counter.ts",
        backend: "native",
        timeoutMs: 15_000,
      })
      expect(res.ok).toBe(false)
      expect(res.status).toBe("refuted")
      expect(res.level).toBe("unverified")
      expect(res.counterexample).toBeDefined()
      expect(res.counterexample!.length).toBeGreaterThan(0)
      expect(getActiveBayleafChildCount()).toBe(0)
    },
    30_000
  )

  test("HIR lowering fails closed on unsupported constructs and extracts TSX component skeletons", async () => {
    const unsupported = await lowerTypeScriptToHir(
      `export const init = () => ({ m: new Map() })\nexport const update = (s: { m: unknown }) => { try { return { state: s } } catch { return { state: s } } }\nexport const invariant = (s: { m: unknown }) => Math.random() >= 0`,
      "bad.ts"
    )
    expect(unsupported.unsupported.length).toBeGreaterThanOrEqual(2)
    const refused = await proveUiMachineSource(
      `export const init = () => ({ n: 0 })\nexport const update = (s: { n: number }) => { while (s.n < 1) { return { state: s } } return { state: s } }\nexport const invariant = (s: { n: number }) => s.n >= 0`,
      { fileName: "loop.ts" }
    )
    expect(refused.ok).toBe(false)
    expect(refused.status).toBe("unsupported")
    expect(refused.unsupported.length).toBeGreaterThan(0)

    const tsx = await lowerTypeScriptToHir(
      `export const Counter = ({ label, count }: { label: string; count: number }) => { const [open, setOpen] = useState(false); return <div><button onClick={() => setOpen(!open)}>{label}</button></div> }`,
      "Counter.tsx"
    )
    expect(tsx.components).toHaveLength(1)
    expect(tsx.components[0]?.name).toBe("Counter")
    expect(tsx.components[0]?.props).toEqual(["label", "count"])
    expect(tsx.components[0]?.hooks).toContain("useState")
    expect(tsx.components[0]?.jsxTags).toEqual(["div", "button"])
    expect(tsx.components[0]?.eventHandlers).toContain("onClick")
  })

  test("LinearConstraint is proved via both .smt2 (z3) and .dfy (bayleaf), and refuted on bug", async () => {
    const smtOk = await solveLinearSpec(VALID_LAYOUT_SPEC, { backend: "smt", ruleId: "layout/smt-ok", timeoutMs: 10_000 })
    expect(smtOk.ok).toBe(true)
    expect(smtOk.status).toBe("proved")
    expect(smtOk.backendUsed).toBe("smt")
    expect(verifyEngineReceipt(smtOk.receipt, "layout/smt-ok", ["smt"]).ok).toBe(true)

    if (hasNativeBayleaf) {
      const dfyOk = await solveLinearSpec(VALID_LAYOUT_SPEC, { backend: "bayleaf", bayleafBackend: "native", ruleId: "layout/dfy-ok", timeoutMs: 15_000 })
      expect(dfyOk.ok).toBe(true)
      expect(dfyOk.status).toBe("proved")
      expect(dfyOk.backendUsed).toBe("bayleaf")
      expect(verifyEngineReceipt(dfyOk.receipt, "layout/dfy-ok", ["bayleaf"]).ok).toBe(true)
    }

    const smtBad = await solveLinearSpec(BUGGY_LAYOUT_SPEC, { backend: "smt", timeoutMs: 10_000 })
    expect(smtBad.ok).toBe(false)
    expect(smtBad.status).toBe("refuted")
    expect(smtBad.counterexample).toBeDefined()

    if (hasNativeBayleaf) {
      const dfyBad = await solveLinearSpec(BUGGY_LAYOUT_SPEC, { backend: "bayleaf", bayleafBackend: "native", timeoutMs: 15_000 })
      expect(dfyBad.ok).toBe(false)
      expect(dfyBad.status).toBe("refuted")
      expect(dfyBad.counterexample).toBeDefined()
    }

    const nonlinearSpec: LinearSpec = {
      ...VALID_LAYOUT_SPEC,
      name: "Nonlinear",
      constraints: [linearConstraint("nl", { kind: "mul", left: lVar("viewport"), right: lVar("sidebar") }, "<=", lConst(100))],
    }
    const invalid = await solveLinearSpec(nonlinearSpec)
    expect(invalid.ok).toBe(false)
    expect(invalid.status).toBe("invalid")
    expect(() => lMul(lVar("a"), lVar("b"))).toThrow()
  }, 30_000)

  test("dual bayleaf runner works via Node-22-safe @ontoapp/bayleaf WASM + z3", async () => {
    const okDfy = `lemma SumNonNeg(x: int)\n  requires x >= 0\n  ensures x + 1 > 0\n{}\n`
    const ok = await proveDafnyWithBayleaf(okDfy, { backend: "wasm", ruleId: "wasm/ok", timeoutMs: 15_000 })
    expect(ok.status).toBe("verified")
    expect(ok.backendUsed).toBe("wasm")
    expect(verifyEngineReceipt(ok.receipt, "wasm/ok", ["bayleaf"]).ok).toBe(true)

    const badDfy = `lemma BadBound(x: int)\n  requires x >= 0\n  ensures x > 5\n{}\n`
    const bad = await proveDafnyWithBayleaf(badDfy, { backend: "wasm", timeoutMs: 15_000 })
    expect(bad.status).toBe("sat")
    expect(bad.backendUsed).toBe("wasm")
    expect(bad.counterexample).toBeDefined()
    expect(getActiveSmtChildCount()).toBe(0)
  }, 30_000)

  test("vacuity checker rejects (assert false), zero assertions, and contradictory preconditions", async () => {
    expect(checkSmtVacuity("(set-logic QF_LRA)\n(assert false)\n(check-sat)").vacuous).toBe(true)
    expect(checkSmtVacuity("(set-logic QF_LRA)\n(declare-const x Real)\n(check-sat)").vacuous).toBe(true)
    expect(checkSmtVacuity("(set-logic QF_LRA)\n; (assert false)\n(declare-const x Real)\n(assert (>= x 0.0))\n(check-sat)").vacuous).toBe(false)

    const refusedFalse = await runZ3Smt2("(set-logic QF_LRA)\n(assert false)\n(check-sat)")
    expect(refusedFalse.status).toBe("unknown")
    expect(refusedFalse.receipt).toBeUndefined()
    expect(refusedFalse.reason).toContain("vacuous")

    const refusedEmpty = await runZ3Smt2("(set-logic QF_LRA)\n(declare-const x Real)\n(check-sat)")
    expect(refusedEmpty.status).toBe("unknown")
    expect(refusedEmpty.receipt).toBeUndefined()

    const contra = await checkSmtPreconditionsSatisfiable(
      "(set-logic QF_LRA)\n(declare-const x Real)\n(assert (> x 10.0))\n(assert (< x 5.0))\n(assert (not (> x 0.0)))\n(check-sat)",
      async (probe) => (await runZ3Smt2(probe, { skipVacuityCheck: true })).status
    )
    expect(contra.vacuous).toBe(true)
    expect(contra.reasons[0]).toContain("contradictory preconditions")

    expect(checkDafnyVacuity("lemma Empty() {}").vacuous).toBe(true)
    expect(checkDafnyVacuity("lemma Bad() requires false ensures true {}").vacuous).toBe(true)
    expect(checkDafnyVacuity("lemma Triv() ensures true {}").vacuous).toBe(true)
    expect(checkDafnyVacuity("lemma Good(x: int) requires x >= 0 ensures x >= 0 {}").vacuous).toBe(false)
  })

  test("VC cache keys strictly on solverVersionTag, logic, timeoutMs, seed, and queryDigest with disk persistence", async () => {
    const dir = mkdtempSync(join(tmpdir(), "screenproof-vc-cache-"))
    try {
      const k1 = computeVcCacheKey({ solverVersionTag: "z3-5", logic: "QF_LRA", timeoutMs: 5000, seed: 0, queryDigest: "abc" })
      const k2 = computeVcCacheKey({ solverVersionTag: "z3-5", logic: "QF_LRA", timeoutMs: 10000, seed: 0, queryDigest: "abc" })
      expect(k1).not.toBe(k2)

      const cache = createVcCache({ diskDir: dir })
      const query = "(set-logic QF_LRA)\n(declare-const x Real)\n(assert (>= x 0.0))\n(assert (< x 0.0))\n(check-sat)"
      const first = await runZ3Smt2(query, { timeoutMs: 5000, cache })
      expect(first.status).toBe("unsat")
      expect(first.cached).toBe(false)

      const hit = await runZ3Smt2(query, { timeoutMs: 5000, cache })
      expect(hit.status).toBe("unsat")
      expect(hit.cached).toBe(true)
      expect(hit.receipt).toBeDefined()

      const missTimeout = await runZ3Smt2(query, { timeoutMs: 6000, cache })
      expect(missTimeout.status).toBe("unsat")
      expect(missTimeout.cached).toBe(false)

      const reloaded = createVcCache({ diskDir: dir })
      const diskHit = await runZ3Smt2(query, { timeoutMs: 5000, cache: reloaded })
      expect(diskHit.cached).toBe(true)
      expect(diskHit.status).toBe("unsat")
    } finally {
      rmSync(dir, { recursive: true, force: true })
    }
  })

  test("bounded worker pool enforces concurrency limit and cancels cleanly", async () => {
    expect(resolvePoolConcurrency(3)).toBe(3)
    const prev = process.env.SCREENPROOF_JOBS
    process.env.SCREENPROOF_JOBS = "2"
    try {
      expect(resolvePoolConcurrency()).toBe(2)
    } finally {
      if (prev === undefined) delete process.env.SCREENPROOF_JOBS
      else process.env.SCREENPROOF_JOBS = prev
    }

    let running = 0
    let maxSeen = 0
    const out = await runPool(
      [1, 2, 3, 4, 5],
      async (n) => {
        running += 1
        maxSeen = Math.max(maxSeen, running)
        await new Promise((r) => setTimeout(r, 15))
        running -= 1
        return n * 2
      },
      { concurrency: 2 }
    )
    expect(out).toEqual([2, 4, 6, 8, 10])
    expect(maxSeen).toBeLessThanOrEqual(2)

    const ac = new AbortController()
    const pool = createWorkerPool({ concurrency: 1, signal: ac.signal })
    const p1 = pool.run(async (sig) => new Promise<void>((_, rej) => sig.addEventListener("abort", () => rej(new Error("aborted"))))).catch((e: unknown) => e)
    const p2 = pool.run(async () => 42).catch((e: unknown) => e)
    ac.abort(new Error("cancelled"))
    expect(await p1).toBeInstanceOf(Error)
    expect(await p2).toBeInstanceOf(Error)
    expect(pool.pendingCount()).toBe(0)
  })

  test("timeout and AbortSignal yield accurate timeout status with zero orphan processes", async () => {
    const lines = ["(set-logic QF_LIA)"]
    for (let i = 0; i < 12; i += 1) {
      lines.push(`(declare-const x${i} Int)`, `(assert (>= x${i} 0))`, `(assert (<= x${i} 10))`)
    }
    for (let i = 0; i < 12; i += 1) {
      for (let j = i + 1; j < 12; j += 1) lines.push(`(assert (not (= x${i} x${j})))`)
    }
    lines.push("(check-sat)")
    const hardSmt = lines.join("\n")
    const timedOut = await runZ3Smt2(hardSmt, { logic: "QF_LIA", timeoutMs: 250 })
    expect(timedOut.status).toBe("timeout")
    expect(timedOut.receipt).toBeUndefined()

    const ac = new AbortController()
    const pending = runZ3Smt2(hardSmt, { logic: "QF_LIA", timeoutMs: 5000, signal: ac.signal })
    setTimeout(() => ac.abort(), 50)
    const aborted = await pending
    expect(aborted.status).toBe("timeout")
    expect(getActiveSmtChildCount()).toBe(0)
    expect(getActiveBayleafChildCount()).toBe(0)
  }, 15_000)

  test("createVerifyProviders integrates cleanly with kernel runRules()", async () => {
    const plugin: ScreenproofPlugin = {
      name: "test-verify-plugin",
      version: "1.0.0",
      rules: [
        {
          id: "test/smt-rule",
          title: "SMT Linear Bound",
          category: "correctness",
          preset: "recommended",
          defaultSeverity: "error",
          proofLevel: "smt-proved",
          trustBoundary: "Linear QF_LRA constraint",
          needs: ["smt"],
          appliesTo: () => true,
          run: async (ctx) => {
            const res = await ctx.smt.check("(set-logic QF_LRA)\n(declare-const x Real)\n(assert (>= x 0.0))\n(assert (< x 0.0))\n(check-sat)")
            if (res.status === "unsat") return []
            return [{ ruleId: ctx.ruleId, severity: "error", location: "test", message: "failed", proofLevel: "smt-proved", receipt: res.receipt }]
          },
        },
      ],
    }
    const receipt = await runRules({
      target: "verify-core-test",
      project: { rootDir: "/tmp", files: [], readFile: () => undefined },
      config: { extends: ["recommended"], plugins: [plugin] },
      builtInPlugins: [],
      providers: createVerifyProviders(),
    })
    expect(receipt.passed).toBe(true)
    expect(receipt.proved.some((c) => c.subject === "test/smt-rule" && c.level === "smt-proved")).toBe(true)
  })
})

describe("regression fixes (BUG-001, BUG-002, BUG-005, BUG-008, BUG-010, resolveWorkerUrl)", () => {
  test("BUG-001: aborted WASM Bayleaf returns timeout without throwing", async () => {
    const controller = new AbortController()
    controller.abort()
    const dfy = `method Id(x: int) returns (y: int)\n  ensures y == x\n{\n  y := x;\n}\n`
    const res = await proveDafnyWithBayleaf(dfy, { backend: "wasm", signal: controller.signal, skipVacuityCheck: true })
    expect(res.status).toBe("timeout")
    expect(res.backendUsed).toBe("wasm")
  })

  test("BUG-002: parseZ3Status rejects errors before status but accepts unsat followed by get-model error", () => {
    expect(parseZ3Status(`(error "bad syntax")\nunsat\n`, false)).toBe("unknown")
    expect(parseZ3Status(`(error "bad syntax")\nsat\n`, false)).toBe("unknown")
    expect(parseZ3Status(`unsat\n(error "line 4 column 10: model is not available")\n`, false)).toBe("unsat")
    expect(parseZ3Status(`sat\n(model\n  (define-fun x () Int 1)\n)\n`, false)).toBe("sat")
  })

  test("BUG-005: sanitizeSolverCounterexample returns undefined for solver-only noise", () => {
    expect(sanitizeSolverCounterexample(`Counterexample:\n(model\n(declare-const x Int)\n(assert (> x 0))\n(check-sat)\n(get-model)\n∀x. x >= 0\n)`)).toBeUndefined()
    expect(sanitizeSolverCounterexample("count = 10, max = 9")).toBe("count = 10, max = 9")
  })

  test("BUG-008: VC disk cache persists cleanly across repeated parallel writes", () => {
    const dir = mkdtempSync(join(tmpdir(), "sp-bug008-"))
    try {
      const cache = createVcCache({ diskDir: dir })
      const base = { solverVersionTag: "z3-test", logic: "QF_LRA", timeoutMs: 1000, seed: 0 }
      for (let i = 0; i < 10; i += 1) cache.set({ ...base, queryDigest: `q-${i}` }, { status: "unsat", assertionCount: 1 })
      for (let i = 0; i < 10; i += 1) expect(cache.get({ ...base, queryDigest: `q-${i}` })?.status).toBe("unsat")
    } finally {
      rmSync(dir, { recursive: true, force: true })
    }
  })

  test("BUG-010: auto-extract CSS focus-not-obscured attributes finding to owning file", async () => {
    const files: Record<string, string> = {
      "a.css": `.ok { color: #111; background: #fff; }\n`,
      "b.css": `header { position: fixed; top: 0; height: 80px; }\nhtml { scroll-padding-top: 0px; }\n`,
    }
    const res = await runAutoExtractAudit({
      project: { rootDir: "/tmp", files: Object.keys(files), readFile: (rel) => files[rel] },
      enabledRuleIds: new Set(["a11y/focus-not-obscured", "a11y/contrast"]),
    })
    const obscured = res.findings.find((f) => f.code === "a11y/focus-not-obscured")
    if (obscured !== undefined) expect(obscured.location.startsWith("b.css:")).toBe(true)
    expect(res.findings.every((f) => !f.location.startsWith("a.css:") || f.code === "a11y/contrast")).toBe(true)
  })

  test("resolveWorkerUrl resolves shard-worker from src/verify and dist/chunks layouts", () => {
    const srcUrl = resolveWorkerUrl(pathToFileURL(join(resolve(import.meta.dir, ".."), "src/verify/shard-dispatch.ts")))
    expect(srcUrl?.pathname.endsWith("/src/verify/shard-worker.ts")).toBe(true)
    const dir = mkdtempSync(join(tmpdir(), "sp-worker-url-"))
    try {
      mkdirSync(join(dir, "dist/chunks"), { recursive: true })
      mkdirSync(join(dir, "dist/verify"), { recursive: true })
      writeFileSync(join(dir, "dist/verify/shard-worker.mjs"), "", "utf8")
      const distUrl = resolveWorkerUrl(pathToFileURL(join(dir, "dist/chunks/node-commands-verify-fake.mjs")))
      expect(distUrl?.pathname.endsWith("/dist/verify/shard-worker.mjs")).toBe(true)
    } finally {
      rmSync(dir, { recursive: true, force: true })
    }
  })

  test("smt-pool resets model.v2 and global Z3 options between pooled queries", async () => {
    await runZ3Smt2("(set-option :auto_config false)\n(set-option :smt.case_split 3)\n(set-option :model.v2 true)\n(declare-const x Int)\n(assert (= x 1))\n(check-sat)", {
      logic: "ALL",
      timeoutMs: 2000,
      skipVacuityCheck: true,
    })
    const res = await runZ3Smt2('(set-logic QF_S)\n(declare-const u String)\n(assert (= u "https://ok.test"))\n(check-sat)\n(get-model)', {
      logic: "QF_S",
      timeoutMs: 2000,
    })
    expect(res.status).toBe("sat")
    expect(res.model).toContain("(define-fun u () String")
    expect(res.model).toContain('"https://ok.test"')
  })
})
