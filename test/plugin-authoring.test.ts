import { describe, expect, test } from "bun:test"
import {
  add,
  bind,
  compileObligation,
  createSourceProject,
  definePlugin,
  defineRule,
  defineSourceRule,
  exploreModel,
  flag,
  ge,
  gt,
  layout,
  lt,
  runPlugin,
  variable,
  type SourceEngine,
} from "../src/authoring/index"

const retry = (engine: Extract<SourceEngine, "z3" | "bayleaf">) =>
  definePlugin({
    name: "acme",
    version: "1.0.0",
    rules: [
      defineSourceRule({
        id: "acme/retry-floor",
        title: "The initial delay must be positive.",
        engine,
        trustBoundary: "Exact safe-integer options on calls to the imported retry function.",
        async check({ calls, prove }) {
          for (const call of await calls({ from: "@acme/retry", name: "retry" })) prove(call, gt(await call.integer(0, "baseMs"), 0))
        },
      }),
    ],
  })
const target = (source: string) => ({ "app.ts": "import {retry as attempt} from '@acme/retry';\n" + source })

describe("compiler-backed authoring API", () => {
  for (const engine of ["z3", "bayleaf"] as const) {
    test(
      engine + " decides the lowered values and returns a replayed refutation",
      async () => {
        const plugin = retry(engine)
        const safe = await runPlugin(plugin, target("const wait=5; const run=attempt; run({baseMs: wait * 2 - 8});"))
        expect(safe.findings).toEqual([])
        expect(safe.proved).toMatchObject([{ subject: "acme/retry-floor", level: "smt-proved" }])
        const bad = await runPlugin(plugin, target("const wait=4; const run=attempt; run({baseMs: wait * 2 - 8});"))
        expect(bad.proved).toEqual([])
        expect(bad.findings).toMatchObject([{ code: "acme/retry-floor", location: "app.ts:2", level: "smt-proved", severity: "error" }])
        expect(bad.findings[0]?.counterexample).toContain(" = 0")
      },
      20000
    )
    test(
      engine + " checks both symbolic branch outcomes and replays the selected arm",
      async () => {
        const report = await runPlugin(retry(engine), target("function f(slow:boolean) { attempt({baseMs:slow ? 420 : -3}) }"))
        expect(report.proved).toEqual([])
        expect(report.findings[0]?.severity).toBe("error")
        expect(report.findings[0]?.counterexample).toContain(" = false")
        expect(report.findings[0]?.counterexample).toContain(" = -3")
      },
      20000
    )
  }

  test("immutable aliases and named re-exports preserve binding. Types, shadows and decoys do not match", async () => {
    const report = await runPlugin(retry("z3"), {
      "api.ts": "export {retry as backoff} from '@acme/retry'",
      "use.ts": `import * as api from "./api.js"
        const { backoff: retry }=api
        const k = 0
        const opts = {baseMs: k}
        retry(opts)
        function f(retry:(opts:object)=>void){ retry({baseMs:0}) }
        // retry({baseMs:0})
        const text = "retry({baseMs:0})"
        other.retry({baseMs:-4})
      `,
      "type.ts": "import type {retry} from '@acme/retry'; retry({baseMs:-2})",
    })
    expect(report.findings).toMatchObject([{ location: "use.ts:5", severity: "error" }])
    const untouched = await runPlugin(retry("z3"), target("const f = {attempt:()=>{}}; f.attempt()"))
    expect(untouched.proved).toEqual([])
    expect(untouched.findings).toEqual([])
  })

  test("unsupported siblings, escapes, mutation, syntax and non-integer operations cannot pass", async () => {
    const report = await runPlugin(retry("z3"), {
      ...target(`attempt({baseMs:4});
       const opts={baseMs:0}; opts.baseMs=5; attempt(opts)
       const dynamic=unknown(); attempt({baseMs:dynamic})
       attempt({baseMs:0.1})
       attempt({baseMs:9007199254740991+1-1})
       attempt({baseMs:0,...dynamic})
       const obj = {baseMs:0}; send(obj); attempt(obj)
      `),
      "syntax.ts": "function (",
    })
    expect(report.proved).toEqual([])
    expect(report.findings.map((d) => d.severity)).toEqual(Array.from({ length: 7 }, () => "inconclusive"))
  })

  test("the same typed terms target both engines, preserve operators and block identifier injection", () => {
    const a = variable("x) (assert false) (")
    const x = bind("value", add(a, 3))
    const result = compileObligation({ assume: [ge(a, 0)], ensure: gt(x, 2) })
    if (!result.ok) throw new Error(result.reason)
    expect(result.smt2).toContain("(assert (= spb0 (+ spv0 3)))")
    expect(result.smt2).toContain("(assert (not (> spb0 2)))")
    expect(result.dafny).toContain("requires spb0 == (spv0 + 3)")
    expect(result.dafny).toContain("ensures (spb0 > 2)")
    expect(result.smt2).not.toContain("assert false")
    expect(compileObligation({ assume: [flag("x")], ensure: gt(variable("x"), 0) }).ok).toBe(false)
  })

  test("a contradictory path cannot manufacture a proof", async () => {
    const plugin = definePlugin({
      name: "arith",
      version: "1",
      rules: (["bayleaf", "z3"] as const).map((engine) =>
        defineSourceRule({
          id: "a/" + engine,
          engine,
          title: "strict bound",
          trustBoundary: "mathematical integers",
          async check(c) {
            const n = variable("n")
            c.prove("x.ts:1", { assume: [ge(n, 2), lt(n, 1)], ensure: gt(n, 100) })
          },
        })
      ),
    })
    const report = await runPlugin(plugin, { "x.ts": "export const x = 1" })
    expect(report.proved).toHaveLength(0)
    expect(report.findings.map((f) => f.severity)).toEqual(["inconclusive", "inconclusive"])
  })

  test("actual TS symbols, CFG edges and data-flow facts refer to the same parse", async () => {
    const project = await createSourceProject({ rootDir: ".", files: ["a.ts"], readFile: () => "async function f(x:boolean){if(x) return await g(); return 3}" })
    const fn = project.files[0]!.findFunctions()[0]!.node
    expect(project.getSourceFile("a.ts")).toBe(fn.getSourceFile())
    const flow = await project.flow(fn)
    expect(flow.graph.blocks.flatMap((b) => b.succs.map((s) => s.kind))).toContain("false")
    expect(flow.facts.reachable.has(flow.graph.entryId)).toBe(true)
    expect(await project.flow(fn)).toBe(flow)
  })

  test("finite exploration owns state identity, cap, counterexample, and proof", async () => {
    const system = (end: number) => ({ initial: 0, next: (state: number) => [{ event: "inc", state: Math.min(end, state + 1) }], invariant: (s: number) => s < 3 })
    expect(exploreModel(system(3), 5).trace?.map((step) => step.state)).toEqual([0, 1, 2, 3])
    expect(exploreModel(system(2), 2).status).toBe("inconclusive")
    const plugin = definePlugin({
      name: "states",
      version: "1",
      rules: [
        defineSourceRule({
          id: "state/count",
          title: "All counters below three",
          engine: "model-checker",
          trustBoundary: "reachable integers",
          async check({ check, expect }) {
            expect("counter.ts", check.explore(system(2)))
          },
        }),
      ],
    })
    expect((await runPlugin(plugin, { "counter.ts": "export {}" })).proved[0]?.level).toBe("model-checked")
  })

  test("affine constraints and observations have distinct trust boundaries", async () => {
    const plugin = definePlugin({
      name: "box",
      version: "1",
      rules: [
        defineSourceRule({
          id: "box/contain",
          title: "Width fits",
          engine: "interval",
          trustBoundary: "rational widths",
          async check({ check, expect }) {
            expect(
              "box.ts",
              check.linear({
                name: "bounds",
                logic: "QF_LRA",
                variables: [{ name: "w", min: 0, max: 10 }],
                constraints: [],
                property: layout.linearConstraint("limit", layout.lVar("w"), "<=", layout.lConst(10)),
              })
            )
          },
        }),
        defineRule({
          id: "box/fake",
          title: "self reported",
          category: "correctness",
          preset: "recommended",
          needs: ["model-checker"],
          proofLevel: "model-checked",
          trustBoundary: "none",
          defaultSeverity: "error",
          appliesTo: () => true,
          async run(ctx) {
            ctx.modelChecker.record("made up", 1)
            return []
          },
        }),
      ],
    })
    const report = await runPlugin(plugin, { "box.ts": "export {}" })
    expect(report.proved.map((c) => c.subject)).toEqual(["box/contain"])
    expect(report.trustBoundary.some((t) => t.surface === "box/fake")).toBe(true)
  })
})
