// Mutation tests verifying all 6 symbolic-reactive Dafny lowerings reflect real AST/CFG order and flip Bayleaf verdicts.
import { describe, expect, test } from "bun:test"
import * as ts from "../src/lang/ts"
import { buildAngularBatchModule } from "../src/frameworks/angular/compose"
import { buildSolidBatchModule } from "../src/frameworks/solid/compose"
import { buildSvelteBatchModule } from "../src/frameworks/svelte/compose"
import { buildVueBatchModule, verifyVueObligationsWithBayleaf } from "../src/frameworks/vue/compose"
import { extractVueObligationsFromCodeFile } from "../src/frameworks/vue/extract"
import { proveDafnyWithBayleaf } from "../src/verify/bayleaf"
import { createVcCache } from "../src/verify/cache"
import { verifyTransitionsSuspense } from "../src/verify/deep/react-tree"
import { proveAgainstFrameworkKernel } from "../src/verify/kernel-compose"
import {
  buildSymbolicReactiveModule,
  emitAsyncBoundaryMethod,
  emitAsyncRaceMethod,
  emitCleanupBalanceMethod,
  emitPurityCfgMethod,
  emitReactiveCycleMethod,
  emitTransitionCfgMethod,
} from "../src/verify/symbolic-reactive"

const stripComments = (dfy: string): string => dfy.replace(/\/\/[^\n]*/g, "").trim()

const outcomesByShortName = (members: readonly { readonly name: string; readonly outcome: string }[]): ReadonlyMap<string, string> =>
  new Map(members.map((m) => [m.name.replace(/^[^.]+\./, ""), m.outcome]))

describe("symbolic-reactive mutation tests (no hardcoded traces, counts, or boolean wrappers)", () => {
  const cache = createVcCache()

  test("emitted Dafny excludes banned hardcoded traces, js-computed counts, and boolean stubs", () => {
    const mod = buildSymbolicReactiveModule("AntiShortcut", [
      emitReactiveCycleMethod({
        id: "C1",
        nodes: ["a", "b"],
        edges: [
          { from: "a", to: "b" },
          { from: "b", to: "a" },
        ],
      }),
      emitAsyncRaceMethod({ id: "R1", writeTarget: "x", awaitCount: 1, hasCleanup: false, hasAbortCheck: false, hasEpochCheck: false, flattenOp: "MergeMap" }),
      emitAsyncRaceMethod({
        id: "R2",
        writeTarget: "x",
        awaitCount: 1,
        hasCleanup: true,
        hasAbortCheck: false,
        hasEpochCheck: false,
        steps: [{ kind: "register-cleanup" }, { kind: "await" }, { kind: "write" }],
      }),
      emitCleanupBalanceMethod({ id: "K1", resource: "r", branches: [{ label: "b", acquires: true, disposes: true, ops: ["acquire", "acquire", "dispose"] }] }),
      emitPurityCfgMethod({
        id: "P1",
        subject: "m",
        branches: [{ label: "b", reads: 1, writes: 3, ops: [{ kind: "read" }, { kind: "write" }, { kind: "write" }, { kind: "write" }] }],
      }),
      emitAsyncBoundaryMethod({
        id: "B1",
        subject: "s",
        branches: [{ label: "b", preAwaitReads: 1, postAwaitReads: 0, postAwaitCleanup: false, ops: ["read", "await"] }],
      }),
      emitTransitionCfgMethod({
        id: "T1",
        subject: "Comp",
        branches: [{ label: "ok", steps: ["AwaitBoundary", "RewrapTransitionWrite"] }],
      }),
    ])
    expect(mod).not.toContain("[Emit, Emit, Complete(1), Complete(0)]")
    expect(mod).not.toContain("var rewrapped: bool := true;")
    expect(mod).not.toContain("var noop: bool := true;")
    expect(mod).not.toContain("hasSyncCleanup")
    expect(mod).not.toContain("safeReads")
    expect(mod).not.toContain("writes := writes + 3;")
    expect(mod).not.toContain("writes := writes + 0;")
    expect(mod).toContain("trace: seq<FlattenEvent>")
    expect(mod.match(/writes := writes \+ 1;/g)?.length).toBe(3)
    expect(mod.match(/activeCount := activeCount \+ 1;/g)?.length).toBe(4) // 2 acquires * (mount + remount)
    expect(mod).toContain("inTransition := prevTrans_0_1;")
  })

  test("emitReactiveCycleMethod lowers edges directly and flips across acyclic, 3-node cycle, untracked, and partial guard", async () => {
    const acyclic = emitReactiveCycleMethod({
      id: "G",
      nodes: ["a", "b", "c"],
      edges: [
        { from: "a", to: "b" },
        { from: "b", to: "c" },
      ],
    })
    const cycle3 = emitReactiveCycleMethod({
      id: "G",
      nodes: ["a", "b", "c"],
      edges: [
        { from: "a", to: "b" },
        { from: "b", to: "c" },
        { from: "c", to: "a" },
      ],
    })
    const untracked = emitReactiveCycleMethod({
      id: "G",
      nodes: ["a", "b", "c"],
      edges: [
        { from: "a", to: "b" },
        { from: "b", to: "c" },
        { from: "c", to: "a", untracked: true },
      ],
    })
    const partialGuard = emitReactiveCycleMethod({
      id: "G",
      nodes: ["a", "b"],
      edges: [
        { from: "a", to: "b", guarded: true },
        { from: "b", to: "a", guarded: false },
      ],
    })
    const fullGuard = emitReactiveCycleMethod({
      id: "G",
      nodes: ["a", "b"],
      edges: [
        { from: "a", to: "b", guarded: true, guard: [{ lhs: "a", op: "==", rhs: { kind: "int", value: 1 } }], update: { kind: "int-const", value: 2 } },
        { from: "b", to: "a", guarded: true, guard: [{ lhs: "b", op: "==", rhs: { kind: "int", value: 1 } }], update: { kind: "int-const", value: 2 } },
      ],
    })
    const unmodeledGuard = emitReactiveCycleMethod({
      id: "G",
      nodes: ["a", "b"],
      edges: [
        { from: "a", to: "b", guarded: true },
        { from: "b", to: "a", guarded: true },
      ],
    })

    expect(stripComments(acyclic)).not.toBe(stripComments(cycle3))
    expect(stripComments(cycle3)).not.toBe(stripComments(untracked))
    expect(stripComments(partialGuard)).not.toBe(stripComments(fullGuard))

    const mod = buildSymbolicReactiveModule("CycleMut", [
      acyclic.replace("method G(", "method Acyclic("),
      cycle3.replace("method G(", "method Cycle3("),
      untracked.replace("method G(", "method Untracked("),
      partialGuard.replace("method G(", "method PartialGuard("),
      fullGuard.replace("method G(", "method FullGuard("),
      unmodeledGuard.replace("method G(", "method UnmodeledGuard("),
      emitReactiveCycleMethod({ id: "SelfBad", nodes: ["a"], edges: [{ from: "a", to: "a" }] }),
      emitReactiveCycleMethod({ id: "SelfUnmodeled", nodes: ["a"], edges: [{ from: "a", to: "a", guarded: true }] }),
      emitReactiveCycleMethod({
        id: "SelfGood",
        nodes: ["a"],
        edges: [{ from: "a", to: "a", guarded: true, guard: [{ lhs: "a", op: "<", rhs: { kind: "int", value: 10 } }], update: { kind: "int-delta", value: 1 } }],
      }),
    ])
    const res = await proveDafnyWithBayleaf(mod, { fileName: "CycleMut.dfy", ruleId: "test/cycle-mut", timeoutMs: 25_000 })
    const out = outcomesByShortName(res.members)
    expect(out.get("Acyclic")).toBe("Correct")
    expect(out.get("Untracked")).toBe("Correct")
    expect(out.get("FullGuard")).toBe("Correct")
    expect(out.get("SelfGood")).toBe("Correct")
    expect(out.get("Cycle3")).toBe("Errors")
    expect(out.get("PartialGuard")).toBe("Errors")
    expect(out.get("UnmodeledGuard")).toBe("Errors")
    expect(out.get("SelfUnmodeled")).toBe("Errors")
    expect(out.get("SelfBad")).toBe("Errors")
  }, 45_000)

  test("emitAsyncRaceMethod lowers arbitrary RxJS FlattenEvent traces and concrete event order", async () => {
    const userSrc = `module FlattenMut {
  import opened AngularSignalsRxKernel
${[
  emitAsyncRaceMethod({ id: "Sw", writeTarget: "r", awaitCount: 1, hasCleanup: true, hasAbortCheck: false, hasEpochCheck: false, flattenOp: "SwitchMap" }),
  emitAsyncRaceMethod({ id: "Cc", writeTarget: "r", awaitCount: 1, hasCleanup: false, hasAbortCheck: false, hasEpochCheck: true, flattenOp: "ConcatMap" }),
  emitAsyncRaceMethod({ id: "Ex", writeTarget: "r", awaitCount: 1, hasCleanup: false, hasAbortCheck: false, hasEpochCheck: true, flattenOp: "ExhaustMap" }),
  emitAsyncRaceMethod({ id: "Mg", writeTarget: "r", awaitCount: 1, hasCleanup: false, hasAbortCheck: false, hasEpochCheck: false, flattenOp: "MergeMap" }),
  emitAsyncRaceMethod({
    id: "MgInOrder",
    writeTarget: "r",
    awaitCount: 1,
    hasCleanup: false,
    hasAbortCheck: false,
    hasEpochCheck: false,
    flattenOp: "MergeMap",
    flattenEvents: [{ kind: "Emit" }, { kind: "Emit" }, { kind: "Complete", reqId: 0 }, { kind: "Complete", reqId: 1 }],
  }),
  emitAsyncRaceMethod({
    id: "MgOutOfOrder",
    writeTarget: "r",
    awaitCount: 1,
    hasCleanup: false,
    hasAbortCheck: false,
    hasEpochCheck: false,
    flattenOp: "MergeMap",
    flattenEvents: [{ kind: "Emit" }, { kind: "Emit" }, { kind: "Complete", reqId: 1 }, { kind: "Complete", reqId: 0 }],
  }),
].join("\n\n")}
}`
    const res = await proveAgainstFrameworkKernel({
      kernelId: "angular/SignalsRxKernel",
      userModuleName: "FlattenMut",
      userModuleSource: userSrc,
      fileName: "FlattenMut.dfy",
      ruleId: "test/flatten-mut",
      timeoutMs: 25_000,
    })
    const out = outcomesByShortName(res.members)
    expect(out.get("Sw")).toBe("Correct")
    expect(out.get("Cc")).toBe("Correct")
    expect(out.get("Ex")).toBe("Correct")
    expect(out.get("Mg")).toBe("Errors")
    expect(out.get("MgInOrder")).toBe("Correct")
    expect(out.get("MgOutOfOrder")).toBe("Errors")
  }, 45_000)

  test("step-order mutations flip emitAsyncRaceMethod, emitCleanupBalanceMethod, emitPurityCfgMethod, emitAsyncBoundaryMethod, and emitTransitionCfgMethod", async () => {
    const raceGood = emitAsyncRaceMethod({
      id: "RaceGood",
      writeTarget: "d",
      awaitCount: 1,
      hasCleanup: true,
      hasAbortCheck: false,
      hasEpochCheck: false,
      steps: [{ kind: "register-cleanup" }, { kind: "await" }, { kind: "write" }],
    })
    const raceBad = emitAsyncRaceMethod({
      id: "RaceBad",
      writeTarget: "d",
      awaitCount: 1,
      hasCleanup: true,
      hasAbortCheck: false,
      hasEpochCheck: false,
      steps: [{ kind: "await" }, { kind: "register-cleanup" }, { kind: "write" }],
    })
    const cleanGood = emitCleanupBalanceMethod({ id: "CleanGood", resource: "r", branches: [{ label: "b", acquires: true, disposes: true, ops: ["acquire", "dispose"] }] })
    const cleanDoubleAcq = emitCleanupBalanceMethod({
      id: "CleanDoubleAcq",
      resource: "r",
      branches: [{ label: "b", acquires: true, disposes: true, ops: ["acquire", "acquire", "dispose"] }],
    })
    const cleanAsyncDisp = emitCleanupBalanceMethod({
      id: "CleanAsyncDisp",
      resource: "r",
      branches: [{ label: "b", acquires: true, disposes: true, ops: ["acquire", "await", "dispose"] }],
    })
    const cleanDisposeFirst = emitCleanupBalanceMethod({
      id: "CleanDisposeFirst",
      resource: "r",
      branches: [{ label: "b", acquires: true, disposes: true, ops: ["dispose", "acquire"] }],
    })
    const pureGood = emitPurityCfgMethod({ id: "PureGood", subject: "m", branches: [{ label: "b", reads: 2, writes: 0, ops: [{ kind: "read" }, { kind: "read" }] }] })
    const pureBad = emitPurityCfgMethod({
      id: "PureBad",
      subject: "m",
      branches: [{ label: "b", reads: 1, writes: 1, ops: [{ kind: "read" }, { kind: "write" }] }],
    })
    const boundGood = emitAsyncBoundaryMethod({
      id: "BoundGood",
      subject: "s",
      branches: [{ label: "b", preAwaitReads: 1, postAwaitReads: 0, postAwaitCleanup: false, ops: ["read", "cleanup", "await"] }],
    })
    const boundBadRead = emitAsyncBoundaryMethod({
      id: "BoundBadRead",
      subject: "s",
      branches: [{ label: "b", preAwaitReads: 0, postAwaitReads: 1, postAwaitCleanup: false, ops: ["await", "read"] }],
    })
    const boundBadHook = emitAsyncBoundaryMethod({
      id: "BoundBadHook",
      subject: "s",
      branches: [{ label: "b", preAwaitReads: 0, postAwaitReads: 0, postAwaitCleanup: false, ops: ["read", "await", "hook"] }],
    })
    const transGood = emitTransitionCfgMethod({ id: "TransGood", subject: "E", branches: [{ label: "b", steps: ["AwaitBoundary", "RewrapTransitionWrite"] }] })
    const transEscapeAfterRewrap = emitTransitionCfgMethod({
      id: "TransEscape",
      subject: "E",
      branches: [{ label: "b", steps: ["AwaitBoundary", "RewrapTransitionWrite", "SyncWrite"] }],
    })

    expect(stripComments(raceGood.replace("RaceGood", "X"))).not.toBe(stripComments(raceBad.replace("RaceBad", "X")))
    expect(stripComments(boundGood.replace("BoundGood", "X"))).not.toBe(stripComments(boundBadRead.replace("BoundBadRead", "X")))
    expect(stripComments(transGood.replace("TransGood", "X"))).not.toBe(stripComments(transEscapeAfterRewrap.replace("TransEscape", "X")))

    const mod = buildSymbolicReactiveModule("OrderMut", [
      raceGood,
      raceBad,
      cleanGood,
      cleanDoubleAcq,
      cleanAsyncDisp,
      cleanDisposeFirst,
      pureGood,
      pureBad,
      boundGood,
      boundBadRead,
      boundBadHook,
      transGood,
      transEscapeAfterRewrap,
    ])
    const res = await proveDafnyWithBayleaf(mod, { fileName: "OrderMut.dfy", ruleId: "test/order-mut", timeoutMs: 25_000 })
    const out = outcomesByShortName(res.members)
    for (const ok of ["RaceGood", "CleanGood", "PureGood", "BoundGood", "TransGood"]) expect(out.get(ok), ok).toBe("Correct")
    for (const bad of ["RaceBad", "CleanDoubleAcq", "CleanAsyncDisp", "CleanDisposeFirst", "PureBad", "BoundBadRead", "BoundBadHook", "TransEscape"])
      expect(out.get(bad), bad).toBe("Errors")
  }, 45_000)

  test("Vue end-to-end: cleanup guards after suspension block older requests only on their actual paths", async () => {
    const check = async (guardAfterWrite: boolean) => {
      const guard = "if (controller.signal.aborted) return"
      const write = "shown.value = String(response.status)"
      const code = `import { ref, watch } from "vue"
const source = ref(0)
const shown = ref("")
watch(source, async (value, old, cleanup) => {
  const controller = new AbortController()
  cleanup(() => controller.abort())
  const response = await fetch("/synthetic", { signal: controller.signal })
  ${guardAfterWrite ? write + "; " + guard : guard + "; " + write}
})`
      return await extractVueObligationsFromCodeFile(ts, undefined, "Watch.ts", code)
    }
    const good = await verifyVueObligationsWithBayleaf(await check(false), { cache, timeoutMs: 25_000 })
    const bad = await verifyVueObligationsWithBayleaf(await check(true), { cache, timeoutMs: 25_000 })
    const rule = "vue/watch-async-stale-race"
    expect(good.proved.find((p) => p.ruleId === rule)?.level).toBe("model-checked")
    expect(bad.findings.find((f) => f.code === rule)).toMatchObject({ severity: "error", level: "model-checked", counterexample: expect.stringContaining("newer run") })
  }, 45_000)

  test("React transitions-suspense end-to-end: bare setState after startTransition in same if block flips verdict", async () => {
    const code = `import { startTransition, useState } from "react"
declare const save: () => Promise<{ ok: boolean; msg: string }>
export function Editor() {
  const [, setStatus] = useState("idle")
  const [, setError] = useState("")
  const submit = () => startTransition(async () => {
    const res = await save()
    if (res.ok) {
      startTransition(() => setStatus("saved"))
      setError(res.msg)
    }
  })
  return <button onClick={submit}>Save</button>
}`
    const bad = await verifyTransitionsSuspense([{ path: "MixedIf.tsx", code }], { cache })
    expect(bad.ok).toBe(false)
    expect(bad.findings.find((f) => f.code === "react-transition-post-await-scope-loss")?.level).toBe("smt-proved")
  }, 45_000)

  test("framework composers do not fabricate Dafny when real AST branch/graph metadata is missing", () => {
    const vueDfy = buildVueBatchModule("V", [{ ruleId: "vue/computed-impure-write", file: "a.ts", line: 1, subject: "c", safe: true, message: "ok" }])
    expect(vueDfy).not.toContain("method Obl_")

    const angDfy = buildAngularBatchModule("A", [
      { ruleId: "angular/effect-signal-cycle", kind: "effect", file: "a.ts", line: 1, symbol: "x", safe: false, detail: "bad" },
      { ruleId: "angular/unbounded-mergemap-state-race", kind: "flatten", file: "a.ts", line: 2, symbol: "m", safe: false, detail: "bad" },
    ])
    expect(angDfy).not.toContain("method Ob0_effect")
    expect(angDfy).not.toContain("method Ob1_flatten")

    const solidDfy = buildSolidBatchModule([
      { id: "m1", ruleId: "solid/memo-impure-write", kind: "memo-purity", ok: false, file: "a.tsx", line: 1, symbol: "m", detailKind: "impure-memo", detail: "bad" },
    ]).source
    expect(solidDfy).not.toContain("method Check_0")

    const svelteDfy = buildSvelteBatchModule([
      {
        id: "s1",
        ruleId: "svelte/derived-impure-write",
        file: "a.svelte.ts",
        line: 1,
        status: "violation",
        subject: "x",
        message: "bad",
        detail: { kind: "derived-purity", writesCount: 1 },
      },
    ]).source
    expect(svelteDfy).not.toContain("method Check_1_")
  })
})
