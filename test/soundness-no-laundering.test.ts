import { describe, expect, test } from "bun:test"
import { buildToctouSmt2 } from "../src/frameworks/db/compose"
import { buildPrismaRaceSmt2 } from "../src/frameworks/prisma/compose"
import { nextjsFrameworkPlugin } from "../src/frameworks/nextjs/plugin"
import { buildHttpBatchModule, verifyHttpObligationsWithBayleaf } from "../src/frameworks/http/compose"
import { verifyEffectCommandWithBayleaf } from "../src/frameworks/effect/compose"
import { lowerExactMachineToDafny, verifyExactMachineWithBayleaf } from "../src/frameworks/exact/compose"
import { verifyPingPong } from "../src/verify/deep/react-tree/ping-pong"
import { createPluginAst } from "../src/plugins/ast"
import { runZ3Smt2 } from "../src/verify/smt"
import { createVcCache } from "../src/verify/cache"
import { findBayleafBinary } from "../src/verify/bayleaf"
import { stripDafnyComments, stripSmtCommentsAndStrings } from "../src/verify/vacuity"

const hasNativeBayleaf = findBayleafBinary() !== undefined
const describeProofs = hasNativeBayleaf ? describe : describe.skip
const stripSmt = (s: string): string => stripSmtCommentsAndStrings(s).replace(/\s+/g, " ").trim()
const stripDfy = (s: string): string => stripDafnyComments(s).replace(/\s+/g, " ").trim()

describe("soundness anti-laundering mutation invariants", () => {
  test("db/toctou-double-spend lowers WHERE/lock facts into distinct SMT2 and flips Z3", async () => {
    const safeSmt = buildToctouSmt2({
      readField: "balance",
      checkOp: "<",
      checkRhs: { kind: "param", name: "amount" },
      writeOp: "sub",
      writeOperand: { kind: "param", name: "amount" },
      whereGuard: { op: ">=", rhsKind: "param", rhsName: "amount" },
      hasRowLockSqlLiteral: false,
      hasSerializableTx: false,
      hasOptimisticVersionWhere: false,
    })
    const zeroGuardSmt = buildToctouSmt2({
      readField: "balance",
      checkOp: "<",
      checkRhs: { kind: "param", name: "amount" },
      writeOp: "sub",
      writeOperand: { kind: "param", name: "amount" },
      whereGuard: { op: ">=", rhsKind: "literal", rhsValue: 0 },
      hasRowLockSqlLiteral: false,
      hasSerializableTx: false,
      hasOptimisticVersionWhere: false,
    })
    expect(stripSmt(safeSmt)).not.toBe(stripSmt(zeroGuardSmt))
    const [safeRes, badRes] = await Promise.all([
      runZ3Smt2(safeSmt, { logic: "QF_LIA", ruleId: "db/toctou-double-spend" }),
      runZ3Smt2(zeroGuardSmt, { logic: "QF_LIA", ruleId: "db/toctou-double-spend" }),
    ])
    expect(safeRes.status).toBe("unsat")
    expect(badRes.status).toBe("sat")
  })

  test("prisma/find-then-create-race lowers catch code & action into distinct SMT2 and flips Z3", async () => {
    const base = {
      model: "user",
      findMethod: "findUnique",
      findVar: "existing",
      findWhereKeys: ["email"],
      createDataKeys: ["email"],
      isUpsert: false,
      inTransaction: false,
      txIsolation: "none" as const,
      findUsesTxClient: false,
      createUsesTxClient: false,
      guardChecksAbsent: true,
    }
    const safeSmt = buildPrismaRaceSmt2({
      ...base,
      catchInfo: { present: true, catchParam: "e", checksCodeEq: true, comparedCode: "P2002", recoveryAction: "return", fallsThroughToRethrow: false },
    })
    const rethrowSmt = buildPrismaRaceSmt2({
      ...base,
      catchInfo: { present: true, catchParam: "e", checksCodeEq: true, comparedCode: "P2002", recoveryAction: "rethrow", fallsThroughToRethrow: false },
    })
    expect(stripSmt(safeSmt)).not.toBe(stripSmt(rethrowSmt))
    const [safeRes, badRes] = await Promise.all([
      runZ3Smt2(safeSmt, { logic: "QF_LIA", ruleId: "prisma/find-then-create-race" }),
      runZ3Smt2(rethrowSmt, { logic: "QF_LIA", ruleId: "prisma/find-then-create-race" }),
    ])
    expect(safeRes.status).toBe("unsat")
    expect(badRes.status).toBe("sat")
  })

  test("nextjs enforces three-valued auth semantics (unknown -> inconclusive, never proved)", async () => {
    const prelude = `"use server"
/** @screenproof-persistence */ declare const db: { inv: { update(data: unknown): Promise<void> } }`
    const role = `declare function getSession(): Promise<{ user?: { role: string } } | null>
export async function act(id: string) {
  const s = await getSession()
  if (s?.user?.role !== "admin") return
  await db.inv.update({ where: { id }, data: { ok: true } })
}`
    const codeFiles = [
      {
        path: "app/flags.ts",
        code: `${prelude}
declare function fetchFeatureFlags(): Promise<boolean>
export async function act(id: string) { const ok = await fetchFeatureFlags(); if (!ok) throw new Error("off"); await db.inv.update({ where: { id }, data: { ok: true } }) }`,
      },
      { path: "app/unknown.ts", code: `${prelude}\n${role}` },
      { path: "app/unconditional.ts", code: `${prelude}\n${role.replace('if (s?.user?.role !== "admin") return', "void s")}` },
      { path: "app/role.ts", code: `${prelude}\n/** @screenproof-identity */ ${role}` },
    ]
    const res = await nextjsFrameworkPlugin.verify({ codeFiles, tsxFiles: [], allProjectPaths: codeFiles.map((f) => f.path) })
    for (const path of ["app/flags.ts", "app/unknown.ts"]) {
      const finding = res.findings.find((f) => f.location.startsWith(path) && f.code === "nextjs/server-action-auth")
      expect(finding?.severity).toBe("inconclusive")
      expect(finding?.level).toBeUndefined()
    }
    const unguarded = res.findings.find((f) => f.location.startsWith("app/unconditional.ts"))
    expect(unguarded).toMatchObject({ code: "nextjs/server-action-auth", severity: "error", level: "smt-proved" })
    expect(unguarded?.counterexample).toContain("db.inv.update begins without verified caller identity")
    expect(res.findings.some((f) => f.location.startsWith("app/role.ts"))).toBe(false)
    expect(res.proved.filter((p) => p.ruleId === "nextjs/server-action-auth")).toMatchObject([{ subject: "act", file: "app/role.ts", level: "smt-proved" }])
  })

  test("react ping-pong catches joint oscillation and Object.fromEntries while proving symbolic clamp", async () => {
    const osc = await verifyPingPong([
      {
        path: "Osc.tsx",
        code: `import React, { useEffect, useState } from "react"
export const Page = () => {
  const [f, setF] = useState({ page: 1 })
  return <Bar f={f} onChange={(n: any) => setF({ ...n })} />
}
export const Bar = ({ f, onChange }: any) => {
  useEffect(() => { if (f.page === 1) onChange({ ...f, page: 2 }) }, [f, onChange])
  useEffect(() => { if (f.page === 2) onChange({ ...f, page: 1 }) }, [f, onChange])
  return <div>{f.page}</div>
}`,
      },
    ])
    expect(osc.ok).toBe(false)
    expect(osc.findings[0]?.level).toBe("smt-proved")

    const clamp = await verifyPingPong([
      {
        path: "Clamp.tsx",
        code: `import React, { useEffect, useState } from "react"
export const Page = ({ totalPages }: { totalPages: number }) => {
  const [f, setF] = useState({ page: 9 })
  return <Bar f={f} totalPages={totalPages} onChange={(n: any) => setF({ ...n })} />
}
export const Bar = ({ f, totalPages, onChange }: any) => {
  useEffect(() => { if (f.page > totalPages) onChange({ ...f, page: totalPages }) }, [f, totalPages, onChange])
  return <div>{f.page}</div>
}`,
      },
    ])
    expect(clamp.ok).toBe(true)
    expect(clamp.proofLevel).toBe("smt-proved")
  })

  test("http inconclusive guard skips Bayleaf lemma and emits no fake level/witness", async () => {
    const ob = {
      ruleId: "http/ssrf-url-bypass" as const,
      file: "src/proxy.ts",
      line: 10,
      symbol: "targetUrl",
      safe: false,
      inconclusive: true,
      message: "Z3 returned unknown.",
    }
    expect(buildHttpBatchModule("HttpIncTest", [ob])).not.toContain("Verify_0_SsrfGuard")
    const out = await verifyHttpObligationsWithBayleaf([ob])
    expect(out.findings).toHaveLength(1)
    expect(out.findings[0]?.severity).toBe("inconclusive")
    expect(out.findings[0]?.level).toBeUndefined()
    expect(out.findings[0]?.counterexample).toBeUndefined()
  })

  test("symbolic-cfg lowers loops and ternaries with explicit branches (never flattened)", async () => {
    const ast = await createPluginAst(
      "loop.ts",
      `function h(db: any, req: any) {
  for (let i = 0; i < 1; i++) { if (false) { requireAuth(); } db.write(); }
  const y = req.ok ? requireAuth() : null;
  db.write();
}`
    )
    const fn = ast.findFunctions()[0]
    expect(fn?.body).toBeDefined()
    const cfg = ast.lowerCfg(fn!.body!, {
      classifyNode: (ts, sf, n) => {
        if (!ts.isCallExpression(n)) return []
        const t = n.expression.getText(sf)
        if (t === "requireAuth") return [{ kind: "event", event: "auth-check", line: ast.lineOf(n), label: t }]
        if (t === "db.write") return [{ kind: "event", event: "db-write", line: ast.lineOf(n), label: t }]
        return []
      },
    })
    expect(cfg.branches.length).toBeGreaterThanOrEqual(2)
    expect(cfg.stmts.some((s) => s.kind === "if")).toBe(true)
  })

  describeProofs("effect & exact Dafny mutation invariants", () => {
    const cache = createVcCache()

    test("effect command admission depends on the dispatcher even with an interrupt in the body", async () => {
      const opts = { backend: "native" as const, cache }
      const legacy = await verifyEffectCommandWithBayleaf({ id: "save", concurrency: "switch", cancelsInFlight: true }, opts)
      expect(legacy.result.status).toBe("unknown")
      const command = {
        id: "save",
        concurrency: "switch",
        steps: [
          { kind: "fork", scoped: false, daemon: false, line: 1, op: "Effect.fork" },
          { kind: "interrupt", line: 2, op: "Fiber.interrupt" },
        ],
      } as const
      const bodyOnly = await verifyEffectCommandWithBayleaf(command, opts)
      expect(bodyOnly.result.status).toBe("unknown")
      expect(bodyOnly.diagnostic?.severity).toBe("inconclusive")
      expect(bodyOnly.dafnySource).toBeUndefined()
      const group = { grouped: true, groupFields: ["record"] }
      const ok = await verifyEffectCommandWithBayleaf({ ...command, dispatcher: { ...group, mode: "switch" } }, opts)
      const bad = await verifyEffectCommandWithBayleaf({ ...command, dispatcher: { ...group, mode: "concurrent" } }, opts)
      expect(ok.dafnySource).toContain("DecideUISubmit(UISwitch, UserGroupKey(a) == UserGroupKey(b)")
      expect(bad.dafnySource).toContain("DecideUISubmit(UIConcurrent, UserGroupKey(a) == UserGroupKey(b)")
      expect(stripDfy(ok.dafnySource!)).not.toBe(stripDfy(bad.dafnySource!))
      expect(ok.result.status).toBe("proved")
      expect(ok.result.level).toBe("smt-proved")
      expect(bad.result.status).toBe("refuted")
    }, 60_000)

    test("exact lowers real UserStepCmd with symbolic authorized bool", async () => {
      const base = {
        name: "Submit",
        states: ["idle", "loading", "ready"],
        initial: "idle",
        events: ["SUBMIT", "OK"],
        terminalStates: ["ready"],
        errorStates: [],
      }
      const guarded = {
        ...base,
        transitions: [
          { id: "t1", from: "idle", event: "SUBMIT", to: "loading", emitsCmd: true, authorized: true, hasAuthGuard: true, cmdKind: "SendRequest" as const },
          { id: "t2", from: "loading", event: "OK", to: "ready", guardMatchesPending: true, cmdKind: "none" as const },
        ],
      }
      const unguarded = {
        ...base,
        transitions: [
          { id: "t1", from: "idle", event: "SUBMIT", to: "loading", emitsCmd: true, cmdKind: "SendRequest" as const },
          { id: "t2", from: "loading", event: "OK", to: "ready", guardMatchesPending: true, cmdKind: "none" as const },
        ],
      }
      const dfyOk = lowerExactMachineToDafny(guarded)
      const dfyBad = lowerExactMachineToDafny(unguarded)
      expect(stripDfy(dfyOk)).not.toBe(stripDfy(dfyBad))
      const [resOk, resBad] = await Promise.all([
        verifyExactMachineWithBayleaf(guarded, { backend: "native", cache }),
        verifyExactMachineWithBayleaf(unguarded, { backend: "native", cache }),
      ])
      expect(resOk.result.status).toBe("proved")
      expect(resBad.result.status).toBe("refuted")
    }, 60_000)
  })
})
