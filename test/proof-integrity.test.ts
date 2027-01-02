// Permanent built-CLI proof-integrity regression suite covering zero contradictions, accurate proofLevel,
// readable counterexamples, catalog completeness, formatting invariants, fail-closed syntax/solver checks,
// and HTTP SSRF bypass soundness.
import { afterEach, describe, expect, test } from "bun:test"
import { spawnSync } from "node:child_process"
import { mkdtempSync, readdirSync, readFileSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { dirname, join, resolve } from "node:path"
import { findRuleById, RULE_CATALOG } from "../src/bin/catalog"
import { dbFrameworkPlugin } from "../src/frameworks/db/plugin"
import { buildSsrfSmt } from "../src/frameworks/http/guards-smt"
import { httpFrameworkPlugin } from "../src/frameworks/http/plugin"
import { nextjsFrameworkPlugin } from "../src/frameworks/nextjs/plugin"
import { receiptCursor, verifyEngineReceipt, type ProofLevel, type VerificationReceipt } from "../src/receipt"
import { getActiveBayleafChildCount, proveDafnyWithBayleaf } from "../src/verify/bayleaf"
import { createVcCache } from "../src/verify/cache"
import { verifyJankDeep } from "../src/verify/deep/jank/index"
import { verifySyncStore } from "../src/verify/deep/react-tree/store-runtime"
import { verifyPingPong } from "../src/verify/deep/react-tree/ping-pong"
import { verifyPermissionXsLeak } from "../src/verify/deep/security/permission-xsleak"
import { findZ3Binary, getActiveSmtChildCount, runZ3Smt2 } from "../src/verify/smt"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny/verify"
import { checkDafnyVacuity } from "../src/verify/vacuity"

const ROOT = resolve(import.meta.dir, "..")
const EXAMPLES = join(ROOT, "examples")
const DIST_CLI = join(ROOT, "dist/bin/screenproof.mjs")
const hasZ3 = findZ3Binary() !== undefined
const tempDirs: string[] = []

const RAW_DAFNY_TOKENS = [
  "StepMonotoneCycle",
  "IsAcyclicFlush",
  "ShouldBailout",
  "EvalDerivedOp",
  "AsyncBoundarySafe",
  "DeliverSignal",
  "unauthWrites ==",
  "effectsApplied ==",
  "leakedOpen =",
] as const

const BANNED_GROUND_LEMMAS = [
  "IsTxClientCallSafe(true)",
  "IsTxClientCallSafe(false)",
  "NoFindThenCreateRace(UnguardedFindThenCreate)",
  "EvalDoubleSend(",
  "IsTxExitSafe(",
  "IsEffectPhaseTracked(AfterAwait)",
  "WatchConverges(true, false)",
  "ServerActionAuthDominatesMutation(StepAction(",
  "ControlFlowNotSwallowed(SwallowsSignal)",
] as const

const makeTempDir = (prefix: string): string => {
  const dir = mkdtempSync(join(tmpdir(), prefix))
  tempDirs.push(dir)
  return dir
}

const runDistCli = (args: readonly string[], env?: NodeJS.ProcessEnv, timeout = 45_000) => {
  const res = spawnSync(process.execPath, [DIST_CLI, ...args], {
    cwd: ROOT,
    encoding: "utf8",
    timeout,
    ...(env !== undefined ? { env } : {}),
  })
  return {
    status: res.status ?? -1,
    stdout: res.stdout ?? "",
    stderr: res.stderr ?? "",
    error: res.error,
  }
}

afterEach(() => {
  for (const dir of tempDirs.splice(0)) rmSync(dir, { recursive: true, force: true })
})

describe("built-CLI proof integrity across examples/", () => {
  let jsonStatus = -1
  let jsonStdout = ""
  let jsonStderr = ""
  let receipt: VerificationReceipt | undefined

  const getExamplesReceipt = (): VerificationReceipt => {
    if (receipt !== undefined) return receipt
    const res = runDistCli(["check", EXAMPLES, "--json", "--no-cache"], undefined, 60_000)
    jsonStatus = res.status
    jsonStdout = res.stdout
    jsonStderr = res.stderr
    expect(res.error).toBeUndefined()
    expect([0, 1]).toContain(res.status)
    const parsed = JSON.parse(res.stdout) as VerificationReceipt
    receipt = parsed
    return parsed
  }

  test("emits zero contradictory proved claims on buggy examples", () => {
    const r = getExamplesReceipt()
    expect(jsonStatus).toBe(1)
    expect(jsonStdout.length).toBeGreaterThan(0)
    expect(jsonStderr).not.toContain("SyntaxError")

    const vlsJankFindings = r.findings.filter((f) => f.location.includes("VirtualListScroller.tsx") && f.code.startsWith("deep/jank"))
    expect(vlsJankFindings.length).toBeGreaterThan(0)
    // The directory name "jank/" is also part of unrelated React subjects.
    const vlsJankProved = r.proved.filter(
      (p) =>
        (p.file?.endsWith("VirtualListScroller.tsx") || p.subject.includes("VirtualListScroller.tsx") || p.property.includes("VirtualListScroller.tsx")) &&
        (p.ruleId?.startsWith("deep/jank/") || /jank|layout|compositor|T_frame/.test(p.property))
    )
    expect(vlsJankProved).toEqual([])

    const escrowFinProved = r.proved.filter(
      (p) => (p.subject.includes("EscrowLedger.ts") || p.detail.includes("EscrowLedger.ts")) && (p.subject.includes("financial-bmc") || p.property.includes("financial-bmc"))
    )
    expect(escrowFinProved).toEqual([])

    const signalFinProved = r.proved.filter(
      (p) =>
        (p.subject.includes("SignalDestructure.tsx") || p.detail.includes("SignalDestructure.tsx")) && (p.subject.includes("financial-bmc") || p.property.includes("financial-bmc"))
    )
    expect(signalFinProved).toEqual([])
  }, 60_000)

  test("backs external-store SMT claims with real engine receipts and excludes ground-constant lemmas", async () => {
    const r = getExamplesReceipt()
    const file = "react/SyncStoreTear.tsx"
    // JSON does not preserve the WeakMap-backed capability. Replay the exact
    // module and authenticate fresh receipts for the same rules and outcomes.
    const cursor = receiptCursor()
    const replay = await verifySyncStore([{ path: file, code: readFileSync(join(EXAMPLES, file), "utf8") }])
    const snapshot = "deep/react/react-sync-store-unstable-snapshot"
    const subscribe = "deep/react/react-sync-store-subscribe-leak"
    const isStore = (id: string) => /^(?:deep\/react\/)?react-sync-store-/.test(id)
    const errors = r.findings.filter((f) => f.level === "smt-proved" && isStore(f.code))
    const claims = r.proved.filter((p) => p.level === "smt-proved" && (isStore(p.ruleId ?? "") || isStore(p.property)))
    expect(errors).toContainEqual(expect.objectContaining({ code: snapshot, location: file + ":29" }))
    expect(claims).toContainEqual(expect.objectContaining({ ruleId: subscribe, file, line: 29 }))
    for (const finding of errors) {
      expect(
        replay.findings.some(
          (f) => "deep/react/" + f.code === finding.code && f.file + ":" + f.line === finding.location && f.level === finding.level && f.counterexample === finding.counterexample
        )
      ).toBe(true)
      const token = replay.receipts.find((x) => x.ruleId === finding.code && x.projection === "violated")
      expect(verifyEngineReceipt(token, finding.code, ["bayleaf"], cursor)).toMatchObject({ ok: true, meta: { status: "verified", projection: "violated" } })
    }
    for (const claim of claims) {
      const rule = claim.ruleId ?? claim.property
      expect(replay.proved).toContainEqual(expect.objectContaining({ ruleId: rule, file: claim.file, line: claim.line, level: claim.level, detail: claim.detail }))
      const token = replay.receipts.find((x) => x.ruleId === rule && x.projection === "holds")
      expect(verifyEngineReceipt(token, rule, ["bayleaf"], cursor)).toMatchObject({ ok: true, meta: { status: "verified", projection: "holds" } })
    }

    const composeDirs = ["nextjs", "http", "db", "prisma", "vue", "svelte", "solid", "angular"]
    const bannedHits: string[] = []
    for (const fw of composeDirs) {
      const src = readFileSync(join(ROOT, "src/frameworks", fw, "compose.ts"), "utf8")
      for (const pat of BANNED_GROUND_LEMMAS) {
        if (src.includes(pat)) bannedHits.push(`${fw}/compose.ts contains banned ground lemma "${pat}"`)
      }
    }
    expect(bannedHits).toEqual([])
  }, 60_000)

  test("emits only human-readable counterexamples without raw Dafny syntax or bogus witnesses", () => {
    const r = getExamplesReceipt()
    const bad: string[] = []
    for (const f of r.findings) {
      const hay = `${f.message}\n${f.counterexample ?? ""}`
      for (const tok of RAW_DAFNY_TOKENS) {
        if (hay.includes(tok)) bad.push(`${f.code}@${f.location}: token "${tok}"`)
      }
      if (hay.includes("a_val=-0.5")) bad.push(`${f.code}@${f.location}: wrong-sort a_val=-0.5`)
      if (hay.includes("tiers.length = tiers.length")) bad.push(`${f.code}@${f.location}: tautology tiers.length = tiers.length`)
    }
    expect(bad).toEqual([])
  }, 60_000)

  test("catalog covers 100% of emitted finding codes and explain exits 0", () => {
    const r = getExamplesReceipt()
    const catalogIds = new Set(RULE_CATALOG.map((entry) => entry.id))
    const uniqueCodes = [...new Set(r.findings.map((f) => f.code))].sort()
    expect(uniqueCodes.length).toBeGreaterThan(0)

    const missing = uniqueCodes.filter((code) => !catalogIds.has(code) || findRuleById(code) === undefined)
    expect(missing).toEqual([])

    for (const code of ["screenproof/effect-command-switch-race", "ts/contract-unavailable", "prove/inconclusive"]) {
      expect(findRuleById(code), `missing in RULE_CATALOG: ${code}`).toBeDefined()
      const exp = runDistCli(["explain", code])
      expect(exp.status, `explain ${code} failed: ${exp.stderr}`).toBe(0)
      expect(exp.stdout).toContain(code)
    }
  }, 60_000)

  test("formatting invariants hold for github, sarif, and verbose outputs", () => {
    const gh = runDistCli(["check", EXAMPLES, "--format", "github", "--no-cache"], undefined, 60_000)
    expect([0, 1]).toContain(gh.status)
    const fileAttrs = [...gh.stdout.matchAll(/\bfile=([^,\s]+)/g)].map((m) => m[1] ?? "")
    expect(fileAttrs.length).toBeGreaterThan(0)
    expect(fileAttrs.filter((val) => val.includes("%3A"))).toEqual([])

    const sarifRes = runDistCli(["check", EXAMPLES, "--format", "sarif", "--no-cache"], undefined, 60_000)
    expect([0, 1]).toContain(sarifRes.status)
    const sarif = JSON.parse(sarifRes.stdout) as {
      runs: Array<{ results: Array<{ ruleId?: string; properties?: { proofLevel?: ProofLevel } }> }>
    }
    const results = sarif.runs[0]?.results ?? []
    expect(results.length).toBeGreaterThan(0)
    const missingProofLevel = results.filter((item) => typeof item.properties?.proofLevel !== "string" || item.properties.proofLevel.length === 0)
    expect(missingProofLevel).toEqual([])

    const verboseRes = runDistCli(["check", EXAMPLES, "--verbose", "--no-cache"], undefined, 60_000)
    expect([0, 1]).toContain(verboseRes.status)
    const verboseOut = `${verboseRes.stdout}\n${verboseRes.stderr}`
    expect(verboseOut).not.toContain("across 0 file(s)")
    const countMatch = /across\s+(\d+)\s+file\(s\)/.exec(verboseOut)
    expect(countMatch).not.toBeNull()
    expect(Number(countMatch?.[1] ?? 0)).toBeGreaterThanOrEqual(30)

    const lowerOut = verboseOut.toLowerCase()
    for (const fw of ["react", "vue", "svelte", "effect", "nextjs", "prisma"]) {
      expect(lowerOut, `missing active framework "${fw}" in verbose output`).toContain(fw)
    }
  }, 180_000)
})

describe("fail-closed syntax and solver checks via built CLI", () => {
  test("unparseable .ts emits core/parse-error with passed=false and exits 1 (even without --strict)", () => {
    const dir = makeTempDir("sp-pi-parse-")
    writeFileSync(join(dir, "broken.ts"), "export function broken((a: number, b: { return a +\n", "utf8")

    const defaultRes = runDistCli(["check", dir, "--json", "--no-cache"])
    expect(defaultRes.status).toBe(1)
    const defaultParsed = JSON.parse(defaultRes.stdout) as VerificationReceipt
    expect(defaultParsed.passed).toBe(false)
    expect(defaultParsed.inconclusive).toBe(true)
    expect(defaultParsed.findings.some((f) => f.code === "core/parse-error" && f.severity === "inconclusive")).toBe(true)
    expect(defaultParsed.proved.some((p) => p.level === "oracle-checked")).toBe(false)

    const strictRes = runDistCli(["check", dir, "--strict", "--json", "--no-cache"])
    expect(strictRes.status).toBe(1)
    const parsed = JSON.parse(strictRes.stdout) as VerificationReceipt
    expect(parsed.passed).toBe(false)
    expect(parsed.inconclusive).toBe(true)
    expect(parsed.findings.some((f) => f.code === "core/parse-error" && f.severity === "inconclusive")).toBe(true)
    expect(parsed.proved.some((p) => p.level === "oracle-checked")).toBe(false)
  }, 30_000)

  test("prove and check --strict fail closed with inconclusive exit 3 when Z3 and Bayleaf are missing", () => {
    const dir = makeTempDir("sp-pi-nosolver-")
    const escrowContract = readFileSync(join(EXAMPLES, "typescript/EscrowSplitContracts.ts"), "utf8")
    const tabMachine = readFileSync(join(EXAMPLES, "machines/TabSelection.ts"), "utf8")
    writeFileSync(join(dir, "TabSelection.ts"), tabMachine, "utf8")

    const isolatedEnv: NodeJS.ProcessEnv = {
      ...process.env,
      PATH: "",
      Z3_PATH: "/nonexistent/z3",
      BAYLEAF_PATH: "/nonexistent/bayleaf",
      BAYLEAF_NATIVE_ADDON_PATH: "/nonexistent/bayleaf.node",
    }

    for (const cmd of ["prove", "check"]) {
      const result = runDistCli([cmd, dir, "--strict", "--json", "--no-cache"], isolatedEnv)
      expect(result.status).toBe(3)
      const receipt = JSON.parse(result.stdout) as VerificationReceipt
      expect(receipt.inconclusive).toBe(true)
      expect(receipt.findings).toContainEqual(expect.objectContaining({ location: "TabSelection.ts", severity: "inconclusive" }))
      expect(receipt.proved.some((c) => c.subject === "TabSelection.ts")).toBe(false)
    }

    // An independent concrete Float64 counterexample still fails the run
    // when the machine proof and other contract remain undecided.
    writeFileSync(join(dir, "EscrowSplitContracts.ts"), escrowContract, "utf8")
    for (const cmd of ["prove", "check"]) {
      const result = runDistCli([cmd, dir, "--strict", "--json", "--no-cache"], isolatedEnv)
      expect(result.status).toBe(1)
      const receipt = JSON.parse(result.stdout) as VerificationReceipt
      expect(receipt.passed).toBe(false)
      expect(receipt.inconclusive).toBe(true)
      expect(receipt.findings).toContainEqual(expect.objectContaining({ location: "TabSelection.ts", severity: "inconclusive" }))
      expect(receipt.findings).toContainEqual(expect.objectContaining({ location: "EscrowSplitContracts.ts:9", severity: "inconclusive", code: "ts/contract-error" }))
      expect(receipt.findings).toContainEqual(
        expect.objectContaining({
          location: "EscrowSplitContracts.ts:18",
          severity: "error",
          code: "ts/contract-violation",
          level: "property-checked",
          counterexample: expect.stringContaining("totalCents = 1, result = 0"),
        })
      )
      expect(receipt.proved.some((c) => c.level === "smt-proved")).toBe(false)
    }
  }, 45_000)

  test("zero-install check passes without z3 or bayleaf on PATH and direct calls avoid child processes", async () => {
    const dir = makeTempDir("sp-pi-zero-")
    writeFileSync(join(dir, "EscrowSplitContracts.ts"), readFileSync(join(EXAMPLES, "typescript/EscrowSplitContracts.ts"), "utf8"), "utf8")
    writeFileSync(join(dir, "TabSelection.ts"), readFileSync(join(EXAMPLES, "machines/TabSelection.ts"), "utf8"), "utf8")

    const res = runDistCli(["check", dir, "--json", "--no-cache"], { ...process.env, PATH: dirname(process.execPath), Z3_PATH: "", BAYLEAF_PATH: "" }, 45_000)
    expect([0, 1]).toContain(res.status)
    const parsed = JSON.parse(res.stdout) as VerificationReceipt
    expect(parsed.findings.some((f) => f.severity === "inconclusive" && /unavailable|not found|z3|bayleaf/i.test(f.message))).toBe(false)
    expect(parsed.proved.some((p) => p.level === "smt-proved") || parsed.findings.some((f) => f.level === "smt-proved")).toBe(true)

    const dafnyRes = await proveDafnyWithBayleaf("lemma AddOne(x: int)\n  requires x >= 0\n  ensures x + 1 > x\n{}\n", { timeoutMs: 5000 })
    expect(dafnyRes.status).toBe("verified")
    expect(getActiveBayleafChildCount()).toBe(0)

    const beforeSmt = getActiveSmtChildCount()
    const smtRes = await runZ3Smt2("(set-logic QF_LIA)\n(declare-const x Int)\n(assert (> x 0))\n(assert (not (>= x 1)))\n(check-sat)\n", { logic: "QF_LIA", timeoutMs: 5000 })
    expect(smtRes.status).toBe("unsat")
    expect(getActiveSmtChildCount()).toBeLessThanOrEqual(beforeSmt)
  }, 45_000)
})

describe("http/guards-smt real bypass check", () => {
  test("never claims smt-proved safe on !url.includes('attacker.test') or userinfo spoofing https://trusted.com@evil.com", async () => {
    const code = [
      'import express from "express"',
      "const app = express()",
      'app.get("/proxy-includes", async (req, res) => {',
      '  const url = String(req.query.url ?? "")',
      '  if (!url.includes("attacker.test")) {',
      "    const r = await fetch(url)",
      "    return res.send(await r.text())",
      "  }",
      '  return res.status(400).send("blocked")',
      "})",
      'app.get("/proxy-userinfo", async (req, res) => {',
      '  const url = String(req.query.url ?? "")',
      '  if (url.startsWith("https://trusted.com")) {',
      "    const r = await fetch(url)",
      "    return res.send(await r.text())",
      "  }",
      '  return res.status(400).send("blocked")',
      "})",
      "",
    ].join("\n")

    const out = await httpFrameworkPlugin.verify({
      codeFiles: [{ path: "src/routes.ts", code }],
      tsxFiles: [],
      allProjectPaths: ["src/routes.ts"],
    })

    const ssrfProvedSafe = out.proved.filter((p) => p.level === "smt-proved" && p.property.includes("ssrf"))
    expect(ssrfProvedSafe).toEqual([])
    const ssrfFindings = out.findings.filter((f) => f.code === "http/ssrf-url-bypass")
    expect(ssrfFindings.length).toBeGreaterThanOrEqual(2)

    if (hasZ3) {
      const notIncQuery = buildSsrfSmt([{ kind: "notIncludes", value: "attacker.test" }])
      const notIncRes = await runZ3Smt2(notIncQuery, { logic: "QF_S", ruleId: "http/ssrf-url-bypass", timeoutMs: 4000 })
      expect(notIncRes.status).toBe("sat")

      const userinfoQuery = buildSsrfSmt([{ kind: "startsWith", value: "https://trusted.com" }])
      const userinfoRes = await runZ3Smt2(userinfoQuery, { logic: "QF_S", ruleId: "http/ssrf-url-bypass", timeoutMs: 4000 })
      expect(userinfoRes.status).toBe("sat")

      const spoof = new URL("https://trusted.com@evil.com")
      expect(spoof.hostname).toBe("evil.com")
      expect("https://trusted.com@evil.com".startsWith("https://trusted.com")).toBe(true)
      expect("https://trusted.com@evil.com".includes("attacker.test")).toBe(false)
    }
  }, 30_000)
})

const collectTextFiles = (target: string, out: string[]): void => {
  const entries = readdirSync(target, { withFileTypes: true })
  for (const entry of entries) {
    const full = join(target, entry.name)
    if (entry.isDirectory()) collectTextFiles(full, out)
    else if (/\.(ts|tsx|mts|cts|md|dfy|json|mjs|sh)$/.test(entry.name)) out.push(full)
  }
}

describe("feedback probe regressions (auth, TOCTOU, ping-pong, jank, cache, vacuity, line numbers, terminology)", () => {
  test("Probe 1: Next.js Server Action/RSC and Express/Hono auth dominance", async () => {
    const nextRes = await nextjsFrameworkPlugin.verify({
      codeFiles: [
        {
          path: "app/noop.ts",
          code: `"use server"\n/** @screenproof-persistence */ declare const prisma: any\nasync function auth() {}\nexport async function a(id: string) { await auth(); await prisma.billing.update({ where: { id }, data: { paid: true } }) }`,
        },
        {
          path: "app/unchecked.ts",
          code: `"use server"\n/** @screenproof-persistence */ declare const prisma: any\nexport async function b(id: string) { await auth(); await prisma.user.delete({ where: { id } }) }`,
        },
        {
          path: "app/safe.ts",
          code: `"use server"\n/** @screenproof-persistence */ declare const prisma: any\ndeclare function loadPrincipal(): Promise<{admin:boolean} | null>\nexport async function c(id: string) { const who = await loadPrincipal(); if (who === null || !who.admin) throw new Error("forbidden"); await prisma.audit.create({ data: { id } }) }`,
        },
      ],
      tsxFiles: [],
      allProjectPaths: ["app/noop.ts", "app/unchecked.ts", "app/safe.ts"],
      options: { authFunctions: ["loadPrincipal"] },
    })
    expect(nextRes.findings.some((f) => f.location.startsWith("app/noop.ts"))).toBe(true)
    expect(nextRes.findings.some((f) => f.location.startsWith("app/unchecked.ts"))).toBe(true)
    expect(nextRes.findings.some((f) => f.location.startsWith("app/safe.ts"))).toBe(false)
    expect(nextRes.proved.some((p) => p.ruleId === "nextjs/server-action-auth" && p.file === "app/safe.ts" && p.level === "smt-proved")).toBe(true)

    const rscBad = await verifyPermissionXsLeak([
      {
        path: "app/admin/page.tsx",
        code: `async function auth() {}\nexport async function AdminPage() { await auth(); const rows = await prisma.auditLog.findMany(); return <AdminGuard>{rows}</AdminGuard> }`,
      },
    ])
    expect(rscBad.ok).toBe(false)
    expect(rscBad.findings.some((f) => f.code === "perm/client-only-guard" && f.level === "smt-proved")).toBe(true)

    const rscSafe = await verifyPermissionXsLeak([
      {
        path: "app/admin/page.tsx",
        code: `export async function AdminPage() { const who = await getSession(); if (who === null || !who.admin) throw new Error("forbidden"); const rows = await prisma.auditLog.findMany(); return <AdminGuard>{rows}</AdminGuard> }`,
      },
    ])
    expect(rscSafe.ok).toBe(true)
    expect(rscSafe.proofLevel).toBe("smt-proved")

    const httpRes = await httpFrameworkPlugin.verify({
      codeFiles: [
        {
          path: "src/express.ts",
          code: `import express from "express"\n/** @screenproof-persistence */ declare const db: any\n/** @screenproof-auth */ declare function validateSession(token: string): Promise<void>\nconst app = express()\nfunction authMiddleware(req: any, res: any, next: any) { next() }\napp.post("/bad", authMiddleware, async (req, res) => { await db.item.create({ data: req.body }); res.json({ ok: true }) })\nasync function verifyCaller(req: any) { if (!req.headers.authorization) throw new Error("401"); await validateSession(req.headers.authorization) }\napp.post("/good", async (req, res) => { await verifyCaller(req); await db.item.create({ data: req.body }); res.json({ ok: true }) })`,
        },
        {
          path: "src/hono.ts",
          code: `import { Hono } from "hono"\n/** @screenproof-persistence */ declare const db: any\nconst app = new Hono()\nasync function authMiddleware(c: any, next: any) { await next() }\napp.post("/hono-bad", authMiddleware, async (c) => { await db.item.create({ data: {} }); return c.json({ ok: true }) })`,
        },
      ],
      tsxFiles: [],
      allProjectPaths: ["src/express.ts", "src/hono.ts"],
    })
    expect(httpRes.findings.some((f) => f.code === "http/unauthenticated-mutation" && f.location.startsWith("src/express.ts"))).toBe(true)
    expect(httpRes.findings.some((f) => f.code === "http/unauthenticated-mutation" && f.location.startsWith("src/hono.ts"))).toBe(true)
    expect(httpRes.proved.some((p) => p.ruleId === "http/unauthenticated-mutation" && p.file === "src/express.ts" && p.level === "smt-proved")).toBe(true)
  }, 45_000)

  test("Probe 2: bare prisma.$transaction flagged with real Z3 witness; Serializable proved unsat", async () => {
    const body = `async (tx) => { const w = await tx.wallet.findUnique({ where: { userId } }); if (!w || w.balance < amount) throw new Error("insufficient"); await tx.wallet.update({ where: { userId }, data: { balance: { decrement: amount } } }) }`
    const dbRes = await dbFrameworkPlugin.verify({
      codeFiles: [
        {
          path: "src/bad.ts",
          code: `import { PrismaClient } from "@prisma/client"\nconst prisma = new PrismaClient()\nexport async function bad(userId: string, amount: number) { return prisma.$transaction(${body}) }`,
        },
        {
          path: "src/good.ts",
          code: `import { PrismaClient } from "@prisma/client"\nconst prisma = new PrismaClient()\nexport async function good(userId: string, amount: number) { return prisma.$transaction(${body}, { isolationLevel: "Serializable" }) }`,
        },
      ],
      tsxFiles: [],
      allProjectPaths: ["src/bad.ts", "src/good.ts"],
    })
    const bad = dbRes.findings.find((f) => f.code === "db/toctou-double-spend" && f.location.startsWith("src/bad.ts"))
    expect(bad?.level).toBe("smt-proved")
    expect(bad?.counterexample).toMatch(/balance\s*=\s*\d+/)
    expect(bad?.counterexample ?? "").not.toContain("Initial balance 100")
    expect(dbRes.findings.some((f) => f.location.startsWith("src/good.ts"))).toBe(false)
    expect(dbRes.proved.some((p) => p.ruleId === "db/toctou-double-spend" && p.level === "smt-proved")).toBe(true)
  }, 30_000)

  test("Probe 3: guarded ping-pong proved smt-proved; helper-cloned ping-pong caught", async () => {
    const cursor = receiptCursor()
    const guarded = await verifyPingPong([
      {
        path: "SearchPage.tsx",
        code: `import { useState } from "react"\nimport { FilterBar } from "./FilterBar"\nexport function SearchPage() { const [filters, setFilters] = useState({ page: 1 }); return <FilterBar filters={filters} onChange={(next) => setFilters({ ...next })} /> }`,
      },
      {
        path: "FilterBar.tsx",
        code: `import { useEffect } from "react"\nexport function FilterBar({ filters, onChange }: any) { useEffect(() => { if (filters.page !== 1) onChange({ ...filters, page: 1 }) }, [filters, onChange]); return null }`,
      },
    ])
    expect(guarded.ok).toBe(true)
    expect(guarded.proofLevel).toBe("smt-proved")
    expect(guarded.findings).toHaveLength(0)
    expect(verifyEngineReceipt(guarded.receipts[0], "deep/react/react-tree-ping-pong-divergence", ["smt"], cursor)).toMatchObject({ ok: true, meta: { status: "unsat" } })

    const cloned = await verifyPingPong([
      {
        path: "SearchPage.tsx",
        code: `import { useState } from "react"\nimport { FilterBar } from "./FilterBar"\nconst clone = (o: any) => ({ ...o })\nexport function SearchPage() { const [filters, setFilters] = useState({ page: 1 }); return <FilterBar filters={filters} onChange={(next) => setFilters(clone(next))} /> }`,
      },
      {
        path: "FilterBar.tsx",
        code: `import { useEffect } from "react"\nconst clone = (o: any) => ({ ...o })\nexport function FilterBar({ filters, onChange }: any) { useEffect(() => { onChange(clone(filters)) }, [filters, onChange]); return null }`,
      },
    ])
    expect(cloned.ok).toBe(false)
    expect(cloned.findings.some((f) => f.code === "react-tree-ping-pong-divergence")).toBe(true)
    expect(cloned.proved).toEqual([])
  }, 30_000)

  test("Probe 7: zero jank proved claims on non-UI analyzer files", async () => {
    const rel = "src/frameworks/svelte/extract.ts"
    const report = await verifyJankDeep(readFileSync(join(ROOT, rel), "utf8"), rel)
    expect(report.proved).toEqual([])
    expect(report.findings).toEqual([])
  }, 20_000)

  test("Probe 8: VcCache members, expect-false vacuity, Escrow line 18, and terminology scan", async () => {
    const cache = createVcCache()
    const key = { solverVersionTag: "v1", logic: "dafny", timeoutMs: 5000, seed: 0, queryDigest: "members-check" }
    const members = [{ name: "M1", kind: "method", outcome: "Correct" as const }]
    cache.set(key, { status: "verified", members })
    expect(cache.get(key)?.members).toEqual(members)

    const vac = checkDafnyVacuity("method M() ensures true { expect false; }")
    expect(vac.vacuous).toBe(true)
    expect(vac.reasons.some((r) => r.includes("expect"))).toBe(true)

    const escrowPath = join(EXAMPLES, "typescript/EscrowSplitContracts.ts")
    const escrowRes = await verifyTsModuleWithBayleaf(readFileSync(escrowPath, "utf8"), { filePath: "EscrowSplitContracts.ts", resolveImports: false, timeoutMs: 15_000 })
    expect(escrowRes.status).toBe("sat")
    const escrowFinding = escrowRes.findings.find((f) => f.ruleId === "ts/contract-violation")
    expect(escrowFinding?.line).toBe(18)

    const bannedRe = new RegExp(`h${"onest"}`, "i")
    const roots = ["src", "docs", "specs", "skill", "scripts", "examples", "test"]
    const files: string[] = [join(ROOT, "README.md")]
    for (const r of roots) collectTextFiles(join(ROOT, r), files)
    const hits: string[] = []
    for (const f of files) {
      if (bannedRe.test(readFileSync(f, "utf8"))) hits.push(f)
    }
    expect(hits).toEqual([])
  }, 30_000)
})
