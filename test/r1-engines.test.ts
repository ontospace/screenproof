import { describe, expect, test } from "bun:test"
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { delimiter, join, resolve } from "node:path"
import { existsSync } from "node:fs"
import { spawnSync } from "node:child_process"
import { pickFrameworkCounterexample } from "../src/frameworks/ce-clean"
import { effectFrameworkPlugin } from "../src/frameworks/effect/plugin"
import { extractHttpGuardObligations } from "../src/frameworks/http/guards"
import { buildSsrfSmt } from "../src/frameworks/http/guards-smt"
import { vueFrameworkPlugin } from "../src/frameworks/vue/plugin"
import { verifyJankDeep } from "../src/verify/deep/jank/index"
import { verifyFinancialBmc } from "../src/verify/deep/systems/financial-bmc"
import { verifySystemsDeep } from "../src/verify/deep/systems/index"
import { runDeepAudit } from "../src/verify/deep-audit"
import { verifyProject } from "../src/verify/runner"
import { findZ3Binary, runZ3Smt2 } from "../src/verify/smt"
import { loadTypeScript } from "../src/verify/ast-utils"
import type { VerificationReceipt } from "../src/receipt"

const ROOT = resolve(import.meta.dir, "..")
const EXAMPLES = join(ROOT, "examples")
const SRC_CLI = join(ROOT, "src/bin/screenproof.ts")
const hasZ3 = findZ3Binary() !== undefined

const RAW_DAFNY_TOKENS = [
  "StepMonotoneCycle",
  "IsAcyclicFlush",
  "ShouldBailout",
  "EvalDerivedOp",
  "AsyncBoundarySafe",
  "DeliverSignal",
  "CleanupContractSafe",
  "unauthWrites ==",
  "effectsApplied ==",
  "leakedOpen =",
  "queryAfterTerminal =",
]

describe("R1 engine accuracy fixes", () => {
  test("jank does not emit contradictory proved claims and deduplicates WAAPI warnings", async () => {
    const file = join(EXAMPLES, "jank/VirtualListScroller.tsx")
    const src = readFileSync(file, "utf8")
    const report = await verifyJankDeep(src, "jank/VirtualListScroller.tsx")

    expect(report.layoutThrash.ok).toBe(false)
    expect(report.proved.some((p) => p.property.includes("no loop-carried forced synchronous layout"))).toBe(false)
    if (!report.compositorAnimation.ok) {
      expect(report.proved.some((p) => p.property.includes("compositor-safe animations"))).toBe(false)
    }
    if (report.frameBudget.thresholdN !== undefined || !report.frameBudget.ok) {
      expect(report.proved.some((p) => p.property.includes("T_frame(N)"))).toBe(false)
    }

    const waapiLeftWarnings = report.compositorAnimation.findings.filter((f) => f.code === "layout-triggering-animation" && f.property === "left" && f.line === 17)
    expect(waapiLeftWarnings.length).toBe(1)
  })

  test("verifyProject emits inconclusive core/parse-error on unparseable TS and never labels static checks oracle-checked", async () => {
    const dir = mkdtempSync(join(tmpdir(), "sp-r1-parse-"))
    try {
      writeFileSync(join(dir, "broken.ts"), "export function broken((a: number, b: { return a +\n", "utf8")
      const res = await verifyProject({ dir, noCache: true, skipSmt: true })
      expect(res.inconclusive).toBe(true)
      expect(res.receipt.findings.some((f) => f.code === "core/parse-error" && f.severity === "inconclusive")).toBe(true)
      expect(res.receipt.proved.some((p) => p.level === "oracle-checked")).toBe(false)
    } finally {
      rmSync(dir, { recursive: true, force: true })
    }

    const cleanDir = mkdtempSync(join(tmpdir(), "sp-r1-clean-"))
    try {
      writeFileSync(join(cleanDir, "App.tsx"), "export const App = () => <button type='button'>Hi</button>\n", "utf8")
      const res = await verifyProject({
        dir: cleanDir,
        noCache: true,
        skipSmt: true,
        statechart: {
          id: "demo",
          initial: "idle",
          nodes: [{ id: "idle", kind: "atomic", isTerminal: true }],
          transitions: [],
        },
      })
      const scClaim = res.receipt.proved.find((p) => p.subject === "statechart:demo")
      const jsxClaim = res.receipt.proved.find((p) => p.subject === "jsx-audit")
      expect(scClaim?.level).toBe("model-checked")
      expect(jsxClaim?.level).toBe("ast-pattern")
    } finally {
      rmSync(cleanDir, { recursive: true, force: true })
    }
  })

  test("effect plugin suppresses contradictory revoked dead-end statechart error and uses real file paths in location", async () => {
    const path = "effect/InfiniteFeed.ts"
    const code = readFileSync(join(EXAMPLES, path), "utf8")
    const out = await effectFrameworkPlugin.verify({
      codeFiles: [{ path, code }],
      tsxFiles: [],
      allProjectPaths: [path],
    })
    expect(out.findings.some((f) => f.code === "screenproof/effect-stream-revocation-not-terminal")).toBe(true)
    expect(out.findings.some((f) => f.code === "screenproof/effect-stream-statechart" && f.message.includes('Atomic state "revoked"'))).toBe(false)
    for (const f of out.findings) {
      expect(f.location).not.toContain(":activity-feed")
      expect(f.location).not.toContain(":notifications")
      expect(f.location.startsWith(`${path}`)).toBe(true)
    }
  })

  test("http/guards-smt models URL authority without hard-coded attacker.test or bogus backslash escaping and flags ssrf-trick", async () => {
    const smt = buildSsrfSmt([{ kind: "notIncludes", value: "attacker.test" }])
    expect(smt).not.toContain('= host "attacker.test"')
    expect(smt).not.toContain(".attacker.test")
    const escaped = buildSsrfSmt([{ kind: "includes", value: "a\\b" }])
    expect(escaped).toContain('"a\\b"')
    expect(escaped).not.toContain('"a\\\\b"')

    if (hasZ3) {
      const res = await runZ3Smt2(smt, { logic: "QF_S", ruleId: "test/ssrf", timeoutMs: 4000 })
      expect(res.status).toBe("sat")

      const ts = await loadTypeScript()
      expect(ts).toBeDefined()
      const trick = [
        'import express from "express"',
        "const app = express()",
        'app.get("/fetch", async (req, res) => {',
        '  const targetUrl = String(req.query.url ?? "")',
        '  if (targetUrl.includes("attacker.test")) return res.status(400).send("blocked")',
        "  const upstream = await fetch(targetUrl)",
        "  return res.send(await upstream.text())",
        "})",
      ].join("\n")
      const sf = ts!.createSourceFile("ssrf.ts", trick, ts!.ScriptTarget.ES2024, true, ts!.ScriptKind.TS)
      const obs = await extractHttpGuardObligations(ts!, sf, "ssrf.ts", { timeoutMs: 4000 })
      expect(obs.some((o) => o.ruleId === "http/ssrf-url-bypass" && !o.safe)).toBe(true)
    }
  })

  test("financial-crdt respects string field sort and financial-bmc avoids bogus proved claims and hardcoded float text", async () => {
    if (hasZ3) {
      const checkoutPath = join(EXAMPLES, "typescript/CheckoutPricingCrdt.ts")
      const checkoutSrc = readFileSync(checkoutPath, "utf8")
      const rep = await verifyFinancialBmc({ source: checkoutSrc, fileName: "typescript/CheckoutPricingCrdt.ts" })
      const crdt = rep.findings.find((f) => f.code === "crdt-merge-non-commutative")
      expect(crdt).toBeDefined()
      expect(crdt?.counterexample ?? "").not.toMatch(/a_val=-?\d/)
      const flt = rep.findings.find((f) => f.code === "financial-float-arithmetic")
      expect(flt).toBeDefined()
      expect(flt?.counterexample ?? "").not.toContain("0.1 + 0.2 === 0.30000000000000004")
    }

    const unrelated = "export class BaseLedger { name = 'demo' }\nexport const count = 1\n"
    const sysRep = await verifySystemsDeep({ source: unrelated, fileName: "unrelated.ts" })
    expect(sysRep.proved).not.toContain("financial-bmc")
  })

  test("deep-audit suppresses Skipped trustBoundary notes for engines that ran on another file", async () => {
    const files: Readonly<Record<string, string>> = {
      "a.ts": "export const plain = 1\n",
      "b.ts": readFileSync(join(EXAMPLES, "typescript/CheckoutPricingCrdt.ts"), "utf8"),
      "c.tsx": readFileSync(join(EXAMPLES, "typescript/ResponsiveHeader.tsx"), "utf8"),
    }
    const audit = await runDeepAudit({
      project: {
        rootDir: "/tmp",
        files: Object.keys(files),
        readFile: (rel) => files[rel],
      },
      skipSmt: false,
      timeoutMs: 4000,
    })
    const skippedCss = audit.trustBoundary.some((t) => t.surface === "symbolic-css" && t.reason.startsWith("Skipped ("))
    const skippedFin = audit.trustBoundary.some((t) => t.surface === "financial-bmc" && t.reason.startsWith("Skipped ("))
    expect(skippedCss).toBe(false)
    expect(skippedFin).toBe(false)
  })

  test("WatchAsyncLeak.vue does not falsely report watch-cycle-divergence on line 21", async () => {
    const rel = "vue/WatchAsyncLeak.vue"
    const code = readFileSync(join(EXAMPLES, rel), "utf8")
    const out = await vueFrameworkPlugin.verify({
      project: {
        rootDir: EXAMPLES,
        files: [rel],
        readFile: (p) => (p === rel ? code : undefined),
      },
      codeFiles: [],
      tsxFiles: [],
      allProjectPaths: [rel],
    })
    expect(out.findings.some((f) => f.code === "vue/watch-cycle-divergence" && f.location.endsWith(":21"))).toBe(false)
    expect(out.findings.some((f) => f.code === "vue/watch-cycle-divergence")).toBe(true)
    for (const f of out.findings) {
      expect(["smt-proved", "static-ir-proved"]).toContain(f.level ?? "")
      for (const tok of RAW_DAFNY_TOKENS) {
        expect(f.message).not.toContain(tok)
        expect(f.counterexample ?? "").not.toContain(tok)
      }
    }
  })

  test("ce-clean rejects raw Dafny tokens and strips native bayleaf safely without silent drop", () => {
    expect(pickFrameworkCounterexample("StepMonotoneCycle(x, limit, false) != x", "Clean prose.")).toBe("Clean prose.")
    expect(pickFrameworkCounterexample("Value balance is -40 after two concurrent spends.", "Fallback.")).toBe("Value balance is -40 after two concurrent spends.")

    const filteredPath = (process.env.PATH ?? "")
      .split(delimiter)
      .filter((dir) => dir.length > 0 && !existsSync(join(dir, "bayleaf")))
      .join(delimiter)
    const res = spawnSync(process.execPath, [SRC_CLI, "check", join(EXAMPLES, "exact"), "--json", "--no-cache"], {
      cwd: ROOT,
      encoding: "utf8",
      timeout: 25_000,
      env: { ...process.env, PATH: filteredPath, BAYLEAF_PATH: "" },
    })
    const receipt = JSON.parse(res.stdout) as VerificationReceipt
    const hasRefutedOrInconclusive = receipt.findings.some((f) => f.code === "prove/refuted") || receipt.findings.some((f) => f.severity === "inconclusive")
    expect(hasRefutedOrInconclusive).toBe(true)
  }, 30_000)

  test("framework checks across examples use accurate proofLevel and no raw Dafny syntax", () => {
    const res = spawnSync(process.execPath, [SRC_CLI, "check", EXAMPLES, "--json", "--no-cache"], {
      cwd: ROOT,
      encoding: "utf8",
      timeout: 30_000,
    })
    const receipt = JSON.parse(res.stdout) as VerificationReceipt
    const solverFwPrefixes = ["vue/", "svelte/", "angular/", "nextjs/", "prisma/", "db/", "solid/"]
    for (const f of receipt.findings) {
      if (solverFwPrefixes.some((p) => f.code.startsWith(p))) {
        expect(f.level).toBe("smt-proved")
      }
      if (f.code === "http/double-response" || f.code === "http/unauthenticated-mutation") {
        expect(f.level).toBe("smt-proved")
      }
      for (const tok of RAW_DAFNY_TOKENS) {
        expect(f.message).not.toContain(tok)
        expect(f.counterexample ?? "").not.toContain(tok)
      }
    }
  }, 35_000)
})
