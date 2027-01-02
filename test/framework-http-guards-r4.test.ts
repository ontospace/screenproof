// Regression tests for HTTP SSRF Set/Array allowlists, P0-3 origin/path guard hardening, P2-4 template head check, and no fabricated witnesses.
import { parseSource } from "../src/lang/ts/client"
import { describe, expect, test } from "bun:test"
import * as ts from "../src/lang/ts"
import { buildHttpBatchModule, verifyHttpObligationsWithBayleaf } from "../src/frameworks/http/compose"
import { extractHttpGuardObligations } from "../src/frameworks/http/guards"
import { matchesResolvedBaseDir, matchSafeOriginTarget, solvePathObs, solveSsrfObs } from "../src/frameworks/http/guards-smt"

const parse = async (file: string, code: string): Promise<ts.SourceFile> => await parseSource(file, code)

describe("HTTP SSRF allowlists and R4 P0-3/P2-4 guard hardening", () => {
  test("accepts immutable const Set.has / Array.includes hostname & origin allowlists respecting polarity", async () => {
    const code = `
import express from "express"
const app = express()
const ALLOWED = new Set(["trusted.com", "api.trusted.com"])
const ORIGINS = ["https://trusted.com", "https://api.trusted.com"] as const
app.get("/set-early", async (req, res) => {
  const u = new URL(String(req.query.url))
  if (u.protocol !== "https:" || !ALLOWED.has(u.hostname)) return res.status(403).end()
  res.send(await (await fetch(u, { redirect: "error" })).text())
})
app.get("/arr-then-else", async (req, res) => {
  const u = new URL(String(req.query.url))
  if (ORIGINS.includes(u.origin)) {
    res.send(await (await fetch(u)).text())
  } else {
    res.send(await (await fetch(u)).text())
  }
})
`
    const obs = (await extractHttpGuardObligations(ts, await parse("allow.ts", code), "allow.ts")).filter((o) => o.ruleId === "http/ssrf-url-bypass")
    expect(obs.length).toBe(3)
    expect(obs[0]!.safe).toBe(true)
    expect(obs[1]!.safe).toBe(true)
    expect(obs[2]!.safe).toBe(false)
  })

  test("rejects wildcard, empty, leading-dot, mutated, and kind-mismatched allowlists", async () => {
    const code = `
import express from "express"
const app = express()
const WILD = new Set(["*.trusted.com"])
const EMPTY = new Set([""])
const DOT = new Set([".trusted.com"])
const MUT = new Set(["trusted.com"])
MUT.add("evil.com")
const ARR = ["trusted.com"]
app.get("/w", async (req, res) => { const u = new URL(String(req.query.url)); if (!WILD.has(u.hostname)) return res.status(403).end(); res.send(await (await fetch(u)).text()) })
app.get("/e", async (req, res) => { const u = new URL(String(req.query.url)); if (!EMPTY.has(u.hostname)) return res.status(403).end(); res.send(await (await fetch(u)).text()) })
app.get("/d", async (req, res) => { const u = new URL(String(req.query.url)); if (!DOT.has(u.hostname)) return res.status(403).end(); res.send(await (await fetch(u)).text()) })
app.get("/m", async (req, res) => { const u = new URL(String(req.query.url)); if (!MUT.has(u.hostname)) return res.status(403).end(); res.send(await (await fetch(u)).text()) })
app.get("/k", async (req, res) => { const u = new URL(String(req.query.url)); if (!(ARR as any).has(u.hostname)) return res.status(403).end(); res.send(await (await fetch(u)).text()) })
`
    const obs = (await extractHttpGuardObligations(ts, await parse("bad-allow.ts", code), "bad-allow.ts")).filter((o) => o.ruleId === "http/ssrf-url-bypass")
    expect(obs.length).toBe(5)
    expect(obs.every((o) => !o.safe)).toBe(true)
  })

  test("rejects attacker-controlled RHS, dynamic base /etc/, empty base, and prefixed template", async () => {
    const code = `
import express from "express"
import path from "node:path"
import fs from "node:fs"
const app = express()
app.get("/ssrf-attacker-host", async (req: any, res: any) => {
  const url = String(req.query.url)
  if (new URL(url).hostname === req.query.allowedHost) return res.send(await (await fetch(url)).text())
  res.status(403).end()
})
app.get("/path-dynamic-base", (req: any, res: any) => {
  const target = path.resolve(getUploadDir(), String(req.query.file))
  if (target.startsWith("/etc/")) return res.send(fs.readFileSync(target, "utf8"))
  res.status(403).end()
})
app.get("/path-empty-base", (req: any, res: any) => {
  const base = ""
  const target = path.resolve("/srv/uploads", String(req.query.file))
  if (target.startsWith(base + "/")) return res.send(fs.readFileSync(target, "utf8"))
  res.status(403).end()
})
app.get("/path-prefixed-tpl", (req: any, res: any) => {
  const base = "/srv/uploads"
  const target = path.resolve(base, String(req.query.file))
  if (target.startsWith(\`prefix\${base}/\`)) return res.send(fs.readFileSync(target, "utf8"))
  res.status(403).end()
})
`
    const obs = await extractHttpGuardObligations(ts, await parse("r4-bypass.ts", code), "r4-bypass.ts")
    expect(obs.length).toBe(4)
    expect(obs.every((o) => !o.safe)).toBe(true)

    expect(matchesResolvedBaseDir("p", "/etc/", new Map())).toBe(false)
    const sf = await parse("rhs.ts", "new URL(url).hostname === req.query.allowedHost")
    const expr = (sf.statements[0] as ts.ExpressionStatement).expression
    expect(await matchSafeOriginTarget(ts, expr, false)).toBeUndefined()
  })

  test("solveSsrfObs and solvePathObs never emit hardcoded fallback witnesses when no model is returned", async () => {
    const out: Parameters<typeof solveSsrfObs>[6] = []
    await solveSsrfObs("a.ts", 1, "url", [], new Map(), { skipSmt: true }, out)
    await solvePathObs("a.ts", 2, "p", "/srv/uploads", [], false, new Map(), { skipSmt: true }, out)
    for (const o of out) {
      expect(o.counterexample).toBeUndefined()
      expect(o.message).not.toContain("trusted.example@evil.example")
      expect(o.message).not.toContain("/srv/uploads/../etc/passwd")
    }
  })

  test("inconclusive HTTP guard obligations emit severity inconclusive with no level and skip Bayleaf lemma emission", async () => {
    const incOb = {
      ruleId: "http/ssrf-url-bypass" as const,
      file: "a.ts",
      line: 10,
      symbol: "url",
      safe: false,
      inconclusive: true,
      message: 'SSRF URL allowlist check on "url" is inconclusive (Z3 status: timeout).',
    }
    expect(buildHttpBatchModule("M", [incOb])).not.toContain("SsrfGuard")
    const batch = await verifyHttpObligationsWithBayleaf([incOb])
    expect(batch.proved).toEqual([])
    expect(batch.coveredRuleIds.size).toBe(0)
    expect(batch.findings).toEqual([
      {
        severity: "inconclusive",
        code: "http/ssrf-url-bypass",
        location: "a.ts:10",
        message: 'SSRF URL allowlist check on "url" is inconclusive (Z3 status: timeout).',
      },
    ])
  })
})
