// Synthetic regression tests for HTTP SSRF and path guard ts-dataflow migration.
import { parseSource } from "../src/lang/ts/client"
import { describe, expect, test } from "bun:test"
import * as ts from "../src/lang/ts"
import { extractHttpGuardObligations } from "../src/frameworks/http/guards"
import { buildPathSmt, buildSsrfSmt, solvePathObs, solveSsrfObs, type HttpGuardObligation } from "../src/frameworks/http/guards-smt"
import type { SmtRunResult } from "../src/verify/smt"

const parse = async (file: string, code: string): Promise<ts.SourceFile> => await parseSource(file, code)

const mockSmtResult = (status: "unknown" | "timeout" | "unavailable"): SmtRunResult => ({
  status,
  assertionCount: 1,
  durationMs: 0,
  cached: false,
  solverVersionTag: "test",
})

describe("HTTP guards ts-dataflow dominance, aliases, mutation kills, and unmodeled fail-closed", () => {
  test("validates dominating guards and mayAliases across branches, rejecting single-branch guards", async () => {
    const code = `
import express from "express"
import path from "node:path"
import fs from "node:fs"
const app = express()
const ALLOWED = new Set(["trusted.com"])
const BASE = "/srv/uploads"

app.get("/one-branch", async (req, res) => {
  const u = new URL(String(req.query.url))
  if (req.query.check) {
    if (!ALLOWED.has(u.hostname)) return res.status(403).end()
  }
  res.send(await (await fetch(u)).text())
})

app.get("/both-branches", async (req, res) => {
  const u = new URL(String(req.query.url))
  if (req.query.alt) {
    if (!ALLOWED.has(u.hostname)) return res.status(403).end()
  } else {
    if (u.origin !== "https://trusted.com") return res.status(403).end()
  }
  res.send(await (await fetch(u)).text())
})

app.get("/url-alias", async (req, res) => {
  const u = new URL(String(req.query.url))
  const alias = u
  if (!ALLOWED.has(alias.hostname)) return res.status(403).end()
  res.send(await (await fetch(u)).text())
})

app.get("/path-alias", (req, res) => {
  const p = path.resolve(BASE, String(req.query.file))
  const q = p
  if (p !== BASE && !p.startsWith(BASE + path.sep)) return res.status(403).end()
  res.send(fs.readFileSync(q, "utf8"))
})
`
    const obs = await extractHttpGuardObligations(ts, await parse("dom.ts", code), "dom.ts", { skipSmt: true })
    expect(obs.length).toBe(4)
    expect(obs[0]!.safe).toBe(false)
    expect(obs[0]!.inconclusive).toBeUndefined()
    expect(obs[1]!.safe).toBe(true)
    expect(obs[2]!.safe).toBe(true)
    expect(obs[3]!.safe).toBe(true)
  })

  test("post-guard URL mutation, alias mutation, reassignment, and escape to unknown external fn kill the fact", async () => {
    const code = `
import express from "express"
declare function externalHelper(u: URL): void
const app = express()
const ALLOWED = new Set(["trusted.com"])

app.get("/mut-host", async (req, res) => {
  const u = new URL(String(req.query.url))
  if (!ALLOWED.has(u.hostname)) return res.status(403).end()
  u.hostname = "evil.com"
  res.send(await (await fetch(u)).text())
})

app.get("/mut-alias", async (req, res) => {
  const u = new URL(String(req.query.url))
  const alias = u
  if (!ALLOWED.has(u.hostname)) return res.status(403).end()
  alias.href = "https://evil.com/"
  res.send(await (await fetch(u)).text())
})

app.get("/reassign-url", async (req, res) => {
  let u = new URL(String(req.query.url))
  if (!ALLOWED.has(u.hostname)) return res.status(403).end()
  u = new URL(String(req.query.other))
  res.send(await (await fetch(u)).text())
})

app.get("/reassign-str", async (req, res) => {
  let url = String(req.query.url)
  if (new URL(url).origin !== "https://trusted.com") return res.status(403).end()
  url = String(req.query.other)
  res.send(await (await fetch(url)).text())
})

app.get("/escape-ext", async (req, res) => {
  const u = new URL(String(req.query.url))
  if (!ALLOWED.has(u.hostname)) return res.status(403).end()
  externalHelper(u)
  res.send(await (await fetch(u)).text())
})
`
    const obs = await extractHttpGuardObligations(ts, await parse("kill.ts", code), "kill.ts", { skipSmt: true })
    expect(obs.length).toBe(5)
    expect(obs.every((o) => !o.safe)).toBe(true)
    expect(obs[4]!.inconclusive).toBe(true)
    expect(obs[4]!.counterexample).toBeUndefined()
  })

  test("collection alias mutation, external escape, mutable export, and mutated source array kill allowlist trust", async () => {
    const code = `
import express from "express"
declare function initAllowlist(s: Set<string>): void
const app = express()
const ALIASED = new Set(["trusted.com"])
const ALIAS_REF = ALIASED
ALIAS_REF.add("evil.com")
const ESCAPED = new Set(["trusted.com"])
initAllowlist(ESCAPED)
export const EXPORTED = new Set(["trusted.com"])
const SRC_ARR = ["trusted.com"]
const DERIVED = new Set(SRC_ARR)
SRC_ARR.push("evil.com")

app.get("/aliased", async (req, res) => {
  const u = new URL(String(req.query.url))
  if (!ALIASED.has(u.hostname)) return res.status(403).end()
  res.send(await (await fetch(u)).text())
})

app.get("/escaped", async (req, res) => {
  const u = new URL(String(req.query.url))
  if (!ESCAPED.has(u.hostname)) return res.status(403).end()
  res.send(await (await fetch(u)).text())
})

app.get("/exported", async (req, res) => {
  const u = new URL(String(req.query.url))
  if (!EXPORTED.has(u.hostname)) return res.status(403).end()
  res.send(await (await fetch(u)).text())
})

app.get("/derived", async (req, res) => {
  const u = new URL(String(req.query.url))
  if (!DERIVED.has(u.hostname)) return res.status(403).end()
  res.send(await (await fetch(u)).text())
})
`
    const obs = await extractHttpGuardObligations(ts, await parse("col.ts", code), "col.ts", { skipSmt: true })
    expect(obs.length).toBe(4)
    expect(obs.every((o) => !o.safe)).toBe(true)
  })

  test("canonical path.resolve containment requires constant non-empty non-root BASE, + path.sep, and unmutated p", async () => {
    const code = `
import express from "express"
import path from "node:path"
import fs from "node:fs"
declare function getBase(): string
const app = express()
const BASE = "/srv/uploads"

app.get("/canon-early", (req, res) => {
  const p = path.resolve(BASE, String(req.query.file))
  if (p !== BASE && !p.startsWith(BASE + path.sep)) return res.status(403).end()
  res.send(fs.readFileSync(p, "utf8"))
})

app.get("/canon-pos", (req, res) => {
  const p = path.resolve(BASE, String(req.query.file))
  if (p === BASE || p.startsWith(BASE + path.sep)) {
    res.send(fs.readFileSync(p, "utf8"))
    return
  }
  res.status(403).end()
})

app.get("/canon-neg-or", (req, res) => {
  const p = path.resolve(BASE, String(req.query.file))
  if (!(p === BASE || p.startsWith(BASE + path.sep))) return res.status(403).end()
  res.send(fs.readFileSync(p, "utf8"))
})

app.get("/no-sep", (req, res) => {
  const p = path.resolve(BASE, String(req.query.file))
  if (p !== BASE && !p.startsWith(BASE)) return res.status(403).end()
  res.send(fs.readFileSync(p, "utf8"))
})

app.get("/root-base", (req, res) => {
  const root = "/"
  const p = path.resolve(root, String(req.query.file))
  if (p !== root && !p.startsWith(root + path.sep)) return res.status(403).end()
  res.send(fs.readFileSync(p, "utf8"))
})

app.get("/reassigned", (req, res) => {
  let p = path.resolve(BASE, String(req.query.file))
  if (p !== BASE && !p.startsWith(BASE + path.sep)) return res.status(403).end()
  p = path.resolve("/etc", String(req.query.file))
  res.send(fs.readFileSync(p, "utf8"))
})

app.get("/dyn-base", (req, res) => {
  const dir = getBase()
  const p = path.resolve(dir, String(req.query.file))
  if (p !== dir && !p.startsWith(dir + path.sep)) return res.status(403).end()
  res.send(fs.readFileSync(p, "utf8"))
})

app.get("/let-base", (req, res) => {
  let dir = "/srv/uploads"
  const p = path.resolve(dir, String(req.query.file))
  if (p !== dir && !p.startsWith(dir + path.sep)) return res.status(403).end()
  res.send(fs.readFileSync(p, "utf8"))
})

app.get("/join-not-resolve", (req, res) => {
  const p = path.join(BASE, String(req.query.file))
  if (p !== BASE && !p.startsWith(BASE + path.sep)) return res.status(403).end()
  res.send(fs.readFileSync(p, "utf8"))
})
`
    const obs = await extractHttpGuardObligations(ts, await parse("path.ts", code), "path.ts", { skipSmt: true })
    expect(obs.length).toBe(9)
    expect(obs[0]!.safe).toBe(true)
    expect(obs[1]!.safe).toBe(true)
    expect(obs[2]!.safe).toBe(true)
    expect(obs[3]!.safe).toBe(false)
    expect(obs[4]!.safe).toBe(false)
    expect(obs[5]!.safe).toBe(false)
    expect(obs[6]!.safe).toBe(false)
    expect(obs[6]!.inconclusive).toBe(true)
    expect(obs[7]!.safe).toBe(false)
    expect(obs[7]!.inconclusive).toBe(true)
    expect(obs[8]!.safe).toBe(false)
  })

  test("unmodeled CFG ops and Z3 unknown/timeout/unavailable produce inconclusive with no fabricated witness", async () => {
    const code = `
import express from "express"
import path from "node:path"
import fs from "node:fs"
const app = express()
const ALLOWED = new Set(["trusted.com"])
const BASE = "/srv/uploads"

app.get("/unmod-ssrf", async (req, res) => {
  const u = new URL(String(req.query.url))
  if (!ALLOWED.has(u.hostname)) return res.status(403).end()
  eval("void 0")
  res.send(await (await fetch(u)).text())
})

app.get("/unmod-path", (req, res) => {
  const p = path.resolve(BASE, String(req.query.file))
  if (p !== BASE && !p.startsWith(BASE + path.sep)) return res.status(403).end()
  const extra = {}
  Object.assign(extra, { a: 1 })
  res.send(fs.readFileSync(p, "utf8"))
})
`
    const obs = await extractHttpGuardObligations(ts, await parse("unmod.ts", code), "unmod.ts", { skipSmt: true })
    expect(obs.length).toBe(2)
    for (const o of obs) {
      expect(o.safe).toBe(false)
      expect(o.inconclusive).toBe(true)
      expect(o.counterexample).toBeUndefined()
      expect(o.proofLevel).toBeUndefined()
    }

    for (const status of ["unknown", "timeout", "unavailable"] as const) {
      const out: HttpGuardObligation[] = []
      const memo = new Map<string, SmtRunResult>([
        [buildSsrfSmt([]), mockSmtResult(status)],
        [buildPathSmt("/srv/uploads", [], true), mockSmtResult(status)],
      ])
      await solveSsrfObs("x.ts", 1, "url", [], memo, {}, out)
      await solvePathObs("x.ts", 2, "p", "/srv/uploads", [], true, memo, {}, out)
      expect(out.length).toBe(2)
      for (const o of out) {
        expect(o.safe).toBe(false)
        expect(o.inconclusive).toBe(true)
        expect(o.counterexample).toBeUndefined()
        expect(o.proofLevel).toBeUndefined()
        expect(o.message).toContain(`Z3 status: ${status}`)
      }
    }
  })
})
