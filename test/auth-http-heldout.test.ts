// Paired positive/negative regression tests for cross-file auth guards, SSRF/path dataflow, and witness replay validation.
import { parseSource } from "../src/lang/ts/client"
import { describe, expect, test } from "bun:test"
import { readFileSync } from "node:fs"
import { resolve } from "node:path"
import * as ts from "../src/lang/ts"
import { extractHttpAstObligations } from "../src/frameworks/http/extract"
import { extractHttpGuardObligations } from "../src/frameworks/http/guards"
import { buildPathSmt, buildSsrfSmt, solveDynamicBasePathObs, solvePathObs, solveSsrfObs, type HttpGuardObligation } from "../src/frameworks/http/guards-smt"
import { httpFrameworkPlugin } from "../src/frameworks/http/plugin"
import { validateDynamicBaseWitness, validatePathWitness, validateSsrfWitness } from "../src/frameworks/http/witness-replay"
import { extractNextjsObligations } from "../src/frameworks/nextjs/extract"
import { nextjsFrameworkPlugin } from "../src/frameworks/nextjs/plugin"
import type { SmtRunResult } from "../src/verify/smt"

const parse = async (file: string, code: string): Promise<ts.SourceFile> => await parseSource(file, code)
const REPO_ROOT = resolve(import.meta.dir, "..")

const fakeSat = (varName: string, value: string): SmtRunResult => ({
  status: "sat",
  model: `(model (define-fun ${varName} () String "${value.replaceAll('"', '""')}"))`,
  assertionCount: 1,
  durationMs: 0,
  cached: false,
  solverVersionTag: "test",
})

describe("auth guard cross-file CFG/dataflow regressions (items 1-5)", () => {
  test("1. dead && false const binding in standalone Express handler is flagged; live guard passes", async () => {
    const buggy = `
import type { Request, Response } from "express"
/** @screenproof-identity */ declare function verifySession(req: Request): Promise<{ id: string } | null>
/** @screenproof-persistence */ declare const db: { tenant: { update(a: unknown): Promise<void> } }
/** @screenproof-mutation-route */
export async function archiveItem(req: Request, res: Response) {
  const allowed = await verifySession(req)
  const blocked = !allowed && false
  if (blocked) return res.status(403).json({ error: "forbidden" })
  await db.tenant.update({ where: { id: req.params.id } })
  return res.status(200).json({ ok: true })
}
`
    const safe = buggy.replace("const blocked = !allowed && false", "const blocked = !allowed")
    const badObs = await extractHttpAstObligations(ts, await parse("routes/bad.ts", buggy), "routes/bad.ts")
    const goodObs = await extractHttpAstObligations(ts, await parse("routes/good.ts", safe), "routes/good.ts")
    expect(badObs.length).toBe(1)
    expect(badObs[0]!.safe).toBe(false)
    expect(badObs[0]!.inconclusive).toBeUndefined()
    expect(goodObs.length).toBe(1)
    expect(goodObs[0]!.safe).toBe(true)
  })

  test("2. Promise.all race starting DB write concurrently with auth is flagged; sequential await passes", async () => {
    const buggy = `
import type { Context } from "hono"
/** @screenproof-identity */ declare function verifyToken(raw: string | undefined): Promise<{ id: string } | null>
/** @screenproof-persistence */ declare const db: { job: { create(a: unknown): Promise<{ id: string }> } }
/** @screenproof-mutation-route */
export async function launchJob(c: Context) {
  const hdr = c.req.header("authorization")
  const [ok, job] = await Promise.all([verifyToken(hdr), db.job.create({ data: {} })])
  if (!ok) return c.json({ error: "forbidden" }, 403)
  return c.json({ id: job.id }, 201)
}
`
    const safe = `
import type { Context } from "hono"
/** @screenproof-identity */ declare function verifyToken(raw: string | undefined): Promise<{ id: string } | null>
/** @screenproof-persistence */ declare const db: { job: { create(a: unknown): Promise<{ id: string }> } }
/** @screenproof-mutation-route */
export async function launchJob(c: Context) {
  const hdr = c.req.header("authorization")
  const ok = await verifyToken(hdr)
  if (!ok) return c.json({ error: "forbidden" }, 403)
  const job = await db.job.create({ data: {} })
  return c.json({ id: job.id }, 201)
}
`
    const badObs = await extractHttpAstObligations(ts, await parse("routes/race.ts", buggy), "routes/race.ts")
    const goodObs = await extractHttpAstObligations(ts, await parse("routes/seq.ts", safe), "routes/seq.ts")
    expect(badObs.length).toBe(1)
    expect(badObs[0]!.safe).toBe(false)
    expect(goodObs.length).toBe(1)
    expect(goodObs[0]!.safe).toBe(true)
  })

  test("3. swallowed try/catch around configured auth guard is flagged; early return in catch passes", async () => {
    const buggy = `
import type { Request, Response } from "express"
declare function enforceRole(req: Request, role: string): Promise<void>
declare const logger: { warn(m: string): void }
/** @screenproof-persistence */ declare const db: { flag: { update(a: unknown): Promise<void> } }
/** @screenproof-mutation-route */
export async function flipFlag(req: Request, res: Response) {
  try {
    await enforceRole(req, "admin")
  } catch {
    logger.warn("ignored")
  }
  await db.flag.update({ where: { id: "x" } })
  return res.status(200).json({ ok: true })
}
`
    const safe = buggy.replace('logger.warn("ignored")', 'return res.status(403).json({ error: "forbidden" })')
    const badObs = await extractHttpAstObligations(ts, await parse("routes/swallow.ts", buggy), "routes/swallow.ts", { authFunctions: ["enforceRole"] })
    const goodObs = await extractHttpAstObligations(ts, await parse("routes/rethrow.ts", safe), "routes/rethrow.ts", { authFunctions: ["enforceRole"] })
    expect(badObs.length).toBe(1)
    expect(badObs[0]!.safe).toBe(false)
    expect(goodObs.length).toBe(1)
    expect(goodObs[0]!.safe).toBe(true)
  })

  test("4. cross-file Express router.use middleware (including aliased import) protects routes; noop middleware is rejected", async () => {
    const realMw = {
      path: "middleware/checkAdmin.ts",
      code: `
import type { Request, Response, NextFunction } from "express"
/** @screenproof-identity */ declare function verifyToken(t: string): Promise<{ role: string } | null>
export async function checkAdmin(req: Request, res: Response, next: NextFunction) {
  const hdr = req.headers.authorization
  if (!hdr) return res.status(401).json({ error: "missing" })
  const u = await verifyToken(hdr)
  if (!u || u.role !== "admin") return res.status(403).json({ error: "denied" })
  return next()
}
`,
    }
    const noopMw = {
      path: "middleware/noopCheck.ts",
      code: `
import type { Request, Response, NextFunction } from "express"
export async function checkAdmin(_req: Request, _res: Response, next: NextFunction) {
  return next()
}
`,
    }
    const routeFile = (mwPath: string) => ({
      path: "routes/export.ts",
      code: `
import { Router, type Request, type Response } from "express"
import { checkAdmin as guard } from "${mwPath}"
/** @screenproof-persistence */ declare const db: { report: { create(a: unknown): Promise<void> } }
export const exportRouter = Router()
exportRouter.use(guard)
exportRouter.post("/export", async (_req: Request, res: Response) => {
  await db.report.create({ data: {} })
  return res.status(202).json({ ok: true })
})
`,
    })
    const safeOut = await httpFrameworkPlugin.verify({
      codeFiles: [realMw, routeFile("../middleware/checkAdmin")],
      tsxFiles: [],
      allProjectPaths: [realMw.path, "routes/export.ts"],
      timeoutMs: 15_000,
    })
    expect(safeOut.findings.filter((f) => f.code === "http/unauthenticated-mutation")).toEqual([])
    expect(safeOut.proved.some((p) => p.ruleId === "http/unauthenticated-mutation" && p.subject === "POST /export" && p.level === "smt-proved")).toBe(true)

    const badOut = await httpFrameworkPlugin.verify({
      codeFiles: [noopMw, routeFile("../middleware/noopCheck")],
      tsxFiles: [],
      allProjectPaths: [noopMw.path, "routes/export.ts"],
      timeoutMs: 15_000,
    })
    const mutFinding = badOut.findings.find((f) => f.code === "http/unauthenticated-mutation")
    expect(mutFinding?.severity).toBe("error")
  }, 30_000)

  test("5. cross-file Next.js throwing wrapper is proved safe; unknown underlying source stays inconclusive; noop wrapper is error", async () => {
    const safeGuard = {
      path: "lib/authWrap.ts",
      code: `
/** @screenproof-identity */ declare function getSession(): Promise<{ id: string; role: string } | null>
export async function ensureOwner() {
  const s = await getSession()
  if (!s || s.role !== "owner") throw new Error("Forbidden")
  return s
}
`,
    }
    const unknownGuard = {
      path: "lib/unknownWrap.ts",
      code: `
declare function loadCustomPrincipal(): Promise<{ id: string } | null>
export async function ensureOwner() {
  const s = await loadCustomPrincipal()
  if (!s) throw new Error("Forbidden")
  return s
}
`,
    }
    const noopGuard = {
      path: "lib/noopWrap.ts",
      code: `
/** @screenproof-identity */ declare function getSession(): Promise<{ id: string } | null>
export async function ensureOwner() {
  await getSession()
}
`,
    }
    const actionFile = (spec: string) => ({
      path: "app/items/actions.ts",
      code: `
"use server"
import { ensureOwner as check } from "${spec}"
/** @screenproof-persistence */ declare const db: { item: { delete(a: unknown): Promise<void> } }
export async function removeItem(id: string) {
  await check()
  await db.item.delete({ where: { id } })
}
`,
    })
    const safeRes = await nextjsFrameworkPlugin.verify({
      codeFiles: [safeGuard, actionFile("../../lib/authWrap")],
      tsxFiles: [],
      allProjectPaths: [safeGuard.path, "app/items/actions.ts"],
      timeoutMs: 15_000,
    })
    expect(safeRes.findings).toEqual([])
    expect(safeRes.proved.some((p) => p.ruleId === "nextjs/server-action-auth" && p.subject === "removeItem" && p.level === "smt-proved")).toBe(true)

    const unkObs = (
      await extractNextjsObligations(ts, undefined, "app/items/actions.ts", actionFile("../../lib/unknownWrap").code, undefined, {
        projectFiles: [unknownGuard],
      })
    ).filter((o) => o.ruleId === "nextjs/server-action-auth")
    expect(unkObs[0]?.authVerdict).toBe("inconclusive")

    const badObs = (
      await extractNextjsObligations(ts, undefined, "app/items/actions.ts", actionFile("../../lib/noopWrap").code, undefined, {
        projectFiles: [noopGuard],
      })
    ).filter((o) => o.ruleId === "nextjs/server-action-auth")
    expect(badObs[0]?.authVerdict).toBe("error")
  }, 30_000)
})

describe("SSRF, path traversal, and witness replay regressions (items 6-10)", () => {
  test("6. Set alias mutation via .toString() sink invalidates allowlist; immutable Set passes", async () => {
    const buggy = `
import type { Request, Response } from "express"
const ALLOWED = new Set<string>(["api.example.org"])
export async function proxy(req: Request, res: Response) {
  const parsed = new URL(String(req.query.url ?? ""))
  const alias = ALLOWED
  if (req.query.extra === "1") alias.add(parsed.hostname)
  if (parsed.protocol !== "https:" || !ALLOWED.has(parsed.hostname)) return res.status(403).end()
  const r = await fetch(parsed.toString())
  return res.status(r.status).send(await r.text())
}
`
    const safe = buggy.replace('const alias = ALLOWED\n  if (req.query.extra === "1") alias.add(parsed.hostname)\n', "")
    const badObs = await extractHttpGuardObligations(ts, await parse("proxy.ts", buggy), "proxy.ts", {})
    const goodObs = await extractHttpGuardObligations(ts, await parse("safe.ts", safe), "safe.ts", {})
    expect(badObs.length).toBe(1)
    expect(badObs[0]!.safe).toBe(false)
    expect(validateSsrfWitness(badObs[0]!.counterexample ?? "", [])).toBe(true)
    expect(goodObs.length).toBe(1)
    expect(goodObs[0]!.safe).toBe(true)
  })

  test("7. URL hostname rewrite after guard invalidates domination; unmodified URL passes", async () => {
    const buggy = `
import type { Context } from "hono"
export async function preview(c: Context) {
  const target = new URL(c.req.query("url") ?? "")
  if (target.protocol !== "https:" || target.hostname !== "cdn.example.org") return c.json({}, 403)
  const mirror = c.req.query("mirror")
  if (mirror) target.hostname = mirror
  return c.text(await (await fetch(target.toString())).text(), 200)
}
`
    const safe = buggy.replace('const mirror = c.req.query("mirror")\n  if (mirror) target.hostname = mirror\n', "")
    const badObs = await extractHttpGuardObligations(ts, await parse("prev.ts", buggy), "prev.ts", {})
    const goodObs = await extractHttpGuardObligations(ts, await parse("prev-ok.ts", safe), "prev-ok.ts", {})
    expect(badObs.length).toBe(1)
    expect(badObs[0]!.safe).toBe(false)
    expect(goodObs.length).toBe(1)
    expect(goodObs[0]!.safe).toBe(true)
  })

  test("8. dynamic attacker-controlled base path fails containment with replay-verified Z3 witness", async () => {
    const code = `
import type { Request, Response } from "express"
import { readFile } from "node:fs/promises"
export async function readAsset(req: Request, res: Response) {
  const dir = String(req.query.dir ?? "/srv/assets")
  const name = String(req.query.name ?? "")
  const full = dir + "/" + name
  if (!full.startsWith(dir + "/")) return res.status(403).end()
  return res.status(200).send(await readFile(full, "utf8"))
}
`
    const obs = await extractHttpGuardObligations(ts, await parse("files.ts", code), "files.ts", {})
    expect(obs.length).toBe(1)
    expect(obs[0]!.safe).toBe(false)
    expect(obs[0]!.proofLevel).toBe("smt-proved")
    expect(obs[0]!.counterexample).toBeDefined()
    const [base, name] = [obs[0]!.counterexample!.slice(0, obs[0]!.counterexample!.lastIndexOf("/")), obs[0]!.counterexample!.slice(obs[0]!.counterexample!.lastIndexOf("/") + 1)]
    expect(validateDynamicBaseWitness(base, name, "/srv/assets")).toBe(true)
  })

  test("9. constant path.resolve('/srv/uploads') folds cleanly; relative path.resolve('uploads') stays inconclusive", async () => {
    const absCode = `
import type { Request, Response } from "express"
import { readFile } from "node:fs/promises"
import path from "node:path"
const ROOT = path.resolve("/srv/uploads")
export async function dl(req: Request, res: Response) {
  const p = path.resolve(ROOT, String(req.query.f ?? ""))
  if (p !== ROOT && !p.startsWith(ROOT + path.sep)) return res.status(403).end()
  return res.status(200).send(await readFile(p, "utf8"))
}
`
    const relCode = absCode.replace('path.resolve("/srv/uploads")', 'path.resolve("uploads")')
    const absObs = await extractHttpGuardObligations(ts, await parse("dl.ts", absCode), "dl.ts", {})
    const relObs = await extractHttpGuardObligations(ts, await parse("dl-rel.ts", relCode), "dl-rel.ts", {})
    expect(absObs.length).toBe(1)
    expect(absObs[0]!.safe).toBe(true)
    expect(relObs.length).toBe(1)
    expect(relObs[0]!.safe).toBe(false)
    expect(relObs[0]!.inconclusive).toBe(true)
  })

  test("10. HN A4 witness replay rejects allowed origin & non-normalized /../ paths and validates examples/http/SsrfAllowlistBypass.ts", async () => {
    expect(validateSsrfWitness("https://trusted.com", [{ kind: "startsWith", value: "https://trusted.com" }])).toBe(false)
    expect(validateSsrfWitness("https://TRUSTED.COM:443", [{ kind: "startsWith", value: "https://trusted.com" }])).toBe(false)
    expect(validateSsrfWitness("https://trusted.com.evil.example", [{ kind: "startsWith", value: "https://trusted.com" }])).toBe(true)
    expect(validatePathWitness("/srv/uploads/../", "/srv/uploads", [{ kind: "startsWith", value: "/srv/uploads" }], true)).toBe(false)
    expect(validatePathWitness("/srv/uploads-secret/a", "/srv/uploads", [{ kind: "startsWith", value: "/srv/uploads" }], true)).toBe(true)

    const out: HttpGuardObligation[] = []
    const badMemo = new Map<string, SmtRunResult>([
      [buildSsrfSmt([{ kind: "startsWith", value: "https://trusted.com" }]), fakeSat("u", "https://trusted.com")],
      [buildPathSmt("/srv/uploads", [{ kind: "startsWith", value: "/srv/uploads" }], true), fakeSat("p", "/srv/uploads/../")],
    ])
    await solveSsrfObs("a.ts", 1, "u", [{ kind: "startsWith", value: "https://trusted.com" }], badMemo, {}, out)
    await solvePathObs("a.ts", 2, "p", "/srv/uploads", [{ kind: "startsWith", value: "/srv/uploads" }], true, badMemo, {}, out)
    await solveDynamicBasePathObs("a.ts", 3, "d", "/srv/assets", new Map(), { skipSmt: true }, out)
    expect(out[0]!.inconclusive).toBe(true)
    expect(out[0]!.counterexample).toBeUndefined()
    expect(out[1]!.inconclusive).toBe(true)
    expect(out[1]!.counterexample).toBeUndefined()
    expect(out[2]!.safe).toBe(false)

    const exPath = resolve(REPO_ROOT, "examples/http/SsrfAllowlistBypass.ts")
    const exOut = await httpFrameworkPlugin.verify({
      codeFiles: [{ path: "examples/http/SsrfAllowlistBypass.ts", code: readFileSync(exPath, "utf8") }],
      tsxFiles: [],
      allProjectPaths: ["examples/http/SsrfAllowlistBypass.ts"],
      timeoutMs: 15_000,
    })
    const ssrfF = exOut.findings.find((f) => f.code === "http/ssrf-url-bypass")
    const pathF = exOut.findings.find((f) => f.code === "http/path-traversal-bypass")
    expect(ssrfF?.severity).toBe("error")
    expect(ssrfF?.level).toBe("smt-proved")
    expect(ssrfF?.counterexample).toBeDefined()
    expect(validateSsrfWitness(ssrfF!.counterexample!, [{ kind: "startsWith", value: "https://trusted.com" }])).toBe(true)
    expect(pathF?.severity).toBe("error")
    expect(pathF?.level).toBe("smt-proved")
    expect(pathF?.counterexample).toBeDefined()
    expect(validatePathWitness(pathF!.counterexample!, "/srv/uploads", [{ kind: "startsWith", value: "/srv/uploads" }], true)).toBe(true)
    expect(pathF!.counterexample).not.toContain("/../")
    expect(pathF!.counterexample).not.toContain("HOST_SPOOF_BASE")
    expect(pathF!.counterexample).not.toContain("DOTDOT")
  }, 30_000)
})
