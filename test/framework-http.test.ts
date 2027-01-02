// Tests HTTP server plugin, MiddlewareAuthKernel vacuity/soundness, Z3 QF_S SSRF/path synthesis, and Bayleaf composition.
import { parseSource } from "../src/lang/ts/client"
import { afterAll, beforeAll, describe, expect, test } from "bun:test"
import { readFileSync } from "node:fs"
import { resolve } from "node:path"
import * as ts from "../src/lang/ts"
import { extractHttpAstObligations } from "../src/frameworks/http/extract"
import { extractHttpGuardObligations } from "../src/frameworks/http/guards"
import { HTTP_CATALOG_RULES, httpFrameworkPlugin } from "../src/frameworks/http/plugin"
import { getFrameworkPlugin, registerFrameworkPlugin, unregisterFrameworkPlugin } from "../src/frameworks/registry"
import { findBayleafBinary, proveDafnyWithBayleaf } from "../src/verify/bayleaf"
import { findZ3Binary } from "../src/verify/smt"
import { checkDafnyVacuity } from "../src/verify/vacuity"

const REPO_ROOT = resolve(import.meta.dir, "..")
const KERNEL_PATH = resolve(REPO_ROOT, "specs/frameworks/http/MiddlewareAuthKernel.dfy")
const DOUBLE_SEND_PATH = resolve(REPO_ROOT, "examples/http/DoubleSendRoute.ts")
const SSRF_BYPASS_PATH = resolve(REPO_ROOT, "examples/http/SsrfAllowlistBypass.ts")

const parse = async (file: string, code: string): Promise<ts.SourceFile> => await parseSource(file, code)

const expectCleanWitness = (text: string | undefined): void => {
  expect(text).toBeDefined()
  expect(text!).not.toContain("DafnyDt!")
  expect(text!).not.toContain("poly!")
}

describe("HTTP server framework plugin", () => {
  let registeredByTest = false

  beforeAll(() => {
    registeredByTest = getFrameworkPlugin(httpFrameworkPlugin.id) === undefined
    if (registeredByTest) registerFrameworkPlugin(httpFrameworkPlugin)
  })

  afterAll(() => {
    if (registeredByTest) unregisterFrameworkPlugin(httpFrameworkPlugin.id)
  })

  test("plugin metadata matches specification", () => {
    expect(httpFrameworkPlugin.id).toBe("http")
    expect(httpFrameworkPlugin.displayName).toBe("HTTP Server (Express/Hono/Fastify/tRPC)")
    expect(httpFrameworkPlugin.phase).toBe("extract")
    expect(httpFrameworkPlugin.packages).toEqual(["express", "fastify", "hono", "koa", "@koa/router", "koa-router", "@trpc/server"])
    expect(httpFrameworkPlugin.kernels[0]?.id).toBe("http/MiddlewareAuthKernel")
    expect(httpFrameworkPlugin.kernels[0]?.moduleName).toBe("HttpMiddlewareAuthKernel")
    expect(HTTP_CATALOG_RULES.map((r) => ("id" in r ? r.id : r[0]))).toEqual([
      "http/double-response",
      "http/unauthenticated-mutation",
      "http/ssrf-url-bypass",
      "http/path-traversal-bypass",
    ])
    expect(HTTP_CATALOG_RULES.map((r) => r.proofLevel)).toEqual(["smt-proved", "smt-proved", "static-ir-proved", "static-ir-proved"])
  })

  test("MiddlewareAuthKernel.dfy passes static Dafny vacuity guard and Bayleaf verify", async () => {
    const source = readFileSync(KERNEL_PATH, "utf8")
    const vacuity = checkDafnyVacuity(source)
    expect(vacuity.vacuous).toBe(false)
    expect(vacuity.reasons).toEqual([])
    expect(vacuity.assertionCount).toBeGreaterThanOrEqual(20)
    if (findBayleafBinary() !== undefined) {
      const proof = await proveDafnyWithBayleaf(source, { fileName: "MiddlewareAuthKernel.dfy", timeoutMs: 15_000 })
      expect(proof.status).toBe("verified")
      expect(proof.members.every((m) => m.outcome === "Correct")).toBe(true)
    }
  })

  test("cue returns false quickly on non-HTTP code and true for supported HTTP servers", async () => {
    const start = performance.now()
    const nonHttp = await httpFrameworkPlugin.cue({
      codeFiles: [{ path: "src/App.tsx", code: 'import { useState } from "react"\nexport const App = () => null' }],
      tsxFiles: [],
      allProjectPaths: ["src/App.tsx"],
    })
    expect(nonHttp).toBe(false)
    expect(performance.now() - start).toBeLessThan(15)

    for (const pkg of ["express", "fastify", "hono", "koa", "@trpc/server"]) {
      expect(
        await httpFrameworkPlugin.cue({
          codeFiles: [{ path: "src/server.ts", code: `import server from "${pkg}"` }],
          tsxFiles: [],
          allProjectPaths: ["src/server.ts"],
        })
      ).toBe(true)
    }
  })

  test("http/double-response detects missing return and proves early-return / if-else safe", async () => {
    const bad = `
import express from "express"
const app = express()
app.get("/item", (req, res) => {
  if (!req.query.id) {
    res.status(400).json({ error: "missing" })
  }
  res.json({ ok: true })
})
`
    const badObs = (await extractHttpAstObligations(ts, await parse("bad.ts", bad), "bad.ts")).filter((o) => o.ruleId === "http/double-response")
    expect(badObs.length).toBe(1)
    expect(badObs[0]!.safe).toBe(false)

    const good = `import express from "express"\nconst app = express()
app.get("/a", (req, res) => { if (!req.query.id) return res.status(400).json({ error: "missing" }); res.json({ ok: true }) })
app.get("/b", (req, res) => { if (!req.query.id) { res.status(400).json({ error: "missing" }); return }; res.json({ ok: true }) })
app.get("/c", (req, res) => { if (!req.query.id) res.status(400).json({ error: "missing" }); else res.json({ ok: true }) })
app.get("/d", (req, res) => { res.status(200); res.json({ ok: true }) })`
    const goodObs = (await extractHttpAstObligations(ts, await parse("good.ts", good), "good.ts")).filter((o) => o.ruleId === "http/double-response")
    expect(goodObs.filter((o) => !o.safe)).toEqual([])
    expect(goodObs.filter((o) => o.safe).length).toBe(3)

    const honoLoop = `import { Hono } from "hono"\nconst app = new Hono()
app.get("/git/why", (c) => {
  if (!c.req.query("sha")) return c.json({ attribution: null })
  for (const item of []) { if (item) return c.json({ attribution: item }) }
  return c.json({ attribution: null })
})
app.post("/mcp", (c) => { if (!c.req.header("authorization")) return c.body(null, 401); return c.json({ ok: true }) })`
    const honoObs = (await extractHttpAstObligations(ts, await parse("hono-loop.ts", honoLoop), "hono-loop.ts")).filter((o) => o.ruleId === "http/double-response")
    expect(honoObs.filter((o) => !o.safe)).toEqual([])
    expect(honoObs.filter((o) => o.safe).length).toBe(2)
  })

  test("http/unauthenticated-mutation flags unguarded writes and accepts auth middleware / checks / GET", async () => {
    const bad = `
import express from "express"
const app = express()
/** @screenproof-persistence */ declare const db: any
app.post("/items", async (req, res) => {
  await db.items.create(req.body)
  res.status(201).json({ ok: true })
})
app.delete("/items/:id", async (req, res) => {
  await db.items.delete(req.params.id)
  res.end()
})
import { initTRPC } from "@trpc/server"
const trpc = initTRPC.create()
const r = trpc.router({
  remove: trpc.procedure.mutation(async () => {
    await db.items.delete("1")
  }),
})
`
    const badObs = (await extractHttpAstObligations(ts, await parse("bad.ts", bad), "bad.ts")).filter((o) => o.ruleId === "http/unauthenticated-mutation")
    expect(badObs.filter((o) => !o.safe).length).toBe(3)

    const good = `
import express from "express"
const app = express()
/** @screenproof-persistence */ declare const db: any
/** @screenproof-identity */ declare function getCaller(): Promise<{ id: string } | null>
app.get("/items", async (req, res) => {
  res.json(await db.items.findMany())
})
app.post("/items", requireAuth, async (req, res) => {
  await db.items.create(req.body)
  res.status(201).json({ ok: true })
})
app.put("/items/:id", async (req, res) => {
  if (!(await getCaller())) return res.status(401).json({ error: "unauthorized" })
  await db.items.update(req.body)
  res.json({ ok: true })
})
import { initTRPC } from "@trpc/server"
const trpc = initTRPC.create()
const guardedProcedure = trpc.procedure.use(async opts => { await verifyRpc(); return opts.next() })
/** @screenproof-auth */ declare function verifyRpc(): Promise<void>
const r = trpc.router({
  update: guardedProcedure.mutation(async () => {
    await db.items.update({ ok: true })
  }),
})
app.use(requireSession)
app.patch("/profile", async (req, res) => {
  await db.users.update(req.body)
  res.json({ ok: true })
})
`
    const goodObs = (await extractHttpAstObligations(ts, await parse("good.ts", good), "good.ts", { authFunctions: ["requireAuth", "requireSession"] })).filter(
      (o) => o.ruleId === "http/unauthenticated-mutation"
    )
    expect(goodObs.filter((o) => !o.safe)).toEqual([])
    expect(goodObs.filter((o) => o.safe).length).toBe(4)

    const bypassCode = `import express from "express"\nimport { requireFormat } from "./fmt"\nconst app = express()
/** @screenproof-persistence */ declare const db: any
function healthBypassMw(req, res, next) { if (req.path === "/health") return res.json({ ok: true }); next() }
app.post("/users/fmt", requireFormat, async (req, res) => { await db.users.delete(req.params.id); res.end() })
app.use(healthBypassMw)
app.post("/users/delete", async (req, res) => { await db.users.delete(req.params.id); res.end() })`
    const bypassObs = (await extractHttpAstObligations(ts, await parse("bypass.ts", bypassCode), "bypass.ts")).filter((o) => o.ruleId === "http/unauthenticated-mutation")
    expect(bypassObs.length).toBe(2)
    expect(bypassObs.every((o) => !o.safe)).toBe(true)
  })

  test("structural auth catches noop middleware stub and proves custom guard middleware and return-value checks", async () => {
    const noopCode = `
import express from "express"
const app = express()
/** @screenproof-persistence */ declare const db: any
function authMiddleware(req, res, next) { next() }
app.post("/items", authMiddleware, async (req, res) => {
  await db.items.create(req.body)
  res.status(201).json({ ok: true })
})
`
    const noopObs = (await extractHttpAstObligations(ts, await parse("noop.ts", noopCode), "noop.ts")).filter((o) => o.ruleId === "http/unauthenticated-mutation")
    expect(noopObs.length).toBe(1)
    expect(noopObs[0]!.safe).toBe(false)

    const customCode = `
import express from "express"
import { Hono } from "hono"
const app = express()
/** @screenproof-persistence */ declare const db: any
const api = new Hono()
/** @screenproof-identity */ declare function getVerifiedCaller(): { id: string } | null
function verifyCaller(req, res, next) {
  if (!getVerifiedCaller()) return res.status(401).end()
  next()
}
function noopHelper(req, res, next) { next() }
function wrapNoop(req, res, next) { return noopHelper(req, res, next) }
function wrapGuard(req, res, next) { return verifyCaller(req, res, next) }
app.post("/mw-safe", verifyCaller, async (req, res) => {
  await db.items.create(req.body)
  res.status(201).end()
})
app.post("/wrap-safe", wrapGuard, async (req, res) => {
  await db.items.create(req.body)
  res.status(201).end()
})
app.post("/wrap-noop", wrapNoop, async (req, res) => {
  await db.items.create(req.body)
  res.status(201).end()
})
app.post("/principal-safe", async (req, res) => {
  const who = await loadPrincipal(req)
  if (who === null || !who.admin) return res.status(403).end()
  await db.items.update(req.body)
  res.json({ ok: true })
})
api.post("/hono-noop", (_ctx, next) => next(), async (c) => {
  await db.items.create({})
  return c.json({ ok: true })
})
`
    const obs = (await extractHttpAstObligations(ts, await parse("custom.ts", customCode), "custom.ts")).filter((o) => o.ruleId === "http/unauthenticated-mutation")
    const bySymbol = new Map(obs.map((o) => [o.symbol, o.safe]))
    expect(bySymbol.get("POST /mw-safe")).toBe(true)
    expect(bySymbol.get("POST /wrap-safe")).toBe(true)
    expect(bySymbol.get("POST /wrap-noop")).toBe(false)
    expect(bySymbol.get("POST /principal-safe")).toBe(false)
    expect(bySymbol.get("POST /hono-noop")).toBe(false)
    const configuredPrincipal = (await extractHttpAstObligations(ts, await parse("custom.ts", customCode), "custom.ts", { authFunctions: ["loadPrincipal"] })).filter(
      (o) => o.ruleId === "http/unauthenticated-mutation"
    )
    expect(new Map(configuredPrincipal.map((o) => [o.symbol, o.safe])).get("POST /principal-safe")).toBe(true)

    const configuredCode = `
import express from "express"
const app = express()
/** @screenproof-persistence */ declare const db: any
app.post("/configured", verifyOrgCaller, async (req, res) => {
  await db.items.create(req.body)
  res.status(201).end()
})
`
    expect((await extractHttpAstObligations(ts, await parse("cfg.ts", configuredCode), "cfg.ts"))[0]?.safe).toBe(false)
    expect((await extractHttpAstObligations(ts, await parse("cfg.ts", configuredCode), "cfg.ts", { authFunctions: ["verifyOrgCaller"] }))[0]?.safe).toBe(true)
  })

  test("error-middleware ordering detects 4-arg handler registered before routes", async () => {
    const code = `
import express from "express"
const app = express()
app.use((err, req, res, next) => {
  res.status(500).json({ error: String(err) })
})
app.get("/boom", (req, res) => {
  res.json({ ok: true })
})
`
    const obs = (await extractHttpAstObligations(ts, await parse("order.ts", code), "order.ts")).filter((o) => o.ruleId === "http/error-middleware-order")
    expect(obs.length).toBe(1)
    expect(obs[0]!.safe).toBe(false)
  })

  test("http/ssrf-url-bypass synthesizes concrete Z3 QF_S attacker URLs and skips safe origin guards", async () => {
    const hasZ3 = findZ3Binary() !== undefined
    const bad = `
import express from "express"
import axios from "axios"
import got from "got"
const app = express()
app.get("/p1", async (req, res) => {
  const url = String(req.query.url)
  if (!url.startsWith("https://trusted.com")) return res.status(403).end()
  const r = await fetch(url)
  res.send(await r.text())
})
app.get("/p2", async (req, res) => {
  const url = String(req.query.url)
  if (!url.includes("trusted.com")) return res.status(403).end()
  const r = await axios.get(url)
  res.send(r.data)
})
app.get("/p3", async (req, res) => {
  const url = String(req.query.url)
  if (!url.endsWith("trusted.com")) return res.status(403).end()
  const r = await got(url)
  res.send(r.body)
})
`
    const badObs = (await extractHttpGuardObligations(ts, await parse("ssrf-bad.ts", bad), "ssrf-bad.ts")).filter((o) => o.ruleId === "http/ssrf-url-bypass")
    expect(badObs.filter((o) => !o.safe).length).toBe(3)
    for (const ob of badObs) {
      expectCleanWitness(ob.counterexample)
      if (hasZ3) expect(ob.counterexample!).toMatch(/trusted\.com|@/)
    }
    expect(badObs[0]!.counterexample!).toContain("https://trusted.com")
    expect(badObs[1]!.counterexample!).toContain("trusted.com")
    expect(badObs[2]!.counterexample!).toMatch(/trusted\.com$/)

    const good = `
import express from "express"
const app = express()
const ALLOWED = "https://trusted.com"
app.get("/safe1", async (req, res) => {
  const parsed = new URL(String(req.query.url))
  if (parsed.origin !== ALLOWED) return res.status(403).end()
  const r = await fetch(parsed.href)
  res.send(await r.text())
})
app.get("/safe2", async (req, res) => {
  const url = String(req.query.url)
  if (!url.startsWith("https://trusted.com/")) return res.status(403).end()
  const r = await fetch(url)
  res.send(await r.text())
})
app.get("/safe3", async (req, res) => {
  const r = await fetch(\`https://trusted.com/users/\${req.params.id}\`)
  res.send(await r.text())
})
`
    const goodObs = (await extractHttpGuardObligations(ts, await parse("ssrf-good.ts", good), "ssrf-good.ts")).filter((o) => o.ruleId === "http/ssrf-url-bypass")
    expect(goodObs.filter((o) => !o.safe)).toEqual([])

    const bypass = `import express from "express"\nconst app = express()
app.get("/ssrf", async (req, res) => { const url = String(req.query.url); if (new URL(url).hostname === "evil.example") return res.status(403).end(); res.send(await (await fetch(url)).text()) })
app.get("/ssrf2", async (req, res) => { const other = new URL("https://trusted.com"); const target = String(req.query.url); if (other.origin !== "https://trusted.com") return res.status(403).end(); res.send(await (await fetch(target)).text()) })`
    const bypassObs = (await extractHttpGuardObligations(ts, await parse("ssrf-bypass.ts", bypass), "ssrf-bypass.ts")).filter((o) => o.ruleId === "http/ssrf-url-bypass")
    expect(bypassObs.length).toBe(2)
    expect(bypassObs.every((o) => !o.safe)).toBe(true)
  })

  test("http/path-traversal-bypass synthesizes Z3 QF_S traversal witness and proves resolve+sep safe", async () => {
    const hasZ3 = findZ3Binary() !== undefined
    const bad = `
import express from "express"
import fs from "node:fs/promises"
import path from "node:path"
const app = express()
app.get("/f1", async (req, res) => {
  const baseDir = "/srv/uploads"
  const target = path.join(baseDir, String(req.query.file))
  if (!target.startsWith(baseDir)) return res.status(403).end()
  res.send(await fs.readFile(target, "utf8"))
})
app.get("/f2", async (req, res) => {
  const baseDir = "/srv/uploads"
  const name = String(req.query.file)
  if (name.includes("..")) return res.status(403).end()
  const target = path.resolve(baseDir, name)
  res.send(await fs.readFile(target, "utf8"))
})
`
    const badObs = (await extractHttpGuardObligations(ts, await parse("path-bad.ts", bad), "path-bad.ts")).filter((o) => o.ruleId === "http/path-traversal-bypass")
    expect(badObs.filter((o) => !o.safe).length).toBe(2)
    for (const ob of badObs) {
      expectCleanWitness(ob.counterexample)
      if (hasZ3) expect(ob.counterexample!.includes("-secret") || ob.counterexample!.includes("..") || ob.counterexample!.includes("/etc/")).toBe(true)
    }

    const good = `
import express from "express"
import fs from "node:fs/promises"
import path from "node:path"
const app = express()
app.get("/safe", async (req, res) => {
  const baseDir = "/srv/uploads"
  const resolved = path.resolve(baseDir, String(req.query.file))
  if (!resolved.startsWith(baseDir + path.sep)) return res.status(403).end()
  res.send(await fs.readFile(resolved, "utf8"))
})
`
    const goodObs = (await extractHttpGuardObligations(ts, await parse("path-good.ts", good), "path-good.ts")).filter((o) => o.ruleId === "http/path-traversal-bypass")
    expect(goodObs.filter((o) => !o.safe)).toEqual([])
    expect(goodObs.filter((o) => o.safe).length).toBe(1)

    const rootBypass = `import express from "express"\nimport fs from "node:fs/promises"\nimport path from "node:path"\nconst app = express()
app.get("/path", async (req, res) => { const resolved = path.resolve("/srv/uploads", String(req.query.file)); if (!resolved.startsWith("/")) return res.status(403).end(); res.send(await fs.readFile(resolved, "utf8")) })`
    const rootObs = (await extractHttpGuardObligations(ts, await parse("path-bypass.ts", rootBypass), "path-bypass.ts")).filter((o) => o.ruleId === "http/path-traversal-bypass")
    expect(rootObs.length).toBe(1)
    expect(rootObs[0]!.safe).toBe(false)
  })

  test("end-to-end verify detects bugs in examples/http fixtures with clean counterexamples", async () => {
    const doubleSendCode = readFileSync(DOUBLE_SEND_PATH, "utf8")
    const ssrfCode = readFileSync(SSRF_BYPASS_PATH, "utf8")
    const out = await httpFrameworkPlugin.verify({
      codeFiles: [
        { path: "examples/http/DoubleSendRoute.ts", code: doubleSendCode },
        { path: "examples/http/SsrfAllowlistBypass.ts", code: ssrfCode },
      ],
      tsxFiles: [],
      allProjectPaths: ["examples/http/DoubleSendRoute.ts", "examples/http/SsrfAllowlistBypass.ts"],
      timeoutMs: 15_000,
    })
    const codes = new Set(out.findings.map((f) => f.code))
    expect(codes.has("http/double-response")).toBe(true)
    expect(codes.has("http/unauthenticated-mutation")).toBe(true)
    expect(codes.has("http/ssrf-url-bypass")).toBe(true)
    expect(codes.has("http/path-traversal-bypass")).toBe(true)
    for (const f of out.findings) {
      expect(f.level).toBe("smt-proved")
      expect(f.message).not.toContain("DafnyDt!")
      expect(f.message).not.toContain("poly!")
      if (f.counterexample !== undefined) expectCleanWitness(f.counterexample)
    }
  }, 25_000)

  const nativeBayleaf = findBayleafBinary()
  const describeNative = nativeBayleaf !== undefined ? describe : describe.skip

  describeNative("native Bayleaf MiddlewareAuthKernel mutation refutation", () => {
    test("http/MiddlewareAuthKernel refutes mutant dropping userinfo check in CanonicalOriginAllowed", async () => {
      const source = readFileSync(KERNEL_PATH, "utf8")
      const target = "u.scheme == HTTPS && u.userinfo.None? && u.host in allowlist"
      const replacement = "u.scheme == HTTPS && u.host in allowlist"
      expect(source.split(target).length - 1).toBe(2)
      const mutated = source.replace(target, replacement)
      const res = await proveDafnyWithBayleaf(mutated, {
        fileName: "HttpMiddlewareAuthKernel_mutant_userinfo.dfy",
        ruleId: "screenproof/framework-spec/http/MiddlewareAuthKernel/mutant-userinfo",
        backend: "native",
        bayleafPath: nativeBayleaf,
        timeoutMs: 30_000,
      })
      expect(res.status).toBe("sat")
      expect(res.backendUsed).toBe("native")
    }, 45_000)

    test("http/MiddlewareAuthKernel refutes mutant dropping HasNoDotDot in CanonicalPathContained", async () => {
      const source = readFileSync(KERNEL_PATH, "utf8")
      const target = "HasNoDotDot(base) && HasNoDotDot(target) && IsSegmentPrefix(base, target)"
      const replacement = "IsSegmentPrefix(base, target)"
      expect(source.split(target).length - 1).toBe(1)
      const mutated = source.replace(target, replacement)
      const res = await proveDafnyWithBayleaf(mutated, {
        fileName: "HttpMiddlewareAuthKernel_mutant_dotdot.dfy",
        ruleId: "screenproof/framework-spec/http/MiddlewareAuthKernel/mutant-dotdot",
        backend: "native",
        bayleafPath: nativeBayleaf,
        timeoutMs: 30_000,
      })
      expect(res.status).toBe("sat")
      expect(res.backendUsed).toBe("native")
    }, 45_000)

    test("http/MiddlewareAuthKernel refutes mutant dropping arity4 check in ErrorMw", async () => {
      const source = readFileSync(KERNEL_PATH, "utf8")
      const target = "if arity4 && ctx.pendingError then"
      const replacement = "if ctx.pendingError then"
      expect(source.split(target).length - 1).toBe(1)
      const mutated = source.replace(target, replacement)
      const res = await proveDafnyWithBayleaf(mutated, {
        fileName: "HttpMiddlewareAuthKernel_mutant_arity4.dfy",
        ruleId: "screenproof/framework-spec/http/MiddlewareAuthKernel/mutant-arity4",
        backend: "native",
        bayleafPath: nativeBayleaf,
        timeoutMs: 30_000,
      })
      expect(res.status).toBe("sat")
      expect(res.backendUsed).toBe("native")
    }, 45_000)

    test("http/MiddlewareAuthKernel refutes mutant ignoring s.returned in StepResp", async () => {
      const source = readFileSync(KERNEL_PATH, "utf8")
      const target = "if s.returned then\n      s\n    else"
      const replacement = "if false then\n      s\n    else"
      expect(source.split(target).length - 1).toBe(1)
      const mutated = source.replace(target, replacement)
      const res = await proveDafnyWithBayleaf(mutated, {
        fileName: "HttpMiddlewareAuthKernel_mutant_return.dfy",
        ruleId: "screenproof/framework-spec/http/MiddlewareAuthKernel/mutant-return",
        backend: "native",
        bayleafPath: nativeBayleaf,
        timeoutMs: 30_000,
      })
      expect(res.status).toBe("sat")
      expect(res.backendUsed).toBe("native")
    }, 45_000)
  })
})
