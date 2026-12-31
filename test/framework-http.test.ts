// lemmascript-exempt(test-harness): Tests HTTP server plugin, MiddlewareAuthKernel vacuity/soundness, Z3 QF_S SSRF/path synthesis, and Bayleaf composition.
import { afterAll, beforeAll, describe, expect, test } from "bun:test"
import { readFileSync } from "node:fs"
import { resolve } from "node:path"
import ts from "typescript"
import { extractHttpAstObligations } from "../src/frameworks/http/extract"
import { extractHttpGuardObligations } from "../src/frameworks/http/guards"
import { HTTP_CATALOG_RULES, httpFrameworkPlugin } from "../src/frameworks/http/plugin"
import { getFrameworkPlugin, registerFrameworkPlugin, unregisterFrameworkPlugin } from "../src/frameworks/registry"
import { findBayleafBinary, proveDafnyWithBayleaf } from "../src/verify/bayleaf"
import { findZ3Binary } from "../src/verify/smt"
import { checkDafnyVacuity } from "../src/verify/vacuity"

const REPO_ROOT = resolve(import.meta.dir, "..")
const KERNEL_PATH = resolve(REPO_ROOT, "specs/frameworks/http/MiddlewareAuthKernel.dfy")
const DOUBLE_SEND_PATH = resolve(REPO_ROOT, "example-bugs/http/DoubleSendRoute.ts")
const SSRF_BYPASS_PATH = resolve(REPO_ROOT, "example-bugs/http/SsrfAllowlistBypass.ts")

const parse = (file: string, code: string): ts.SourceFile => ts.createSourceFile(file, code, ts.ScriptTarget.ES2024, true, ts.ScriptKind.TS)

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
    expect(httpFrameworkPlugin.packages).toEqual(["express", "fastify", "hono", "koa", "@trpc/server"])
    expect(httpFrameworkPlugin.kernels[0]?.id).toBe("http/MiddlewareAuthKernel")
    expect(httpFrameworkPlugin.kernels[0]?.moduleName).toBe("HttpMiddlewareAuthKernel")
    expect(HTTP_CATALOG_RULES.map((r) => ("id" in r ? r.id : r[0]))).toEqual([
      "http/double-response",
      "http/unauthenticated-mutation",
      "http/ssrf-url-bypass",
      "http/path-traversal-bypass",
    ])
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

  test("cue returns false quickly on non-HTTP code and true for supported HTTP servers", () => {
    const start = performance.now()
    const nonHttp = httpFrameworkPlugin.cue({
      codeFiles: [{ path: "src/App.tsx", code: 'import { useState } from "react"\nexport const App = () => null' }],
      tsxFiles: [],
      allProjectPaths: ["src/App.tsx"],
    })
    expect(nonHttp).toBe(false)
    expect(performance.now() - start).toBeLessThan(15)

    for (const pkg of ["express", "fastify", "hono", "koa", "@trpc/server"]) {
      expect(
        httpFrameworkPlugin.cue({
          codeFiles: [{ path: "src/server.ts", code: `import server from "${pkg}"` }],
          tsxFiles: [],
          allProjectPaths: ["src/server.ts"],
        })
      ).toBe(true)
    }
  })

  test("http/double-response detects missing return and proves early-return / if-else safe", () => {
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
    const badObs = extractHttpAstObligations(ts, parse("bad.ts", bad), "bad.ts").filter((o) => o.ruleId === "http/double-response")
    expect(badObs.length).toBe(1)
    expect(badObs[0]!.safe).toBe(false)

    const good = `
import express from "express"
const app = express()
app.get("/a", (req, res) => {
  if (!req.query.id) {
    return res.status(400).json({ error: "missing" })
  }
  res.json({ ok: true })
})
app.get("/b", (req, res) => {
  if (!req.query.id) {
    res.status(400).json({ error: "missing" })
    return
  }
  res.json({ ok: true })
})
app.get("/c", (req, res) => {
  if (!req.query.id) {
    res.status(400).json({ error: "missing" })
  } else {
    res.json({ ok: true })
  }
})
app.get("/d", (req, res) => {
  res.status(200)
  res.json({ ok: true })
})
`
    const goodObs = extractHttpAstObligations(ts, parse("good.ts", good), "good.ts").filter((o) => o.ruleId === "http/double-response")
    expect(goodObs.filter((o) => !o.safe)).toEqual([])
    expect(goodObs.filter((o) => o.safe).length).toBe(3)
  })

  test("http/unauthenticated-mutation flags unguarded writes and accepts auth middleware / checks / GET", () => {
    const bad = `
import express from "express"
const app = express()
app.post("/items", async (req, res) => {
  await db.items.create(req.body)
  res.status(201).json({ ok: true })
})
app.delete("/items/:id", async (req, res) => {
  await db.items.delete(req.params.id)
  res.end()
})
const r = trpc.router({
  remove: publicProcedure.mutation(async () => {
    await db.items.delete("1")
  }),
})
`
    const badObs = extractHttpAstObligations(ts, parse("bad.ts", bad), "bad.ts").filter((o) => o.ruleId === "http/unauthenticated-mutation")
    expect(badObs.filter((o) => !o.safe).length).toBe(3)

    const good = `
import express from "express"
const app = express()
app.get("/items", async (req, res) => {
  res.json(await db.items.findMany())
})
app.post("/items", requireAuth, async (req, res) => {
  await db.items.create(req.body)
  res.status(201).json({ ok: true })
})
app.put("/items/:id", async (req, res) => {
  if (!req.user) return res.status(401).json({ error: "unauthorized" })
  await db.items.update(req.body)
  res.json({ ok: true })
})
const r = trpc.router({
  update: protectedProcedure.mutation(async () => {
    await db.items.update({ ok: true })
  }),
})
app.use(requireSession)
app.patch("/profile", async (req, res) => {
  await db.users.update(req.body)
  res.json({ ok: true })
})
`
    const goodObs = extractHttpAstObligations(ts, parse("good.ts", good), "good.ts").filter((o) => o.ruleId === "http/unauthenticated-mutation")
    expect(goodObs.filter((o) => !o.safe)).toEqual([])
    expect(goodObs.filter((o) => o.safe).length).toBe(4)
  })

  test("error-middleware ordering detects 4-arg handler registered before routes", () => {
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
    const obs = extractHttpAstObligations(ts, parse("order.ts", code), "order.ts").filter((o) => o.ruleId === "http/error-middleware-order")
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
    const badObs = (await extractHttpGuardObligations(ts, parse("ssrf-bad.ts", bad), "ssrf-bad.ts")).filter((o) => o.ruleId === "http/ssrf-url-bypass")
    expect(badObs.filter((o) => !o.safe).length).toBe(3)
    for (const ob of badObs) {
      expectCleanWitness(ob.counterexample)
      if (hasZ3) expect(ob.counterexample!).toContain("attacker.test")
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
    const goodObs = (await extractHttpGuardObligations(ts, parse("ssrf-good.ts", good), "ssrf-good.ts")).filter((o) => o.ruleId === "http/ssrf-url-bypass")
    expect(goodObs.filter((o) => !o.safe)).toEqual([])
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
    const badObs = (await extractHttpGuardObligations(ts, parse("path-bad.ts", bad), "path-bad.ts")).filter((o) => o.ruleId === "http/path-traversal-bypass")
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
    const goodObs = (await extractHttpGuardObligations(ts, parse("path-good.ts", good), "path-good.ts")).filter((o) => o.ruleId === "http/path-traversal-bypass")
    expect(goodObs.filter((o) => !o.safe)).toEqual([])
    expect(goodObs.filter((o) => o.safe).length).toBe(1)
  })

  test("end-to-end verify detects bugs in example-bugs/http fixtures with clean counterexamples", async () => {
    const doubleSendCode = readFileSync(DOUBLE_SEND_PATH, "utf8")
    const ssrfCode = readFileSync(SSRF_BYPASS_PATH, "utf8")
    const out = await httpFrameworkPlugin.verify({
      codeFiles: [
        { path: "example-bugs/http/DoubleSendRoute.ts", code: doubleSendCode },
        { path: "example-bugs/http/SsrfAllowlistBypass.ts", code: ssrfCode },
      ],
      tsxFiles: [],
      allProjectPaths: ["example-bugs/http/DoubleSendRoute.ts", "example-bugs/http/SsrfAllowlistBypass.ts"],
      timeoutMs: 15_000,
    })
    const codes = new Set(out.findings.map((f) => f.code))
    expect(codes.has("http/double-response")).toBe(true)
    expect(codes.has("http/unauthenticated-mutation")).toBe(true)
    expect(codes.has("http/ssrf-url-bypass")).toBe(true)
    expect(codes.has("http/path-traversal-bypass")).toBe(true)
    for (const f of out.findings) {
      expect(f.message).not.toContain("DafnyDt!")
      expect(f.message).not.toContain("poly!")
      if (f.counterexample !== undefined) expectCleanWitness(f.counterexample)
    }
  })
})
