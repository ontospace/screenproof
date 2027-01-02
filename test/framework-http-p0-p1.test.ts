// Paired safe/buggy regression tests for HTTP P0-2 (SSRF witness, REQ_PARAM_RE removal, guard helpers) and P1-5 (Fastify typed plugins, Hono OpenAPI/tRPC).
import { describe, expect, test } from "bun:test"
import * as ts from "../src/lang/ts"
import { parseSource } from "../src/lang/ts/client"
import { extractHttpAstObligations } from "../src/frameworks/http/extract"
import { extractHttpGuardObligations } from "../src/frameworks/http/guards"
import { buildSsrfSmt, extractSmtModelVar } from "../src/frameworks/http/guards-smt"
import { verifyUrlIpGuardHelper } from "../src/frameworks/http/ssrf-ip-guard"
import { httpFrameworkPlugin } from "../src/frameworks/http/plugin"
import { collectRegisteredRoutes } from "../src/frameworks/http/registrations"
import { validateSsrfWitness } from "../src/frameworks/http/witness-replay"
import { getOrCreateDataflowProgram } from "../src/verify/ts-dataflow"
import { runZ3Smt2 } from "../src/verify/smt"

const parse = async (file: string, code: string): Promise<ts.SourceFile> => await parseSource(file, code)

const assertValidWitness = (witness: string | undefined): void => {
  expect(witness).toBeDefined()
  expect(witness!).not.toBe("https://tr")
  const parsed = new URL(witness!)
  expect(parsed.protocol === "http:" || parsed.protocol === "https:").toBe(true)
  expect(parsed.hostname.includes(".") || parsed.hostname === "localhost" || parsed.hostname.startsWith("[")).toBe(true)
}

describe("HTTP P0-2: SSRF witness quality, request-source taint, and guard helper lowering", () => {
  test("1A. buildSsrfSmt synthesizes fast non-degenerate witnesses and validateSsrfWitness rejects https://tr", async () => {
    expect(validateSsrfWitness("https://tr", [])).toBe(false)
    expect(validateSsrfWitness("https://a", [])).toBe(false)
    expect(validateSsrfWitness("https://trusted.com.evil.example", [{ kind: "startsWith", value: "https://trusted.com" }])).toBe(true)
    expect(validateSsrfWitness("https://trusted.com@evil.example", [{ kind: "startsWith", value: "https://trusted.com" }])).toBe(true)
    expect(validateSsrfWitness("http://127.0.0.1/latest", [])).toBe(true)
    expect(validateSsrfWitness("http://[::1]/admin", [])).toBe(true)
    expect(validateSsrfWitness("http://localhost:3000/x", [])).toBe(true)

    const cases = [
      [],
      [{ kind: "startsWith" as const, value: "https://trusted.example" }],
      [
        { kind: "startsWith" as const, value: "https://trusted.example" },
        { kind: "notIncludes" as const, value: "@" },
      ],
      [{ kind: "includes" as const, value: "trusted.example" }],
      [{ kind: "endsWith" as const, value: "trusted.example" }],
    ]
    for (const guards of cases) {
      const t0 = performance.now()
      const res = await runZ3Smt2(buildSsrfSmt(guards), { logic: "QF_S", ruleId: "http/ssrf-url-bypass", timeoutMs: 5000 })
      expect(performance.now() - t0).toBeLessThan(1500)
      expect(res.status).toBe("sat")
      const witness = extractSmtModelVar(res.model, "u")
      assertValidWitness(witness)
      expect(validateSsrfWitness(witness!, guards)).toBe(true)
    }
  })

  test("1B. arbitrary helper param matching endpoint/url is not tainted; real route & Web Request handlers are tainted", async () => {
    const standaloneHelper = `
import type { Context } from "koa"
export async function request(method: "GET" | "POST", endpoint: string, accessToken: string) {
  return await fetch(endpoint, { method, headers: { Authorization: "Bearer " + accessToken } })
}
`
    const helperObs = await extractHttpGuardObligations(ts, await parse("passport.ts", standaloneHelper), "passport.ts")
    expect(helperObs).toEqual([])

    const routedCall = `
import express from "express"
const app = express()
async function request(method: "GET" | "POST", endpoint: string) {
  return await fetch(endpoint, { method })
}
app.get("/proxy", async (req, res) => {
  const r = await request("GET", String(req.query.endpoint))
  res.send(await r.text())
})
`
    const routedObs = (await extractHttpGuardObligations(ts, await parse("routed.ts", routedCall), "routed.ts")).filter((o) => o.ruleId === "http/ssrf-url-bypass")
    expect(routedObs.length).toBe(1)
    expect(routedObs[0]!.safe).toBe(false)
    expect(routedObs[0]!.proofLevel).toBe("smt-proved")
    assertValidWitness(routedObs[0]!.counterexample)

    const webReq = `
export async function GET(req: Request) {
  const target = new URL(req.url).searchParams.get("target") ?? ""
  return await fetch(target)
}
`
    const webObs = (await extractHttpGuardObligations(ts, await parse("route.ts", webReq), "route.ts")).filter((o) => o.ruleId === "http/ssrf-url-bypass")
    expect(webObs.length).toBe(1)
    expect(webObs[0]!.safe).toBe(false)
    assertValidWitness(webObs[0]!.counterexample)
  })

  test("1C. local guard helpers are lowered (safe proved, noop/weak refuted, external unmodeled inconclusive)", async () => {
    const safeOrigin = `
import express from "express"
const app = express()
function enforceOrigin(u: string) {
  const parsed = new URL(u)
  if (parsed.origin !== "https://trusted.example") throw new Error("blocked")
}
app.get("/safe", async (req, res) => {
  const target = String(req.query.url)
  enforceOrigin(target)
  res.send(await (await fetch(target)).text())
})
`
    const safeObs = (await extractHttpGuardObligations(ts, await parse("safe-helper.ts", safeOrigin), "safe-helper.ts")).filter((o) => o.ruleId === "http/ssrf-url-bypass")
    expect(safeObs.length).toBe(1)
    expect(safeObs[0]!.safe).toBe(true)

    const noopAndWeak = `
import express from "express"
const app = express()
function noopGuard(_u: string) {}
function weakGuard(u: string) {
  if (!u.startsWith("https://trusted.example")) throw new Error("blocked")
}
app.get("/noop", async (req, res) => {
  const target = String(req.query.url)
  noopGuard(target)
  res.send(await (await fetch(target)).text())
})
app.get("/weak", async (req, res) => {
  const target = String(req.query.url)
  weakGuard(target)
  res.send(await (await fetch(target)).text())
})
`
    const badObs = (await extractHttpGuardObligations(ts, await parse("bad-helpers.ts", noopAndWeak), "bad-helpers.ts")).filter((o) => o.ruleId === "http/ssrf-url-bypass")
    expect(badObs.length).toBe(2)
    expect(badObs.every((o) => !o.safe && !o.inconclusive && o.proofLevel === "smt-proved")).toBe(true)
    assertValidWitness(badObs[0]!.counterexample)
    assertValidWitness(badObs[1]!.counterexample)
    expect(badObs[1]!.counterexample!.startsWith("https://trusted.example")).toBe(true)

    const unmodeledExt = `
import express from "express"
import { mysteryCheck } from "external-pkg"
const app = express()
app.get("/ext", async (req, res) => {
  const target = String(req.query.url)
  await mysteryCheck(target)
  res.send(await (await fetch(target)).text())
})
`
    const extObs = (await extractHttpGuardObligations(ts, await parse("ext-guard.ts", unmodeledExt), "ext-guard.ts")).filter((o) => o.ruleId === "http/ssrf-url-bypass")
    expect(extObs.length).toBe(1)
    expect(extObs[0]!.safe).toBe(false)
    expect(extObs[0]!.inconclusive).toBe(true)
    expect(extObs[0]!.counterexample).toBeUndefined()
  })

  test("1C. ipaddr.js + dns.lookup SSRF guard helpers prove safe across relative imports and reject broken/bypass mutants", async () => {
    const makeSsrfLib = (opts: { dropProtocol?: boolean; brokenIp?: boolean; conjunctFalse?: boolean; earlyReturn?: boolean; mutatedHostArg?: boolean; rename?: boolean }) => `
import dns from "dns"
import { promisify } from "util"
import ipaddr from "ipaddr.js"
const dnsLookup = promisify(dns.lookup)
export function ${opts.rename ? "denyAddr" : "isBlockedIp"}(address: string): boolean {
  if (!ipaddr.isValid(address)) return false
  ${
    opts.brokenIp
      ? "return false"
      : opts.conjunctFalse
        ? 'const parsed = ipaddr.process(address)\n  const range = parsed.range()\n  return range !== "unicast" && false'
        : 'const parsed = ipaddr.process(address)\n  const range = parsed.range()\n  return range !== "unicast"'
  }
}
export async function ${opts.rename ? "checkHost" : "assertUrlAllowed"}(targetUrl: string, options: { allowPrivateNetwork?: boolean } = {}): Promise<void> {
  ${opts.earlyReturn ? "if (options?.allowPrivateNetwork) return" : ""}
  let url: URL
  try {
    url = new URL(targetUrl)
  } catch {
    throw new Error("Invalid URL")
  }
  ${opts.dropProtocol ? "" : 'if (url.protocol !== "https:" && url.protocol !== "http:") throw new Error("Disallowed protocol")'}
  const hostname = url.hostname.replace(/^\\[|\\]$/g, "")
  if (ipaddr.isValid(${opts.mutatedHostArg ? 'hostname + ".evil"' : "hostname"})) {
    if (${opts.rename ? "denyAddr" : "isBlockedIp"}(hostname)) throw new Error("Blocked IP")
    return
  }
  let addresses: { address: string }[]
  try {
    addresses = await dnsLookup(hostname, { all: true })
  } catch {
    throw new Error("DNS failed")
  }
  if (addresses.length === 0) throw new Error("Empty DNS")
  for (const { address } of addresses) {
    if (${opts.rename ? "denyAddr" : "isBlockedIp"}(address)) throw new Error("Blocked DNS IP")
  }
}
`
    const makeRoute = (fnName: string, callOpts: string) => `
import express from "express"
import { ${fnName} } from "./ssrf"
const app = express()
app.post("/claim", async (req, res) => {
  const claimUrl = String(req.body.claimUrl)
  const unknownOpts = req.body.opts
  await ${fnName}(claimUrl, ${callOpts})
  const response = await fetch(claimUrl, { redirect: "manual" })
  res.send(await response.text())
})
`
    const run = async (libCode: string, routeCode: string) =>
      await extractHttpGuardObligations(ts, await parse("routes/claim.ts", routeCode), "routes/claim.ts", {
        projectFiles: [
          { path: "routes/claim.ts", code: routeCode },
          { path: "routes/ssrf.ts", code: libCode },
        ],
      })

    const safe = (await run(makeSsrfLib({}), makeRoute("assertUrlAllowed", "{}"))).filter((o) => o.ruleId === "http/ssrf-url-bypass")
    expect(safe.length).toBe(1)
    expect(safe[0]!.safe).toBe(true)

    const safeFalseOpt = (await run(makeSsrfLib({}), makeRoute("assertUrlAllowed", "{ allowPrivateNetwork: false }"))).filter((o) => o.ruleId === "http/ssrf-url-bypass")
    expect(safeFalseOpt.length).toBe(1)
    expect(safeFalseOpt[0]!.safe).toBe(true)

    const renamed = (await run(makeSsrfLib({ rename: true }), makeRoute("checkHost", "{}"))).filter((o) => o.ruleId === "http/ssrf-url-bypass")
    expect(renamed.length).toBe(1)
    expect(renamed[0]!.safe).toBe(true)

    for (const [label, libOpts, callOpts] of [
      ["dropped protocol", { dropProtocol: true }, "{}"],
      ["broken isBlockedIp", { brokenIp: true }, "{}"],
      ["&& false disabling conjunct", { conjunctFalse: true }, "{}"],
      ["early return bypass", { earlyReturn: true }, "{}"],
      ["mutated hostname arg", { mutatedHostArg: true }, "{}"],
      ["allowPrivateNetwork: true", {}, "{ allowPrivateNetwork: true }"],
      ["unknown options variable", {}, "unknownOpts"],
      ["object spread options", {}, "{ ...unknownOpts }"],
    ] as const) {
      const obs = (await run(makeSsrfLib(libOpts), makeRoute("assertUrlAllowed", callOpts))).filter((o) => o.ruleId === "http/ssrf-url-bypass")
      expect(obs.length, label).toBe(1)
      expect(obs[0]!.safe, label).toBe(false)
    }
  })

  test("1D. verifyUrlIpGuardHelper stays sound (returns false) for dynamic config-derived allowedNetworks", async () => {
    const ssrfLib = `
import dns from "dns"
import { promisify } from "util"
import ipaddr from "ipaddr.js"
const dnsLookup = promisify(dns.lookup)
const NAT64_PREFIX = ipaddr.IPv6.parseCIDR("64:ff9b::/96")
const PRIVATE_IP_RANGES = ["private", "loopback", "uniqueLocal", "carrierGradeNat"]
export function isBlockedIp(address: string, { allowPrivateNetwork = false, allowedNetworks = [] }: { allowPrivateNetwork?: boolean; allowedNetworks?: string[] } = {}): boolean {
  if (!ipaddr.isValid(address)) return false
  const parsed = ipaddr.process(address)
  if (parsed instanceof ipaddr.IPv6 && parsed.match(NAT64_PREFIX)) {
    return ipaddr.fromByteArray(parsed.toByteArray().slice(12)).range() !== "unicast"
  }
  const range = parsed.range()
  return range !== "unicast" && !(PRIVATE_IP_RANGES.includes(range) && (allowPrivateNetwork || allowedNetworks.some((n) => n === address)))
}
export async function assertUrlAllowed(targetUrl: string, options: { allowPrivateNetwork?: boolean; allowedNetworks?: string[] } = {}): Promise<void> {
  let url: URL
  try { url = new URL(targetUrl) } catch { throw new Error("Invalid URL") }
  if (url.protocol !== "https:" && url.protocol !== "http:") throw new Error("Blocked protocol")
  const hostname = url.hostname.replace(/^\\[|\\]$/g, "")
  if (ipaddr.isValid(hostname)) {
    if (isBlockedIp(hostname, options)) throw new Error("Blocked IP")
    return
  }
  let addresses: { address: string }[]
  try { addresses = await dnsLookup(hostname, { all: true }) } catch { throw new Error("DNS failed") }
  if (addresses.length === 0) throw new Error("Empty DNS")
  for (const { address } of addresses) {
    if (isBlockedIp(address, options)) throw new Error("Blocked DNS IP")
  }
}
`
    const caller = `
import { assertUrlAllowed } from "./ssrf"
declare const config: { get(key: string): string[] }
const networkOptions = { allowedNetworks: config.get("simplefinAllowedNetworks") }
export async function claim(u: string) {
  await assertUrlAllowed(u, networkOptions)
}
`
    const prog = await getOrCreateDataflowProgram(ts, [
      { path: "src/util/ssrf.ts", code: ssrfLib },
      { path: "src/app-simplefin.ts", code: caller },
    ])
    const ssrfSf = prog.getSourceFile("src/util/ssrf.ts")!
    const fn = ssrfSf.statements.find((s): s is ts.FunctionDeclaration => ts.isFunctionDeclaration(s) && s.name?.text === "assertUrlAllowed")!
    const paramId = (await prog.symbolId(fn.parameters[0]!.name as ts.Identifier))!
    const callerSf = prog.getSourceFile("src/app-simplefin.ts")!
    let optArg: ts.Expression | undefined
    const visit = (n: ts.Node) => {
      if (ts.isCallExpression(n) && ts.isIdentifier(n.expression) && n.expression.text === "assertUrlAllowed") optArg = n.arguments[1]
      ts.forEachChild(n, visit)
    }
    visit(callerSf)
    expect(optArg).toBeDefined()
    expect(await verifyUrlIpGuardHelper(prog, fn, paramId, optArg)).toBe(false)
    expect(await verifyUrlIpGuardHelper(prog, fn, paramId, undefined)).toBe(false)
  })
})

describe("HTTP P1-5: Fastify typed plugins and Hono OpenAPI / tRPC extraction", () => {
  test("2A. extracts routes from FastifyPluginAsyncTypebox and FastifyInstance plugins (name-invariant)", async () => {
    const code = `
import type { FastifyPluginAsyncTypebox } from "@fastify/type-provider-typebox"
/** @screenproof-persistence */ declare const db: any
/** @screenproof-identity */ declare function getSession(): Promise<{ id: string } | null>
const plugin: FastifyPluginAsyncTypebox = async (srv) => {
  srv.post("/tasks", { schema: {} }, async (request, reply) => {
    await db.tasks.create(request.body)
    return reply.code(201).send({ ok: true })
  })
  srv.post("/tasks/safe", async (request, reply) => {
    if (!(await getSession())) return reply.code(401).send({ error: "unauthorized" })
    await db.tasks.create(request.body)
    return reply.code(201).send({ ok: true })
  })
  srv.get("/tasks/double", async (_request, reply) => {
    if (true) {
      reply.code(400).send({ error: "bad" })
    }
    reply.send({ ok: true })
  })
}
export default plugin
`
    const obs = await extractHttpAstObligations(ts, await parse("tasks.ts", code), "tasks.ts")
    const auth = obs.filter((o) => o.ruleId === "http/unauthenticated-mutation")
    expect(auth.map((o) => [o.symbol, o.safe])).toEqual([
      ["POST /tasks", false],
      ["POST /tasks/safe", true],
    ])
    const fpCode = `
import fp from "fastify-plugin"
import type { FastifyInstance } from "fastify"
/** @screenproof-persistence */ declare const db: any
export default fp(async (instance: FastifyInstance) => {
  instance.delete("/items/:id", async (_req, reply) => {
    await db.items.delete("1")
    return reply.code(204).send()
  })
})
`
    const fpObs = (await extractHttpAstObligations(ts, await parse("fp.ts", fpCode), "fp.ts")).filter((o) => o.ruleId === "http/unauthenticated-mutation")
    expect(fpObs.map((o) => [o.symbol, o.safe])).toEqual([["DELETE /items/:id", false]])
  })

  test("2B. extracts Hono OpenAPIHono openapi routes, trpcServer mounts, and createTRPCRouter mutations (name-invariant)", async () => {
    const openapiCode = `
import { createRoute, OpenAPIHono } from "@hono/zod-openapi"
import { trpcServer } from "@hono/trpc-server"
/** @screenproof-persistence */ declare const db: any
/** @screenproof-auth */ declare function verifyCaller(): Promise<void>
const app = new OpenAPIHono()
const fakeRouter = {}
app.use("/trpc/*", trpcServer({ router: fakeRouter }))
app.openapi(
  createRoute({
    method: "post",
    path: "/customers",
  }),
  async (c) => {
    await db.customers.create({})
    return c.json({ ok: true })
  }
)
app.openapi(
  createRoute({
    method: "post",
    path: "/customers/auth",
    middleware: [async (_c, next) => { await verifyCaller(); return next() }],
  }),
  async (c) => {
    await db.customers.create({})
    return c.json({ ok: true })
  }
)
`
    const prog = await getOrCreateDataflowProgram(ts, [{ path: "openapi.ts", code: openapiCode }])
    const reg = await collectRegisteredRoutes(prog, prog.getSourceFile("openapi.ts")!)
    expect(reg.trpcMounts?.length).toBe(1)
    expect(reg.trpcMounts?.[0]?.prefix).toBe("/trpc/*")

    const apiObs = await extractHttpAstObligations(ts, await parse("openapi.ts", openapiCode), "openapi.ts")
    const apiAuth = apiObs.filter((o) => o.ruleId === "http/unauthenticated-mutation")
    expect(apiAuth.map((o) => [o.symbol, o.safe])).toEqual([
      ["POST /customers", false],
      ["POST /customers/auth", true],
    ])

    const trpcInit = `
import { initTRPC } from "@trpc/server"
/** @screenproof-auth */ declare function checkSession(): Promise<void>
const t = initTRPC.create()
export const createTRPCRouter = t.router
export const openProcedure = t.procedure.use(async (opts) => { await checkSession(); return opts.next() })
export const protectedProcedure = t.procedure.use(async (opts) => opts.next())
`
    const trpcRouter = `
import { createTRPCRouter, openProcedure, protectedProcedure } from "./init"
/** @screenproof-persistence */ declare const db: any
export const itemsRouter = createTRPCRouter({
  safeWrite: openProcedure.mutation(async () => { await db.items.create({}) }),
  buggyWrite: protectedProcedure.mutation(async () => { await db.items.delete("1") }),
})
`
    const res = await httpFrameworkPlugin.verify({
      codeFiles: [
        { path: "trpc/init.ts", code: trpcInit },
        { path: "trpc/router.ts", code: trpcRouter },
      ],
      tsxFiles: [],
      allProjectPaths: ["trpc/init.ts", "trpc/router.ts"],
      onlyFiles: new Set(["trpc/router.ts"]),
      timeoutMs: 15_000,
    })
    expect(res.proved.map((p) => [p.ruleId, p.subject, p.level])).toEqual([["http/unauthenticated-mutation", "tRPC.safeWrite", "smt-proved"]])
    expect(res.findings.map((f) => [f.code, f.severity, f.level])).toEqual([["http/unauthenticated-mutation", "error", "smt-proved"]])
  }, 25_000)
})
