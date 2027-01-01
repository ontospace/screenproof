import { describe, expect, test } from "bun:test"
import { httpFrameworkPlugin } from "../src/frameworks/http/plugin"

const code = [
  'import bootstrap, { Router } from "express"',
  "/** @screenproof-auth */ declare function check(): Promise<void>",
  "/** @screenproof-write */ declare function storeEvent(): Promise<void>",
  "const root = bootstrap()",
  "const alias = root",
  "const neighbor = Router()",
  "async function permit(_request, _reply, continueRoute) { await check(); return continueRoute() }",
  'root.use("/segment", permit)',
  'alias.post("/segment/record", async (_req, answer) => { await storeEvent(); answer.end() })',
  'root.post("/segment-other/record", async (_req, answer) => { await storeEvent(); answer.end() })',
  'neighbor.post("/segment/record", async (_req, answer) => { await storeEvent(); answer.end() })',
  'root.post("/branch", async (request, answer) => { if (request.query.selected) await check(); await storeEvent(); answer.end() })',
  'root.post("/unknown", middlewareFromAnotherModule, async (_req, answer) => { await storeEvent(); answer.end() })',
].join("\n")
const id = "http/unauthenticated-mutation"

describe("HTTP declared source contracts", () => {
  test("composes verified middleware on the same router and matching segment boundary", async () => {
    const file = "toy.ts"
    const result = await httpFrameworkPlugin.verify({
      codeFiles: [{ path: file, code }],
      tsxFiles: [],
      allProjectPaths: [file],
      bayleafBackend: "native",
      timeoutMs: 15_000,
    })
    expect(result.proved.filter((p) => p.ruleId === id).map((p) => [p.subject, p.level])).toEqual([["POST /segment/record", "smt-proved"]])
    expect(result.findings.filter((f) => f.code === id).map((f) => [f.location, f.severity, f.level])).toEqual([
      ["toy.ts:10", "error", "smt-proved"],
      ["toy.ts:11", "error", "smt-proved"],
      ["toy.ts:12", "error", "smt-proved"],
      ["toy.ts:13", "inconclusive", undefined],
    ])
    expect(result.findings.filter((f) => f.code === id && f.severity === "error").every((f) => f.counterexample?.includes("storeEvent"))).toBe(true)
  }, 25_000)
  test("finds a route on an imported router and composes earlier module middleware", async () => {
    const setup = "server/toy-server.ts"
    const routes = "server/toy-routes.ts"
    const module = [
      'import express from "express"',
      "/** @screenproof-auth */ declare function validate(): Promise<void>",
      "export const app = express.Router()",
      'app.use("/bound", async (_q, _r, step) => { await validate(); return step() })',
    ].join("\n")
    const entry = [
      'import { app as a } from "./toy-server"',
      "/** @screenproof-write */ declare function persistEntry(): Promise<void>",
      'a.post("/bound/:name", async (_q, r) => { await persistEntry(); r.end() })',
    ].join("\n")
    const result = await httpFrameworkPlugin.verify({
      codeFiles: [
        { path: setup, code: module },
        { path: routes, code: entry },
      ],
      tsxFiles: [],
      allProjectPaths: [setup, routes],
      onlyFiles: new Set([routes]),
      bayleafBackend: "native",
      timeoutMs: 15_000,
    })
    expect(result.findings).toEqual([])
    expect(result.proved.map((p) => [p.ruleId, p.file, p.subject])).toEqual([[id, routes, "POST /bound/:name"]])
  }, 25_000)
})
