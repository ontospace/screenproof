import { parseSource } from "../src/lang/ts/client"
import { describe, expect, test } from "bun:test"
import { buildHttpBatchModule } from "../src/frameworks/http/compose"
import { extractHttpAstObligations } from "../src/frameworks/http/extract"
import { httpFrameworkPlugin } from "../src/frameworks/http/plugin"
import * as ts from "../src/lang/ts"

const DOUBLE = "http/double-response"
const file = "routes/toy.ts"

const source = [
  'import make from "express"',
  "const server = make()",
  "const api = server",
  "const imposter = { get(_path, fn) { return fn } }",
  'imposter.get("/unregistered", (request, reply) => { reply.end(); reply.end() })',
  'api.get("/catch", (request, reply) => { const output = reply; try { output.end(); throw new Error("toy") } catch { reply.end() } })',
  'server.get("/finally", (request, answer) => { try { return answer.end() } finally { answer.end() } })',
  'api.get("/safe", (request, reply) => { const condition = request.query.flag; if (condition) reply.end(); if (!condition) reply.end() })',
  'api.get("/switch", (request, reply) => { switch (request.query.flag) { case "a": reply.end(); case "b": reply.end(); break } })',
  'api.get("/shadow", (request, reply) => { function irrelevant() { const reply = { end() {} }; reply.end(); reply.end() } irrelevant(); reply.end() })',
  'api.get("/callback", (request, reply) => { [1, 2].forEach(() => { reply.end() }) })',
  'api.get("/next", (request, reply, walk) => { walk(); reply.end() }, (request, reply) => { reply.end() })',
  'api.get("/incomplete", (request, reply) => { if (request.query.flag) callback(reply); else reply.end(); if (request.query.flag) reply.end() })',
].join("\n")

describe("HTTP response protocol", () => {
  test("checks receiver identity, exceptional completion, shared branch inputs, and callbacks", async () => {
    const out = await httpFrameworkPlugin.verify({
      codeFiles: [{ path: file, code: source }],
      tsxFiles: [],
      allProjectPaths: [file],
      bayleafBackend: "native",
      timeoutMs: 15_000,
    })
    const findings = out.findings.filter((f) => f.code === DOUBLE)
    const actual = findings.filter((f) => f.severity === "error")
    expect(actual.map((f) => f.location)).toEqual([6, 7, 9, 11, 12].map((line) => `${file}:${line}`))
    expect(actual.every((f) => f.level === "smt-proved" && f.counterexample?.includes("attempts the second response"))).toBe(true)
    expect(findings.filter((f) => f.severity === "inconclusive").map((f) => f.location)).toEqual([`${file}:13`])
    expect(out.proved.filter((p) => p.ruleId === DOUBLE).map((p) => [p.subject, p.level])).toEqual([["GET /safe", "smt-proved"]])

    const obligations = await extractHttpAstObligations(ts, await parseSource(file, source), file)
    const dafny = buildHttpBatchModule("ResponseRoutes", obligations)
    expect(dafny).toContain("StepResp(state, SendAndEnd)")
    expect(dafny).toContain("assert SingleResponseSafe(state)")
    expect(dafny).toContain("input0: nat")

    // Execute the same toy handlers with an in-memory Express-shaped registration table.
    type Callback = (request: object, reply: { end(): void }, next: () => void) => void
    const routes = new Map<string, Callback[]>()
    const make = () => ({ get: (path: string, ...handlers: Callback[]) => routes.set(path, handlers) })
    const body = source.split("\n").slice(1).join("\n")
    const loadFixture = new Function("make", body)
    loadFixture(make)
    const run = (path: string, flag: boolean): number => {
      let sends = 0
      let index = 0
      const reply = {
        end() {
          sends++
        },
      }
      const request = { query: { flag } }
      const next = (): void => {
        routes.get(path)?.[index++]?.(request, reply, next)
      }
      next()
      return sends
    }
    expect([run("/catch", false), run("/finally", false), run("/callback", false), run("/next", false)]).toEqual([2, 2, 2, 2])
    expect([run("/safe", true), run("/safe", false)]).toEqual([1, 1])
  }, 25_000)
})
