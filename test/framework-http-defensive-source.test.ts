import { describe, expect, test } from "bun:test"
import { httpFrameworkPlugin } from "../src/frameworks/http/plugin"

const source = [
  'import boot from "express"',
  'import * as paths from "node:path/posix"',
  'import { readFile } from "node:fs/promises"',
  "const app = boot()",
  'const directory = "/toy/public"',
  'const origins = new Set(["https://toy.example"])',
  'app.get("/destination", async (req, reply) => {',
  "  const parsed = new URL(String(req.query.destination))",
  "  const actual = parsed",
  "  if (!origins.has(actual.origin)) return reply.end()",
  "  return reply.send(await fetch(parsed))",
  "})",
  'app.get("/document", async (req, reply) => {',
  "  const filename = paths.resolve(directory, String(req.query.file))",
  "  if (!filename.startsWith(directory + paths.sep)) return reply.end()",
  "  return reply.send(await readFile(filename))",
  "})",
].join("\n")

describe("HTTP defensive source proofs", () => {
  test("checks the URL and path objects at their actual sinks without an unrelated solver lemma", async () => {
    const path = "toy/guards.ts"
    const rules = new Set(["http/ssrf-url-bypass", "http/path-traversal-bypass"])
    const result = await httpFrameworkPlugin.verify({ codeFiles: [{ path, code: source }], tsxFiles: [], allProjectPaths: [path], enabledRuleIds: rules, skipSmt: true })
    expect(result.findings).toEqual([])
    expect(result.proved.map((p) => [p.ruleId, p.subject, p.level])).toEqual([
      ["http/ssrf-url-bypass", "parsed", "static-ir-proved"],
      ["http/path-traversal-bypass", "filename", "static-ir-proved"],
    ])
    expect(result.proved.every((p) => p.detail.includes("forward CFG fixed point"))).toBe(true)
  })
})
