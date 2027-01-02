// JavaScript files through the `check` command. Each bug has a safe pair.
import { afterEach, describe, expect, test } from "bun:test"
import { mkdtempSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join, resolve } from "node:path"
import type { VerificationReceipt } from "../src/receipt"

const CLI = resolve(import.meta.dir, "../src/bin/screenproof.ts")

const scratch: string[] = []
afterEach(() => {
  for (const dir of scratch.splice(0)) rmSync(dir, { recursive: true, force: true })
})

const project = (files: Record<string, string>): string => {
  const dir = mkdtempSync(join(tmpdir(), "sp-js-"))
  scratch.push(dir)
  for (const [name, code] of Object.entries(files)) writeFileSync(join(dir, name), code)
  return dir
}

const verify = async (files: Record<string, string>, only: string) => {
  const run = Bun.spawn([process.execPath, CLI, "check", project(files), "--json", "--no-cache", "--no-config", "--no-deep"], { stdout: "pipe", stderr: "ignore" })
  const receipt = JSON.parse(await new Response(run.stdout).text()) as VerificationReceipt
  const findings = receipt.findings.filter((f) => f.code === only)
  return {
    findings: findings.map((f) => `${f.severity} ${f.location} ${f.level ?? "unverified"}`).toSorted(),
    messages: findings.map((f) => f.message),
    witnesses: findings.map((f) => f.counterexample),
    proved: receipt.proved.filter((p) => p.ruleId === only).map((p) => `${p.subject} ${p.level}`),
  }
}

describe("sites with no model stay visible", () => {
  test("a read from an unresolved receiver is inconclusive, and a guarded typed read is proved", async () => {
    const open = await verify({ "a.js": "export function last() {\n  const rows = fetchRows()\n  return rows[rows.length]\n}\n" }, "ts/bounds-out-of-range")
    expect(open.findings).toEqual(["inconclusive a.js:3 unverified"])
    expect(open.messages[0]).toContain("receiver length is unmodelled")
    expect(open.proved).toEqual([])
    const safe = await verify({ "a.js": "/** @param {number[]} rows */\nexport const last = (rows) => (rows.length > 0 ? rows[rows.length - 1] : 0)\n" }, "ts/bounds-out-of-range")
    expect(safe.findings).toEqual([])
    expect(safe.proved).toEqual(["a.js:2 smt-proved"])
  })

  test("a divisor from an unresolved call is inconclusive", async () => {
    const open = await verify({ "a.js": "export const rate = () => 1 / fetchCount()\n" }, "ts/div-by-zero")
    expect(open.findings).toEqual(["inconclusive a.js:1 unverified"])
    expect(open.messages[0]).toContain("divisor coercion is unmodelled")
  })
})

describe("untyped parameters", () => {
  const rule = "ts/div-by-zero"
  test("zero reaches an unguarded divisor, and a typeof guard proves it safe", async () => {
    const bug = await verify({ "a.js": "export function rate(a, b) { return a / b }\n" }, rule)
    expect(bug.findings).toEqual(["error a.js:1 smt-proved"])
    expect(bug.witnesses).toEqual(["b = 0, divisor = 0"])
    const safe = await verify({ "a.js": 'export function rate(a, b) { return typeof b !== "number" || b === 0 ? 0 : a / b }\n' }, rule)
    expect(safe.findings).toEqual([])
    expect(safe.proved).toEqual(["a.js:1 smt-proved"])
  })

  test("a guard for the number zero does not stop false or null", async () => {
    const coerced = await verify({ "a.js": "export function rate(b) { return b === 0 ? 0 : 1 / b }\n" }, rule)
    expect(coerced.findings).toEqual(["error a.js:1 smt-proved"])
    expect(coerced.witnesses[0]).toMatch(/b = false|b is null/)
  })

  test("a text input has no numeric model, so a truthiness guard is inconclusive", async () => {
    const text = await verify({ "a.js": "export function rate(b) { return b ? 1 / b : 0 }\n" }, rule)
    expect(text.findings).toEqual(["inconclusive a.js:1 unverified"])
    expect(text.proved).toEqual([])
  })

  test("loose equality matches null, undefined and false as JavaScript does", async () => {
    const guard = (condition: string) =>
      verify(
        { "a.js": `export function rate(b) {\n  if (typeof b === "string" || typeof b === "object" && b !== null) return 0\n  return ${condition} ? 0 : 1 / Number(b)\n}\n` },
        rule
      )
    expect((await guard("b == null")).findings).toContain("error a.js:3 smt-proved")
    const safe = await verify({ "a.js": 'export function rate(b) {\n  if (typeof b !== "number" && typeof b !== "boolean") return 0\n  return b == 0 ? 0 : 1 / b\n}\n' }, rule)
    expect(safe.findings).toEqual([])
    expect(safe.proved).toEqual(["a.js:3 smt-proved"])
  })

  test("more untyped inputs than the split permits stay inconclusive", async () => {
    const many = await verify({ "a.js": "export function rate(a, b, c, d) { return a / d }\n" }, rule)
    expect(many.findings).toEqual(["inconclusive a.js:1 unverified"])
  })
})

describe("CommonJS modules", () => {
  const rule = "ts/div-by-zero"
  const share = "/** @param {number} a @param {number} b */\nfunction share(a, b) { return b === undefined ? 0 : a / b }\n"
  const forms: Record<string, readonly [string, string, string]> = {
    "an object with destructuring": ["module.exports = { share }\n", 'const { share } = require("./lib.cjs")\n', "share"],
    "a named export with member access": ["exports.share = share\n", 'const lib = require("./lib.cjs")\n', "lib.share"],
    "a module.exports property": ["module.exports.share = share\n", 'const lib = require("./lib.cjs")\n', "lib.share"],
    "a function as the module": ["module.exports = share\n", 'const share = require("./lib.cjs")\n', "share"],
  }
  for (const [name, [exported, imported, call]] of Object.entries(forms)) {
    test(`follows ${name}`, async () => {
      const run = (divisor: number) => verify({ "lib.cjs": share + exported, "main.cjs": `${imported}exports.run = () => ${call}(10, ${divisor})\n` }, rule)
      expect((await run(0)).findings).toContain("error main.cjs:2 static-ir-proved")
      expect((await run(5)).findings.filter((f) => f.includes("main.cjs"))).toEqual([])
    })
  }

  test("a computed export is inconclusive", async () => {
    const out = await verify({ "a.cjs": "exports[process.env.NAME] = (n) => 1\nexports.rate = () => 1 / 1\nexports.bad = (/** @type {number} */ n) => 1 / n\n" }, rule)
    expect(out.proved.filter((p) => p.startsWith("a.cjs:3"))).toEqual([])
    expect(out.findings.every((f) => f.startsWith("inconclusive"))).toBe(true)
    expect(out.findings).toContain("inconclusive a.cjs:3 unverified")
  })
})
