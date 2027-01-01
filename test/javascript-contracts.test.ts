// `//@` contracts, UI machines and JSX checks in JavaScript files, through the CLI.
import { afterEach, describe, expect, test } from "bun:test"
import { spawnSync } from "node:child_process"
import { mkdtempSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join, resolve } from "node:path"

const CLI = resolve(import.meta.dir, "../src/bin/screenproof.ts")
const scratch: string[] = []
afterEach(() => {
  for (const dir of scratch.splice(0)) rmSync(dir, { recursive: true, force: true })
})

const run = (command: string, files: Record<string, string>, targets: readonly string[]) => {
  const dir = mkdtempSync(join(tmpdir(), "sp-js-contracts-"))
  scratch.push(dir)
  for (const [name, code] of Object.entries(files)) writeFileSync(join(dir, name), code)
  const out = spawnSync(process.execPath, [CLI, command, ...targets, "--json", "--no-cache"], { cwd: dir, encoding: "utf8", timeout: 25_000 })
  return { status: out.status, json: JSON.parse(out.stdout) }
}

interface FileReport {
  readonly status: string
  readonly verifiedFunctions: readonly string[]
  readonly findings: readonly { readonly severity: string; readonly line: number; readonly message: string; readonly level?: string; readonly functionName?: string }[]
}
const contracts = (files: Record<string, string>, target: string): FileReport => run("contracts", files, [target]).json.files[0]

describe("contracts in JavaScript", () => {
  test("a typeof precondition gives the type of an untyped parameter", () => {
    const report = contracts(
      {
        "a.js": `//@ requires typeof n === "number" && n >= 0 && n <= 100
//@ ensures result >= n
export function up(n) { return n + 1 }

//@ requires typeof n === "number" && n >= 0 && n <= 100
//@ ensures result >= n
export function down(n) { return n - 1 }
`,
      },
      "a.js"
    )
    expect(report.status).toBe("sat")
    expect(report.verifiedFunctions).toEqual(["up"])
    expect(report.findings).toEqual([expect.objectContaining({ severity: "error", functionName: "down", line: 7, level: "smt-proved" })])
  })

  test("an untyped parameter is inconclusive and the message names the JSDoc tag", () => {
    const report = contracts({ "a.js": "//@ requires n >= 0\n//@ ensures result >= n\nexport function up(n) { return n }\n" }, "a.js")
    expect(report.status).toBe("unknown")
    expect(report.verifiedFunctions).toEqual([])
    expect(report.findings).toEqual([
      expect.objectContaining({
        severity: "inconclusive",
        line: 3,
        message: 'Cannot soundly verify "up": The parameter "n" of "up" has no type. Add a JSDoc type such as `@param {number} n`.',
      }),
    ])
  })

  test("a typeof precondition that conflicts with JSDoc does not prove the contract", () => {
    const report = contracts(
      { "a.js": '//@ requires typeof n === "string"\n//@ ensures result > 1\n/** @param {number} n @returns {number} */\nexport const bad = (n) => n\n' },
      "a.js"
    )
    expect(report.status).toBe("unknown")
    expect(report.verifiedFunctions).toEqual([])
  })

  test("a JSDoc default is a defaulted parameter", () => {
    const report = contracts(
      { "a.js": "//@ requires n >= 1 && n <= 9\n//@ ensures result >= 1\n/** @param {number} [n=3] @returns {number} */\nexport const pick = (n = 3) => n\n" },
      "a.js"
    )
    expect(report).toMatchObject({ status: "verified", verifiedFunctions: ["pick"] })
  })

  const main = `const { inc } = require("./lib.cjs")
//@ requires n >= 0 && n <= 100
//@ ensures result >= 1
/** @param {number} n @returns {number} */
function go(n) { return inc(n) }
exports.go = go
`
  const lib = "/** @param {number} n @returns {number} */\nfunction inc(n) { return n + 1 }\n"
  test("a contract follows a stable CommonJS export", () => {
    expect(contracts({ "lib.cjs": `${lib}module.exports = { inc }\n`, "main.cjs": main }, "main.cjs")).toMatchObject({ status: "verified", verifiedFunctions: ["go"] })
    const broken = contracts({ "lib.cjs": `${lib.replace("n + 1", "n")}module.exports = { inc }\n`, "main.cjs": main }, "main.cjs")
    expect(broken.findings).toEqual([expect.objectContaining({ severity: "error", functionName: "go", line: 5 })])
  })

  test("a reassigned or computed CommonJS export is inconclusive", () => {
    for (const tail of [
      "exports.inc = inc\nexports.inc = (n) => 0\n",
      'exports.inc = inc\nexports["in" + "c"] = (n) => 0\n',
      "exports.inc = inc\nObject.assign(exports, { inc: (n) => 0 })\n",
    ]) {
      const report = contracts({ "lib.cjs": lib + tail, "main.cjs": main }, "main.cjs")
      expect(report.status, tail).toBe("unknown")
      expect(report.verifiedFunctions, tail).toEqual([])
      expect(report.findings[0]?.severity, tail).toBe("inconclusive")
    }
  })
})

test("code that can change the required object makes the call inconclusive", () => {
  const lib = "/** @param {number} n @returns {number} */\nfunction inc(n) { return n + 1 }\nmodule.exports = { inc }\n"
  const go = "//@ requires n >= 0 && n <= 100\n//@ ensures result >= 1\n/** @param {number} n @returns {number} */\nfunction go(n) { return lib.inc(n) }\nexports.go = go\n"
  const files: Record<string, string> = {
    "lib.cjs": lib,
    "patch.cjs": 'require("./lib.cjs").inc = (n) => 0\n',
    "safe.cjs": `const lib = require("./lib.cjs")\n${go}`,
    "assign.cjs": `const lib = require("./lib.cjs")\nObject.assign(lib, { inc: (n) => 0 })\n${go}`,
    "computed.cjs": `const lib = require("./lib.cjs")\nlib["i" + "nc"] = (n) => 0\n${go}`,
    "passed.cjs": `const lib = require("./lib.cjs")\nchange(lib)\n${go}`,
    "other.cjs": `require("./patch.cjs")\nconst lib = require("./lib.cjs")\n${go}`,
  }
  const names = ["safe.cjs", "assign.cjs", "computed.cjs", "passed.cjs", "other.cjs"]
  const reports = run("contracts", files, names).json.files as FileReport[]
  expect(reports.map((r) => r.status)).toEqual(["verified", "unknown", "unknown", "unknown", "unknown"])
  expect(reports.slice(1).flatMap((r) => r.verifiedFunctions)).toEqual([])
})

describe("other commands accept JavaScript", () => {
  const machine = (close: string) => `/** @typedef {{ count: number, selected: number }} State */
/** @typedef {{ kind: "open" } | { kind: "close" } | { kind: "selectNext" }} Msg */
/** @returns {State} */
export const init = () => ({ count: 1, selected: 0 })
/**
 * @param {State} state
 * @param {Msg} msg
 * @returns {{ state: State }}
 */
export const update = (state, msg) => {
  if (msg.kind === "open" && state.count < 9) return { state: { count: state.count + 1, selected: state.selected } }
  if (msg.kind === "close") return { state: { count: 1, selected: ${close} } }
  return { state: { count: state.count, selected: state.selected + 1 < state.count ? state.selected + 1 : state.selected } }
}
/** @param {State} state @returns {boolean} */
export const invariant = (state) => state.count >= 1 && state.selected >= 0 && state.selected < state.count
`
  test("prove checks a JSDoc machine", () => {
    const bad = run("prove", { "tabs.js": machine("state.selected") }, ["tabs.js"])
    expect(bad.status).toBe(1)
    expect(bad.json.findings).toEqual([expect.objectContaining({ code: "prove/refuted", severity: "error" })])
    const safe = run("prove", { "tabs.js": machine("0") }, ["tabs.js"])
    expect(safe.status).toBe(0)
    expect(safe.json.findings).toEqual([])
    expect(safe.json.proved).toHaveLength(1)
  })

  test("check reports a click on a non-control element in a .jsx file", () => {
    const app = (tag: string) => ({ "App.jsx": `export const App = () => <${tag} onClick={() => {}}>Hi</${tag}>\n` })
    const bad = run("check", app("div"), [".", "--no-deep"]).json.findings as { code: string; location: string }[]
    expect(bad).toContainEqual(expect.objectContaining({ code: "non-control-click", location: "App.jsx:1" }))
    const safe = run("check", app("button"), [".", "--no-deep"]).json.findings as { code: string }[]
    expect(safe.filter((f) => f.code === "non-control-click")).toEqual([])
  })
})
