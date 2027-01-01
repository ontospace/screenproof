import { afterEach, describe, expect, test } from "bun:test"
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join, resolve } from "node:path"
import type { ReceiptFinding, VerificationReceipt } from "../src/receipt"

const folders: string[] = []
const code = [
  'import { useState } from "react"',
  "export function Cart(){",
  " const [count, setCount]=useState(0)",
  ' return <button type="button" onClick={()=>{ setCount(count+1);setCount(count+1) }}>{count}</button>',
  "}",
  "",
].join("\n")
const rule = "react/lost-updates"
const fixture = () => {
  const root = mkdtempSync(join(tmpdir(), "sp-preview-"))
  folders.push(root)
  const dir = "Joe's cart $1"
  const sub = join(root, dir)
  mkdirSync(sub)
  const file = join(sub, "Cart.tsx")
  writeFileSync(file, code)
  const run = <T = VerificationReceipt>(...flags: string[]) => {
    const res = Bun.spawnSync({
      cmd: [process.execPath, resolve(import.meta.dir, "../src/bin/screenproof.ts"), "check", dir, "--no-config", "--cache-dir", join(root, "cache"), "--rule", rule, ...flags],
      cwd: root,
      timeout: 20000,
    })
    const stdout = res.stdout.toString("utf8")
    const stderr = res.stderr.toString("utf8")
    expect(stdout, stderr).toStartWith("{")
    return { body: JSON.parse(stdout) as T, status: res.exitCode, stderr }
  }
  return { root, file, dir, run, read: () => readFileSync(file, "utf8") }
}
afterEach(() => {
  for (const dir of folders.splice(0)) rmSync(dir, { recursive: true, force: true })
})
type AgentReceipt = { findings: (ReceiptFinding & { fixable: boolean })[]; nextCommands: string[] }

describe("CLI autofix reporting", () => {
  test("one same-line update batch has one actionable location across SARIF, agent output and unified diffs", () => {
    const f = fixture()
    const col = code.split("\n")[3]!.lastIndexOf("setCount(") + 1
    const sarif = f.run<{ runs: { results: { ruleId: string; locations: { physicalLocation: { region: { startLine: number; startColumn: number } } }[] }[] }[] }>(
      "--format",
      "sarif",
      "--diff"
    )
    expect(sarif.status).toBe(1)
    const results = sarif.body.runs[0]!.results
    expect(results).toHaveLength(1)
    expect(results[0]!.ruleId).toBe(rule)
    expect(results[0]!.locations[0]!.physicalLocation.region).toMatchObject({ startLine: 4, startColumn: col })
    expect(sarif.stderr.match(/^@@ /gm)).toHaveLength(1)
    const agent = f.run<AgentReceipt>("--agent", "--fix", "--diff", "--dry-run")
    expect(agent.status).toBe(1)
    expect(agent.body.findings).toHaveLength(1)
    expect(agent.body.findings[0]).toMatchObject({ location: f.dir + "/Cart.tsx:4", column: col, fixable: true })
    expect(agent.body.nextCommands[0]).toContain("'Joe'\\''s cart $1'")
    expect(agent.body.nextCommands[0]).toContain("--no-config --rule " + rule + " --fix --dry-run --diff")
    expect(f.read()).toBe(code)
  }, 30000)
  test("apply writes only a fresh receipt and an empty baseline, then becomes a no-op", () => {
    const f = fixture()
    const receipt = join(f.root, "report.json")
    const baseline = join(f.root, "baseline.json")
    const before = f.run("--json")
    expect(before.status).toBe(1)
    const fixed = f.run("--format", "json", "--fix", "--receipt", receipt, "--update-baseline", baseline)
    expect(fixed.stderr).toContain("Rechecking edited sources")
    expect(fixed.status).toBe(0)
    expect(fixed.body.findings).toEqual([])
    expect(fixed.body.digest).not.toBe(before.body.digest)
    expect(JSON.parse(readFileSync(receipt, "utf8"))).toMatchObject({ digest: fixed.body.digest, passed: true, findings: [] })
    expect(readFileSync(baseline, "utf8")).not.toContain(rule)
    const rewritten = f.read()
    expect(rewritten.match(/setCount\(\(prev\) => prev\+1\)/g)).toHaveLength(2)
    const repeat = f.run("--json", "--fix", "--diff")
    expect(repeat.status).toBe(0)
    expect(repeat.stderr).toContain("0 edit(s)")
    expect(repeat.body.digest).toBe(fixed.body.digest)
    expect(f.read()).toBe(rewritten)
  }, 40000)
  test("one replacement is safe and does not prompt for an edit", () => {
    const f = fixture()
    const single = code.replace("setCount(count+1);", "")
    writeFileSync(f.file, single)
    const safe = f.run<AgentReceipt>("--agent", "--fix")
    expect(safe.status).toBe(0)
    expect(safe.body.findings).toEqual([])
    expect(safe.body.nextCommands).toEqual([])
    expect(f.read()).toBe(single)
  }, 20000)
  test("a partial project scan does not rewrite any file or offer an apply command", () => {
    const f = fixture()
    writeFileSync(join(f.root, f.dir, "Z.tsx"), code)
    const partial = f.run<AgentReceipt>("--agent", "--fix", "--max-files", "1", "--strict")
    expect(partial.stderr).toContain("Auto-fix skipped")
    expect(partial.body.findings.every((x) => !x.fixable)).toBe(true)
    expect(partial.body.nextCommands.every((c) => !c.includes("--fix"))).toBe(true)
    expect(f.read()).toBe(code)
    expect(readFileSync(join(f.root, f.dir, "Z.tsx"), "utf8")).toBe(code)
  }, 20000)
})
