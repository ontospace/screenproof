import { afterEach, expect, test } from "bun:test"
import { spawn, spawnSync } from "node:child_process"
import { existsSync, mkdirSync, mkdtempSync, rmSync, watch, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { dirname, join, resolve } from "node:path"
import type { ContractsReport } from "../src/bin/contracts-report"
import { includesContractShard, parseContractShard } from "../src/bin/contracts-targets"

const root = resolve(import.meta.dir, "..")
const cli = join(root, "src/bin/screenproof.ts")
const scratch: string[] = []

const makeProject = () => {
  const path = mkdtempSync(join(tmpdir(), "sp-contracts-"))
  scratch.push(path)
  const write = (name: string, content: string): string => {
    const file = join(path, name)
    mkdirSync(dirname(file), { recursive: true })
    writeFileSync(file, content)
    return file
  }
  const exec = (args: readonly string[], cwd = path, env: NodeJS.ProcessEnv = {}) => {
    const result = spawnSync(process.execPath, [cli, "contracts", ...args], { cwd, env: { ...process.env, ...env }, encoding: "utf8", timeout: 25_000 })
    if (result.error !== undefined) throw result.error
    return result
  }
  const run = (args: readonly string[], cwd = path, env?: NodeJS.ProcessEnv): ContractsReport => {
    const result = exec([...args, "--json"], cwd, env)
    if (result.status === null || !result.stdout) throw new Error(`contracts exited ${result.status} without a complete JSON result. ${result.stderr}`)
    const report = JSON.parse(result.stdout) as ContractsReport
    expect(report.exitCode).toBe(result.status)
    return report
  }
  return { path, write, exec, run }
}

afterEach(() => {
  for (const path of scratch.splice(0)) rmSync(path, { recursive: true, force: true })
})

const safeContract = String.raw`//@ ensures \result == input
export function keep(input: boolean): boolean { return input }
`

test("contracts verifies a scoped manifest, resolves local aliases, and replays a helper mutation", () => {
  const project = makeProject()
  project.write("tsconfig.json", '{"compilerOptions":{"paths":{"@model/*":["./model/*"]}}}')
  project.write("model/index.ts", 'export { invert as toggle } from "./invert.js"')
  project.write("model/invert.ts", "export const invert = (input: boolean): boolean => !input")
  const marker = join(project.path, "executed.txt")
  project.write(
    "src/flip flag.ts",
    String.raw`
import { toggle } from "@model/index"
import { writeFileSync } from "node:fs"
writeFileSync(${JSON.stringify(marker)}, "This source was executed")

//@ ensures \result != input
//@ ensures input ==> !\result
export function flip(input: boolean): boolean { return toggle(input) }
`
  )
  project.write("src/stable.ts", safeContract)
  project.write("src/decoy.ts", 'export const sample = "//@ ensures anExampleOnly"')
  const manifest = project.write("screenproof-files.txt", '# manifest\r\n"src/flip flag.ts" 12 --isolate-assertions\r\n\r\nsrc/stable.ts\r\n')
  const opts = ["--manifest", manifest, "--jobs", "2", "--coverage", "src", "--cache-dir", join(project.path, "vc-cache")]
  const safe = project.run(opts, root)
  expect(safe).toMatchObject({ passed: true, exitCode: 0, jobs: 2, targetCount: 2, selectedCount: 2, coverageIssues: [] })
  expect(safe.files.map((file) => file.filePath)).toEqual(["src/flip flag.ts", "src/stable.ts"])
  const isolated = safe.files[0]!
  expect(isolated).toMatchObject({ status: "verified", level: "smt-proved", isolateAssertions: true, timeoutMs: 12_000, manifestLine: 2, verifiedFunctions: ["flip"] })
  expect(isolated.receipt).toMatchObject({ engine: "bayleaf", status: "verified" })
  expect(isolated.receipt?.assertionCount).toBeGreaterThanOrEqual(2)
  expect(isolated.members.filter((member) => member.name.endsWith(".flip"))).toHaveLength(2)
  expect(existsSync(marker)).toBe(false)

  const warm = project.run(opts, root)
  expect(warm.files[0]).toMatchObject({ status: "verified", cached: true, receipt: isolated.receipt })
  const unisolated = project.run(["src/flip flag.ts", "--no-cache"])
  expect(unisolated.files[0]).toMatchObject({ status: "verified", isolateAssertions: false, sourceDigest: isolated.sourceDigest })
  expect(unisolated.files[0]?.receipt?.queryDigest).not.toBe(isolated.receipt?.queryDigest)
  expect(unisolated.files[0]?.members.filter((member) => member.name.endsWith(".flip"))).toHaveLength(1)
  const text = project.exec(["src/stable.ts", "--format", "pretty"])
  expect(text.status).toBe(0)
  expect(text.stdout).toContain("src/stable.ts [verified]")
  expect(text.stdout).toContain("bayleaf sp1-")

  project.write("model/invert.ts", "export const invert = (input: boolean): boolean => input")
  const failed = project.run(opts, root)
  expect(failed).toMatchObject({ passed: false, exitCode: 1 })
  expect(failed.files[0]).toMatchObject({ status: "sat", verifiedCount: 0, sourceDigest: isolated.sourceDigest })
  expect(failed.files[0]?.receipt).toBeUndefined()
  expect(failed.files[0]?.findings).toContainEqual(
    expect.objectContaining({ ruleId: "ts/contract-violation", functionName: "flip", level: "smt-proved", filePath: "src/flip flag.ts" })
  )
  const witness = failed.files[0]?.counterexamples[0]
  expect(witness).toMatchObject({ functionName: "flip", replayed: true, confirmedObligation: true })
  const binding = /input = (true|false), result = (true|false)/.exec(witness?.bindings ?? "")
  expect(binding).not.toBeNull()
  expect(binding?.[1]).toBe(binding?.[2])
  expect(failed.files[1]).toMatchObject({ status: "verified", verifiedFunctions: ["keep"] })
  expect(existsSync(marker)).toBe(false)
}, 60_000)

test("a verified function cannot hide skipped, external, unsupported, or empty targets", () => {
  const project = makeProject()
  project.write(
    "mixed.ts",
    safeContract +
      String.raw`
//@ skip
//@ ensures \result != input
export function skipped(input: boolean): boolean { return input }

//@ extern host boundary
//@ ensures \result != input
export function opaque(input: boolean): boolean { return input }

//@ ensures \result == input
export async function asynchronous(input: boolean): Promise<boolean> { return input }
`
  )
  project.write("empty.ts", "export const noop = 1")
  project.write("empty-contract.ts", safeContract + "\n//@ verify\nexport function empty(input: boolean): boolean { return input }\n")
  project.write("vacuous.ts", safeContract.replace("\\result == input", "true"))
  project.write("unmodeled-target.ts", safeContract + "\n//@ verify\nexport const settings = { enabled: true }\n")
  const report = project.run(["mixed.ts", "empty.ts", "empty-contract.ts", "vacuous.ts", "unmodeled-target.ts", "--isolate-assertions"])
  expect(report).toMatchObject({ passed: false, exitCode: 3, selectedCount: 5 })
  expect(report.files[0]).toMatchObject({ status: "unknown", verifiedCount: 1, verifiedFunctions: ["keep"] })
  expect(report.files[0]?.receipt).toBeUndefined()
  const messages = report.files[0]?.findings.map((finding) => finding.message).join("\n")
  expect(messages).toContain("skip directive")
  expect(messages).toContain("extern directive")
  expect(messages).toContain("async function")
  expect(report.files[1]).toMatchObject({ status: "skipped", verifiedCount: 0, reason: "no contract-bearing functions found" })
  expect(report.files[2]).toMatchObject({
    status: "unknown",
    verifiedFunctions: ["keep"],
    findings: [{ functionName: "empty", message: 'The verifier returned no checked obligation for "empty".' }],
  })
  expect(report.files[3]).toMatchObject({ status: "unknown", verifiedCount: 0, reason: expect.stringContaining("postconditions are trivially tautological") })
  expect(report.files[3]?.receipt).toBeUndefined()
  expect(report.files[4]).toMatchObject({
    status: "unknown",
    verifiedFunctions: ["keep"],
    findings: [{ message: "Attach the verify directive to a supported TypeScript function." }],
  })
  expect(report.files[4]?.receipt).toBeUndefined()
}, 30_000)

test("contracts rejects invalid source and detects annotations missing from scoped coverage", () => {
  const project = makeProject()
  project.write("src/valid.ts", safeContract)
  project.write("src/unlisted.ts", safeContract.replace("keep", "unlisted"))
  project.write("helpers/broken.ts", "export function id(input: boolean) { return input + ; }")
  project.write(
    "src/bad.ts",
    String.raw`
import { id } from "../helpers/broken"
//@ ensures \result == input
export function callId(input: boolean): boolean { return id(input) }
`
  )
  project.write("screenproof-files.txt", "src/valid.ts\nsrc/bad.ts\n")
  const report = project.run(["--manifest", "screenproof-files.txt", "--coverage", "src"])
  expect(report).toMatchObject({ passed: false, exitCode: 1, coverageIssues: [{ code: "unlisted-contracts", filePath: "src/unlisted.ts", line: 1 }] })
  expect(report.files[0]).toMatchObject({ status: "verified", level: "smt-proved" })
  expect(report.files[1]).toMatchObject({ status: "error", verifiedCount: 0, findings: [{ filePath: "helpers/broken.ts", line: 1, severity: "error" }] })
  expect(report.files[1]?.receipt).toBeUndefined()
}, 30_000)

test("contracts validates manifest syntax, duplicate paths, missing files and stable shard coverage", () => {
  const project = makeProject()
  project.write("a.ts", safeContract)
  project.write("b.ts", safeContract)
  const aShard = includesContractShard(parseContractShard("1/2"), "a.ts") ? "1/2" : "2/2"
  const invalid = (content: string, message: string) => {
    project.write("screenproof-files.txt", content)
    const result = project.exec(["--manifest", "screenproof-files.txt"])
    expect(result.status).toBe(2)
    expect(result.stderr).toContain(message)
  }
  invalid("# nothing\n", "has no TypeScript files")
  invalid("a.ts\n./a.ts\n", "Duplicate contract target")
  invalid("a.ts --wrong-flag\n", "screenproof-files.txt:1 Invalid entry")
  invalid("../a.ts\n", "must be a path inside the manifest directory")

  project.write("screenproof-files.txt", "a.ts\nmissing.ts\n")
  const missing = project.run(["--manifest", "screenproof-files.txt", "--shard", aShard])
  expect(missing).toMatchObject({ passed: false, exitCode: 2, targetCount: 2, selectedCount: 1 })
  expect(missing.files).toContainEqual(expect.objectContaining({ filePath: "a.ts", status: "verified" }))
  expect(missing.files).toContainEqual(expect.objectContaining({ filePath: "missing.ts", status: "invalid", selected: false, reason: "TypeScript file does not exist." }))

  project.write("screenproof-files.txt", "a.ts\nb.ts\n")
  const shards = ["1/2", "2/2"].map((shard) => project.run(["--manifest", "screenproof-files.txt", "--shard", shard]))
  expect(shards.flatMap((report) => report.files.map((file) => file.filePath)).toSorted()).toEqual(["a.ts", "b.ts"])
  for (const shard of shards) expect(shard.exitCode).toBe(shard.selectedCount > 0 ? 0 : 3)
  expect(project.exec(["a.ts", "--skip", "prove"]).stderr).toContain("does not accept --skip")
}, 45_000)

test("contracts fails closed if neither the native engine nor Z3 is available", () => {
  const project = makeProject()
  project.write("input.ts", safeContract.replace("return input", "return !input"))
  const result = project.run(["input.ts", "--no-cache"], project.path, {
    BAYLEAF_MODE: "wasm",
    BAYLEAF_PATH: join(project.path, "missing-bayleaf"),
    Z3_PATH: join(project.path, "missing-z3"),
  })
  expect(result).toMatchObject({ passed: false, exitCode: 3, files: [{ status: "unavailable", verifiedCount: 0 }] })
  expect(result.files[0]?.receipt).toBeUndefined()
}, 30_000)

test("contracts stops queued files and emits a cancellation result", async () => {
  const project = makeProject()
  project.write("a.ts", safeContract)
  project.write("b.ts", safeContract)
  const solver = project.write("paused-solver", '#!/bin/sh\nif [ "$1" = "--version" ]; then printf "test solver\\n"; exit 0; fi\n: > proof-started\nexec /bin/sleep 20\n')
  const { chmodSync } = await import("node:fs")
  chmodSync(solver, 0o700)
  const child = spawn(process.execPath, [cli, "contracts", "a.ts", "b.ts", "--jobs", "1", "--no-cache", "--json"], {
    cwd: project.path,
    env: { ...process.env, BAYLEAF_PATH: solver },
    stdio: ["ignore", "pipe", "pipe"],
  })
  const watcher = watch(project.path, (_event, name) => {
    if (name === "proof-started") {
      watcher.close()
      child.kill("SIGINT")
    }
  })
  let output = ""
  let errors = ""
  child.stdout.setEncoding("utf8").on("data", (chunk: string) => {
    output += chunk
  })
  child.stderr.setEncoding("utf8").on("data", (chunk: string) => {
    errors += chunk
  })
  const timer = setTimeout(() => {
    child.kill("SIGKILL")
  }, 7_000)
  try {
    const status = await new Promise<number | null>((resolveStatus, reject) => {
      child.once("close", resolveStatus)
      child.once("error", reject)
    })
    expect(errors).toBe("")
    expect(status).toBe(130)
    expect(JSON.parse(output)).toMatchObject({
      passed: false,
      exitCode: 130,
      files: [
        { filePath: "a.ts", status: "cancelled" },
        { filePath: "b.ts", status: "cancelled" },
      ],
    })
  } finally {
    clearTimeout(timer)
    watcher.close()
  }
}, 10_000)
test("contracts keeps manifest options and full coverage when selecting by path and solver seed", () => {
  const project = makeProject()
  project.write("src/a.ts", safeContract)
  project.write("src/b.ts", safeContract.replace("return input", "return !input"))
  project.write("screenproof-files.txt", "src/a.ts 14 --isolate-assertions\nsrc/b.ts\n")
  const args = ["--manifest", "screenproof-files.txt", "--seed", "37", "--coverage", "src"]
  const report = project.run([...args, "src/a.ts"])
  expect(report).toMatchObject({ seed: 37, targetCount: 2, selectedCount: 1, passed: true, coverageIssues: [] })
  expect(report.files[0]).toMatchObject({ status: "verified", timeoutMs: 14000, isolateAssertions: true })
  expect(project.exec([...args, "outside.ts"]).status).toBe(2)
  expect(project.exec(["--manifest", "screenproof-files.txt", "--seed", "4294967296"]).status).toBe(2)
}, 30_000)
