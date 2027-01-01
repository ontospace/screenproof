import { expect, test } from "bun:test"
import { spawnSync } from "node:child_process"
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join, resolve } from "node:path"
import type { VerificationReceipt } from "../src/receipt"

test("the check CLI keeps exact Effect rule IDs and separate partial evidence", () => {
  const root = mkdtempSync(join(tmpdir(), "screenproof-effect-"))
  try {
    mkdirSync(join(root, "src"))
    writeFileSync(join(root, "package.json"), JSON.stringify({ name: "effect-integration", dependencies: { effect: "4.2.3" } }))
    writeFileSync(
      join(root, "src", "program.ts"),
      `
import { Context, Effect as E, Layer, Queue } from "effect"
class Service extends Context.Service<Service, { id: string }>()("example/service") {}
const get = E.gen(function* () { return yield* Service })
const good = E.runPromise(get.pipe(E.provide(Layer.succeed(Service, { id: "ok" }))))
const bad = E.runPromise(get)
const opaque = E.gen(function* () { yield* Queue.bounded(Math.random()) })
`
    )
    const cli = resolve(import.meta.dir, "../src/bin/screenproof.ts")
    const result = spawnSync(process.execPath, [cli, "check", root, "--json", "--no-cache"], { encoding: "utf8", timeout: 20_000 })
    expect(result.error).toBeUndefined()
    expect(result.status).toBe(1)
    const receipt = JSON.parse(result.stdout) as VerificationReceipt
    expect(receipt.inconclusive).toBe(true)
    const code = "effect/missing-layer-dependency"
    expect(receipt.proved.some((item) => item.ruleId === code && item.subject === "src/program.ts:5 good" && item.level === "bounded-model-checked")).toBe(true)
    expect(receipt.findings.find((item) => item.code === code)?.counterexample).toContain("example/service")
    expect(
      receipt.findings.some((item) => item.code === "screenproof/effect-kernel-pipeline-effect" && item.severity === "inconclusive" && item.message.includes("capacity"))
    ).toBe(true)
    expect(receipt.proved.some((item) => item.subject === "effect/ui")).toBe(false)
  } finally {
    rmSync(root, { recursive: true, force: true })
  }
}, 25_000)
