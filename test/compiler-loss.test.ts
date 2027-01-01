import { expect, test } from "bun:test"
import { mkdtempSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join } from "node:path"

const root = join(import.meta.dir, "..")
const code = "//@ ensures \\result >= 0\nexport function zero(): number {\n  return 0\n}\n"

interface Receipt {
  readonly passed: boolean
  readonly proved: readonly { readonly ruleId?: string }[]
  readonly findings: readonly { readonly severity: string; readonly code: string; readonly message: string }[]
}

const check = async (
  preload: string | undefined,
  losses = 0,
  flags: readonly string[] = []
): Promise<{ readonly status: number; readonly receipt: Receipt; readonly stderr: string }> => {
  const dir = mkdtempSync(join(tmpdir(), "compiler-loss-"))
  try {
    writeFileSync(join(dir, "zero.ts"), code)
    const load = preload === undefined ? [] : ["--preload", join(root, "test/fixtures/compiler-loss", preload)]
    const child = Bun.spawn([process.execPath, ...load, "src/bin/screenproof.ts", "check", dir, "--json", "--no-cache", ...flags], {
      cwd: root,
      env: { ...process.env, COMPILER_LOSSES: String(losses) },
      stdout: "pipe",
      stderr: "pipe",
    })
    const [stdout, stderr, status] = await Promise.all([new Response(child.stdout).text(), new Response(child.stderr).text(), child.exited])
    return { status, receipt: JSON.parse(stdout) as Receipt, stderr }
  } finally {
    rmSync(dir, { recursive: true, force: true })
  }
}

const contracts = ({ receipt }: { readonly receipt: Receipt }) => receipt.proved.filter((claim) => claim.ruleId?.startsWith("ts/contract"))

test("one lost compiler server does not change the result", async () => {
  const [normal, lost] = await Promise.all([check(undefined), check("lost.ts", 1)])
  expect(lost.stderr).toContain("compiler server killed")
  expect(contracts(normal)).not.toEqual([])
  expect(contracts(lost)).toEqual(contracts(normal))
  expect([lost.status, lost.receipt.passed]).toEqual([normal.status, normal.receipt.passed])
}, 90_000)

test("a compiler that always stops gives inconclusive findings and no proof", async () => {
  const { status, receipt } = await check("lost.ts", 100_000, ["--strict"])
  expect(status).toBe(3)
  expect(contracts({ receipt })).toEqual([])
  expect(receipt.findings.some((f) => f.severity === "inconclusive" && f.message.includes("The TypeScript compiler stopped"))).toBe(true)
}, 90_000)

test("a missing compiler gives inconclusive findings and no proof", async () => {
  const { status, receipt } = await check("missing.ts")
  expect([0, 2]).not.toContain(status)
  expect(receipt.passed).toBe(false)
  expect(receipt.proved).toEqual([])
  expect(receipt.findings.some((f) => f.severity === "inconclusive")).toBe(true)
}, 90_000)
