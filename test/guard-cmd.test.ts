import { describe, expect, test } from "bun:test"
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join } from "node:path"
import { generateGuardFiles } from "../src/bin/guard-cmd"

describe("screenproof guard generator", () => {
  test("emits throw and log wrappers from //@ requires and @screenproof-requires", async () => {
    const dir = mkdtempSync(join(tmpdir(), "sp-guard-"))
    try {
      const srcPath = join(dir, "math.ts")
      writeFileSync(
        srcPath,
        [
          "export const divide = (a: number, b: number): number => {",
          "  //@ requires b !== 0",
          "  return a / b",
          "}",
          "/**",
          " * @screenproof-requires n >= 0",
          " */",
          "export const sqrtSafe = (n: number): number => Math.sqrt(n)",
          "",
        ].join("\n"),
        "utf8"
      )

      const throwRes = await generateGuardFiles({ targetPath: dir, mode: "throw" })
      expect(throwRes.files).toHaveLength(1)
      const gen = throwRes.files[0]!
      expect(gen.functionNames).toEqual(["divide", "sqrtSafe"])
      expect(gen.code).toContain("throw new Error")
      expect(gen.code).toContain("b !== 0")
      expect(gen.code).toContain("n >= 0")

      const logRes = await generateGuardFiles({ targetPath: srcPath, outDir: join(dir, "out"), mode: "log" })
      expect(logRes.files).toHaveLength(1)
      expect(logRes.files[0]!.outputPath).toBe(join(dir, "out", "math.guarded.ts"))
      expect(logRes.files[0]!.code).toContain("console.warn")

      writeFileSync(gen.outputPath, gen.code, "utf8")
      expect(readFileSync(gen.outputPath, "utf8")).toContain("export function divide")

      const cli = Bun.spawnSync([process.execPath, "src/bin/screenproof.ts", "guard", srcPath, "--out", join(dir, "cli-out"), "--mode", "log", "--json"], {
        stdout: "pipe",
        stderr: "pipe",
      })
      expect(cli.exitCode).toBe(0)
      const parsed = JSON.parse(cli.stdout.toString("utf8")) as { readonly ok: boolean; readonly mode: string; readonly generated: readonly { readonly output: string }[] }
      expect(parsed.ok).toBe(true)
      expect(parsed.mode).toBe("log")
      expect(parsed.generated).toHaveLength(1)
    } finally {
      rmSync(dir, { recursive: true, force: true })
    }
  })
})
