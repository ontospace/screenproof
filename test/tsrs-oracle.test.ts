import { describe, expect, test } from "bun:test"
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join, resolve } from "node:path"
import { createTsrsTypeOracle } from "../src/verify/tsrs-oracle"

const ROOT = resolve(import.meta.dir, "..")

describe("tsrs Rust TypeScript 7 type oracle", () => {
  test("resolves types, nullability, and array/string distinctions quickly and closes cleanly", async () => {
    const dir = mkdtempSync(join(tmpdir(), "sp-tsrs-oracle-"))
    try {
      writeFileSync(
        join(dir, "tsconfig.json"),
        JSON.stringify({ compilerOptions: { target: "ES2024", module: "ESNext", moduleResolution: "Bundler", strict: true }, include: ["*.ts"] }),
        "utf8"
      )
      const file = join(dir, "sample.ts")
      const code = [
        "export const safeNum = 42",
        "export const maybeStr: string | undefined = undefined",
        "export const items: readonly number[] = [1, 2, 3]",
        "export const lookup: Record<string, number> = { a: 1 }",
        "",
      ].join("\n")
      writeFileSync(file, code, "utf8")

      const t0 = performance.now()
      const oracle = await createTsrsTypeOracle(dir)
      const elapsed = performance.now() - t0
      expect(oracle).toBeDefined()
      expect(elapsed).toBeLessThan(2000)

      try {
        expect(await oracle!.getTypeStringAt(file, code.indexOf("safeNum") + 1)).toBe("42")
        expect(await oracle!.isNullableAt(file, code.indexOf("safeNum") + 1)).toBe(false)
        expect(await oracle!.isNullableAt(file, code.indexOf("maybeStr") + 1)).toBe(true)
        expect(await oracle!.isArrayOrStringAt(file, code.indexOf("items") + 1)).toBe(true)
        expect(await oracle!.isArrayOrStringAt(file, code.indexOf("lookup") + 1)).toBe(false)
      } finally {
        await oracle!.close()
      }
      expect(await oracle!.getTypeStringAt(file, code.indexOf("safeNum") + 1)).toBeUndefined()
    } finally {
      rmSync(dir, { recursive: true, force: true })
    }
  })

  test("returns undefined cleanly when no tsconfig.json exists", async () => {
    const dir = mkdtempSync(join(tmpdir(), "sp-tsrs-notsc-"))
    try {
      const oracle = await createTsrsTypeOracle(dir, join(dir, "missing.json"))
      expect(oracle).toBeUndefined()
    } finally {
      rmSync(dir, { recursive: true, force: true })
    }
  })

  test("resolves inferred function signature in real screenproof repo under 1500ms", async () => {
    const t0 = performance.now()
    const oracle = await createTsrsTypeOracle(ROOT)
    expect(oracle).toBeDefined()
    try {
      const target = join(ROOT, "src/browser/geometry-rules.ts")
      const code = readFileSync(target, "utf8")
      const ty = await oracle!.getTypeStringAt(target, code.indexOf("contrastRatioOk") + 2)
      expect(ty).toContain("ratio: number")
      expect(ty).toContain("boolean")
      expect(performance.now() - t0).toBeLessThan(1500)
    } finally {
      await oracle!.close()
    }
  })
})
