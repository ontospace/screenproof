import { describe, expect, test } from "bun:test"
import { mkdtempSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join } from "node:path"
import { generateGuardFiles } from "../src/bin/guard-cmd"

const generate = async (source: string) => {
  const dir = mkdtempSync(join(tmpdir(), "sp-guard-contract-"))
  const path = join(dir, "source.ts")
  writeFileSync(path, source)
  const { files } = await generateGuardFiles({ targetPath: path })
  const file = files[0]!
  writeFileSync(file.outputPath, file.code)
  const module = (await import(file.outputPath)) as Record<string, (...args: readonly unknown[]) => unknown>
  rmSync(dir, { recursive: true, force: true })
  return { file, call: module["f"]! }
}

const guarded = async (contract: string, params: string) => generate(`//@ requires ${contract}\nexport function f(${params}): boolean { return true }\n`)

describe("runtime guards read the contract syntax tree", () => {
  const accepts = async (contract: string, params: string, good: readonly (readonly unknown[])[], bad: readonly (readonly unknown[])[]): Promise<void> => {
    const { call, file } = await guarded(contract, params)
    expect(file.warnings).toEqual([])
    for (const args of good) expect([contract, args, call(...args)]).toEqual([contract, args, true])
    for (const args of bad) expect(() => call(...args)).toThrow("precondition failed")
  }

  test("`!in` is the opposite of `in`", async () => {
    await accepts("key !in table", "key: string, table: object", [["a", {}]], [["a", { a: 1 }]])
    await accepts("key in table", "key: string, table: object", [["a", { a: 1 }]], [["a", {}]])
  })

  test("an implication inside parentheses", async () => {
    await accepts(
      "(a ==> b) && c",
      "a: boolean, b: boolean, c: boolean",
      [
        [false, false, true],
        [true, true, true],
      ],
      [
        [true, false, true],
        [false, false, false],
      ]
    )
    await accepts("a ==> b ==> c", "a: boolean, b: boolean, c: boolean", [[true, false, false]], [[true, true, false]])
  })

  test("comment marks and operators inside a string are text", async () => {
    await accepts(`url != "http://a==b" // the "default" // address`, "url: string", [["x"]], [["http://a==b"]])
  })

  test("members, calls, optional access and bigint values", async () => {
    await accepts("xs.length > 0 && xs[0].id == 1", "xs: { id: number }[]", [[[{ id: 1 }]]], [[[]], [[{ id: 2 }]]])
    await accepts("name.trim().startsWith('a') || fallback?.name == 'b'", "name: string, fallback?: { name: string }", [[" a"], ["x", { name: "b" }]], [["x"]])
    await accepts("total >= 5n", "total", [[5n]], [[4n]])
    await accepts("low <= high", "low: bigint, high: bigint", [[1n, 2n]], [[2n, 1n]])
    await accepts("-(a + b) * 2 <= 10", "a: number, b: number", [[1, 2]], [[-5, -5]])
  })

  test("a comparison with a string does not make the parameter a number", async () => {
    await accepts(`name >= "b"`, "name", [["c"]], [["a"]])
    await accepts("low <= high", "low: string, high: string", [["a", "b"]], [["b", "a"]])
  })

  test("reports a contract without a runtime form", async () => {
    const { file } = await generate(
      `//@ requires x > 0\n//@ requires |xs| > 0\n//@ requires a <==> b\n//@ requires forall(k, k > 0)\n//@ requires x >\nexport function f(x: number, xs: number[], a: boolean, b: boolean): boolean { return true }\n`
    )
    expect(file.warnings.map((text) => /\(([^)]*)\)/.exec(text)?.[1])).toEqual(["|...|", "<==>", "forall/exists/old", "unsupported syntax"])
  })
})
