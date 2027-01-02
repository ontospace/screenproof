import { expect, it } from "bun:test"
import { loadTypeScript } from "../src/verify/ast-utils"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"

const ts = (await loadTypeScript())!
const verify = async (code: string, files?: ReadonlyMap<string, string>) =>
  verifyTsModuleWithBayleaf(code, { ts, filePath: "src/main.ts", ...(files ? { files } : { resolveImports: false }), timeoutMs: 15_000, backend: "native" })

const source = String.raw`
declare const token: unique symbol
export type Serial = bigint & { readonly [token]: "serial" }
export function next(x: Serial): Serial {
  //@ ensures \result == x + 1n
  return (x + 1n) as Serial
}
`

it("preserves the primitive carrier of a declared brand through an imported helper", async () => {
  const files = new Map([["src/serial.ts", source]])
  const importer = String.raw`
    import { next, type Serial as Id } from "./serial"
    export function advance(x: Id): Id {
      //@ ensures \result === x + 1n
      return next(x)
    }
  `
  const safe = await verify(importer, files)
  expect(safe.status, safe.findings.map((finding) => finding.message).join("\n")).toBe("verified")
  expect(safe.verifiedFunctions).toEqual(["advance"])
  expect(safe.receipt?.engine).toBe("bayleaf")
  expect(safe.dfySource).toContain("type Serial = int")
  const wrong = await verify(importer, new Map([["src/serial.ts", source.replace("return (x + 1n)", "return (x + 2n)")]]))
  expect(wrong.status).toBe("sat")
  expect(wrong.counterexamples).toContainEqual(expect.objectContaining({ functionName: "next", confirmedObligation: true, replayed: true }))
}, 45_000)

it("rejects incompatible brand markers and observable object properties", async () => {
  const contradictory = source.replace('readonly [token]: "serial" }', 'readonly [token]: "serial" } & { readonly [token]: "other" }')
  const observable = source.replace("[token]", "kind")
  const runtimeKey = source.replace("declare const token: unique symbol", 'const token: unique symbol = Symbol("serial")')
  for (const text of [contradictory, observable, runtimeKey]) {
    const result = await verify(text)
    expect(result.status).toBe("unknown")
    expect(result.verifiedFunctions).toEqual([])
  }
}, 45_000)

it("does not use a bigint brand assertion to convert a Number", async () => {
  const wrong = source.replace("next(x: Serial)", "next(x: number)").replace("x + 1n", "1n").replace("(x + 1n) as Serial", "x as unknown as Serial")
  const result = await verify(wrong)
  expect(result.status).toBe("unknown")
  expect(result.verifiedFunctions).toEqual([])
  expect(result.findings).toContainEqual(expect.objectContaining({ message: expect.stringContaining("crosses type boundaries") }))
}, 45_000)
