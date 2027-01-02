import { expect, it } from "bun:test"
import { loadTypeScript } from "../src/verify/ast-utils"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"

const ts = (await loadTypeScript())!
const verify = async (code: string, files: ReadonlyMap<string, string>) =>
  verifyTsModuleWithBayleaf(code, { ts, filePath: "src/main.ts", files, timeoutMs: 15_000, backend: "native" })

const model = String.raw`
import type { Shape as External } from "model-package"
//@ declare-type External { active: boolean }
export const pick = (v: External | undefined): External | undefined => {
  return v !== undefined && v.active ? v : undefined
}
`

const importer = String.raw`
import type { Shape as Input } from "model-package"
import { pick } from "./helper"
export function active(v: Input | undefined): boolean {
  //@ ensures \result <==> (v !== undefined && v.active)
  return pick(v) !== undefined
}
`

it("links an imported modeled type by its package export and preserves option guards", async () => {
  const files = new Map([["src/helper.ts", model]])
  const safe = await verify(importer, files)
  expect(safe.status).toBe("verified")
  expect(safe.verifiedFunctions).toEqual(["active"])
  expect(safe.receipt?.engine).toBe("bayleaf")
  expect(safe.dfySource).toContain("v: Option<External>")
  const wrong = await verify(importer.replace("return pick(v) !==", "return pick(v) ==="), files)
  expect(wrong.status).toBe("sat")
  expect(wrong.counterexamples).toContainEqual(expect.objectContaining({ functionName: "active", confirmedObligation: true, replayed: true }))
}, 45_000)

it("does not link an identically named export from another package", async () => {
  const files = new Map([["src/helper.ts", model]])
  const result = await verify(importer.replace('"model-package"', '"other-package"'), files)
  expect(result.status).toBe("unknown")
  expect(result.verifiedFunctions).toEqual([])
}, 45_000)

it("keeps an unmodeled importer incomplete when linked files declare conflicting models", async () => {
  const alternate = model.replace("active: boolean", "label: string").replace("v.active", 'v.label === "active"').replace("const pick", "const match")
  const files = new Map([
    ["src/helper.ts", model],
    ["src/other.ts", alternate],
  ])
  const result = await verify(
    'import { match } from "./other"\n' + importer.replace("return pick(v) !== undefined", "return match(v) !== undefined && pick(v) !== undefined"),
    files
  )
  expect(result.status).toBe("unknown")
  expect(result.verifiedFunctions).toEqual([])
}, 45_000)

const dependencies = new Map([
  [
    "src/library.ts",
    String.raw`
    export interface Node { name: string; next: Node[] }
    export function first(node: Node): Node | undefined {
      return node.next[0]
    }
  `,
  ],
])

const valueReader = String.raw`
import { first, type Node } from "./library"
export function firstIsEmpty(node: Node): boolean {
  //@ requires node.next.length == 0
  //@ ensures \result
  const child = first(node)
  return child === undefined
}
`

it("retains the helper's ready value when a recursive reference shadow is unused", async () => {
  const safe = await verify(valueReader, dependencies)
  expect(safe.status).toBe("verified")
  expect(safe.verifiedFunctions).toEqual(["firstIsEmpty"])
  expect(safe.receipt?.engine).toBe("smt")
  const falseValue = await verify(valueReader.replace("child === undefined", "child !== undefined"), dependencies)
  expect(falseValue.status).toBe("sat")
  expect(falseValue.counterexamples).toContainEqual(expect.objectContaining({ functionName: "firstIsEmpty", confirmedObligation: true, replayed: true }))
}, 45_000)

it("requires recursive metadata if the caller compares returned identities", async () => {
  const result = await verify(valueReader.replace("child === undefined", "child === node"), dependencies)
  expect(result.status).toBe("unknown")
  expect(result.verifiedFunctions).toEqual([])
  expect(result.findings).toContainEqual(expect.objectContaining({ message: expect.stringContaining("identity") }))
}, 45_000)
