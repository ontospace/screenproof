import { expect, it } from "bun:test"
import { loadTypeScript } from "../src/verify/ast-utils"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"

const ts = (await loadTypeScript())!
const verify = async (code: string) => verifyTsModuleWithBayleaf(code, { ts, filePath: "src/list.ts", resolveImports: false, backend: "native", timeoutMs: 15_000 })

const append = String.raw`
export function appendMissing(list: string[], x: string): string[] {
  //@ ensures list.includes(x) ==> \result === list
  //@ ensures !list.includes(x) ==> \result !== list && \result.length == list.length + 1 && \result[list.length] === x
  //@ ensures !list.includes(x) ==> forall(k: nat, k < list.length ==> \result[k] === list[k])
  //@ ensures \result.includes(x)
  return list.includes(x) ? list : list.concat([x])
}
`

it("appends a concat literal using the receiver's runtime slot carrier", async () => {
  const safe = await verify(append)
  expect(safe.status, safe.findings.map((f) => f.message).join("\n")).toBe("verified")
  expect(safe.verifiedFunctions).toEqual(["appendMissing"])
  expect(safe.receipt?.engine).toBe("bayleaf")
  expect(safe.dfySource).toContain("list + [Some(x)]")
  const wrong = await verify(append.replace("list.concat([x])", 'list.concat([x + "!"])'))
  expect(wrong.status).toBe("sat")
  expect(wrong.counterexamples).toContainEqual(expect.objectContaining({ functionName: "appendMissing", confirmedObligation: true, replayed: true }))
}, 45_000)

it("keeps the same slot contents and fresh outer identity when append uses spread", async () => {
  const source = append.replace("list.concat([x])", "[...list, x]")
  const safe = await verify(source)
  expect(safe.status, safe.findings.map((f) => f.message).join("\n")).toBe("verified")
  expect(safe.verifiedFunctions).toEqual(["appendMissing"])
  expect(safe.receipt?.engine).toBe("bayleaf")
  const wrong = await verify(source.replace("[...list, x]", "[x, ...list]"))
  expect(wrong.status).toBe("sat")
  expect(wrong.counterexamples).toContainEqual(expect.objectContaining({ functionName: "appendMissing", confirmedObligation: true, replayed: true }))
}, 45_000)

it("leaves an array-or-absent concat argument incomplete until its runtime case is known", async () => {
  const result = await verify(String.raw`
    export function joinOptional(base: (string | undefined)[], other: string[] | undefined): (string | undefined)[] {
      //@ ensures \result.length == base.length + 1
      return base.concat(other)
    }
  `)
  expect(result.status).toBe("unknown")
  expect(result.verifiedFunctions).toEqual([])
}, 45_000)
