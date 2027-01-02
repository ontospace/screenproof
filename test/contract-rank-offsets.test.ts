import { parseSource } from "../src/lang/ts/client"
import { expect, it } from "bun:test"
import { loadTypeScript } from "../src/verify/ast-utils"
import { lowerTsModule, verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"
import { verifyNativeBatches } from "../src/verify/ts-dafny/native-batch"
import { createOrderCompiler } from "../src/verify/ts-dafny/order-module"

const filePath = "src/cursor.ts"
const verify = async (source: string) => verifyTsModuleWithBayleaf(source, { filePath, backend: "native", resolveImports: false })
// For scalar records the public verifier has a second independent binary64
// route. Exercise the rank conversion itself as well as that front door.
const signed = async (source: string) => {
  const ts = (await loadTypeScript())!
  const mod = await lowerTsModule(ts, await parseSource(filePath, source))
  const compiler = createOrderCompiler(mod, false, false, true)
  const lowered = await compiler.lower(mod.functions[0]!)
  expect(lowered).toBeDefined()
  const [batch] = await verifyNativeBatches(compiler.compiledModule(), [lowered!], { ts, filePath, backend: "native" })
  return batch!
}

const input = String.raw`interface Cursor { value:number }
export function step(s: Cursor): Cursor {
  //@ requires 0 <= s.value && s.value <= 10
  //@ ensures s.value <= \result.value && \result.value <= s.value + 1
  //@ ensures \result.value > s.value + 1 ==> false
  //@ ensures !Number.isSafeInteger(s.value) ==> Object.is(\result.value, s.value)
  if (Number.isSafeInteger(s.value)) return { value: s.value + 1 }
  return s
}`

it("checks the exact offset only when the ordered comparison can depend on it", async () => {
  expect((await verify(input)).status).toBe("verified")
  const result = await signed(input)
  expect(result.status, result.reason).toBe("verified")
  expect(result.verifiedFunctions).toEqual(["step"])
  expect(result.receipt).toMatchObject({ engine: "bayleaf", ruleId: "ts-dafny/contract", status: "verified" })
  expect(result.dfySource).toContain("SpExactNumber((SpBigIntOfRank(")
  expect(result.dfySource).toContain("SpZeroRank(result.value) <= SpZeroRank(s.value)")
  const bad = await verify(input.replace("return s", "return { value: s.value + 2 }"))
  expect(bad.status, bad.reason).toBe("sat")
  expect(bad.findings[0]).toMatchObject({ level: "smt-proved", functionName: "step", filePath, line: 2 })
  expect(bad.counterexamples[0]).toMatchObject({ confirmedObligation: true, replayed: true, functionName: "step" })
  const replay = (value: number) => (Number.isSafeInteger(value) ? value + 1 : value + 2)
  expect(replay(0.5)).toBeGreaterThan(0.5 + 1)
})

it("preserves non-strict bounds in both directions when a shift rounds away", async () => {
  const source = String.raw`interface Index { x:number }
 export function keep(q:Index):Index {
   //@ ensures Object.is(\result.x,q.x)
   //@ ensures !Number.isNaN(q.x) ==> q.x - 1 <= \result.x && 1 + q.x >= \result.x
   return q
 }`
  expect((await verify(source)).status).toBe("verified")
  const result = await signed(source)
  expect(result.status, result.reason).toBe("verified")
  expect(result.verifiedFunctions).toEqual(["keep"])
  expect(result.receipt?.engine).toBe("bayleaf")
  const bad = await verify(source.replace("1 + q.x >=", "1 + q.x >"))
  expect(bad.status, bad.reason).toBe("sat")
  expect(bad.findings[0]).toMatchObject({ level: "smt-proved", functionName: "keep", filePath })
  expect(bad.counterexamples[0]).toMatchObject({ replayed: true, functionName: "keep" })
  expect(1 + Number.MAX_VALUE).toBe(Number.MAX_VALUE)
})
