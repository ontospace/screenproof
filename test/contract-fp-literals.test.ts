import { expect, it } from "bun:test"
import * as ts from "../src/lang/ts"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"
import { fpValue, renderBinary64 } from "../src/verify/ts-dafny/native-float"

const filePath = "src/literal.ts"
const verify = (code: string, signal?: AbortSignal) => verifyTsModuleWithBayleaf(code, { filePath, backend: "native", resolveImports: false, ...(signal ? { signal } : {}) })
const fixture = (name: string, body: string) => String.raw`export function ${name}(n:number):boolean {
  //@ requires n == 1
  //@ ensures \result
  ${body}
}`
const replay = async (code: string, name: string) => {
  const js = await ts.transpileModule(code.replace("export function", "function"), filePath, { target: ts.ScriptTarget.ESNext })
  return new Function(`${js}\nreturn ${name}(1)`)()
}

const cases = [
  {
    name: "decimal",
    body: 'const i = n - 0.9; return "ab".at(i) === "a" && i < 0.1',
    change: ["i < 0.1", "i === 0.1"],
    expected: "spLiteral: fp64 := 0.1000000000000000055511151231257827021181583404541015625;",
  },
  {
    name: "sign",
    body: 'const i = n / -0; return "abc".substring(i, 2) === "ab" && "abc".startsWith("a", i)',
    change: ["n / -0", "n / 0"],
    expected: "fp64.Neg((var spLiteral: fp64 := 0.0; spLiteral))",
  },
  {
    name: "subnormal",
    body: 'const i = n * 5e-324; return "ab".at(i) === "a" && i > 0',
    change: ["i > 0", "i === 0"],
    expected: "spLiteral: fp64 := 0." + "0".repeat(323) + "49406564584124654",
  },
] as const

for (const { name, body, change, expected } of cases) {
  it(`keeps binary64 ${name} exact in typed Dafny expressions and refutes the changed read`, async () => {
    const code = fixture(name, body)
    const proof = await verify(code)
    expect(proof.status, JSON.stringify(proof.findings)).toBe("verified")
    expect(proof.verifiedFunctions).toEqual([name])
    expect(proof.receipt).toMatchObject({ engine: "bayleaf", status: "verified", ruleId: "ts-dafny/contract" })
    expect(proof.dfySource).toContain(expected)
    expect(await replay(code, name)).toBe(true)
    const mutant = code.replace(change[0], change[1])
    const bad = await verify(mutant)
    expect(bad.status, JSON.stringify(bad.findings)).toBe("sat")
    expect(bad.verifiedCount).toBe(0)
    expect(bad.findings).toContainEqual(
      expect.objectContaining({ functionName: name, filePath, line: 1, ruleId: "ts/contract-violation", level: "smt-proved", counterexample: "n = 1, result = false" })
    )
    expect(bad.counterexamples).toContainEqual(expect.objectContaining({ functionName: name, line: 1, replayed: true, confirmedObligation: true }))
    expect(await replay(mutant, name)).toBe(false)
  })
}

it("keeps computed integer conversions checked and preserves non-finite literals", () => {
  const index = { kind: "var", name: "index" } as const
  expect(fpValue({ expr: index, form: "integer", type: { kind: "prim", name: "int", mathematical: true } })).toEqual({
    kind: "call",
    name: "SpFpFromInteger",
    integerToBinary64: true,
    args: [index],
  })
  expect(renderBinary64(NaN)).toBe("fp64.NaN")
  expect(renderBinary64(-Infinity)).toBe("fp64.NegativeInfinity")
  expect(renderBinary64(Infinity)).toBe("fp64.PositiveInfinity")
})

it("does not report a proof for an interrupted literal check", async () => {
  const result = await verify(fixture(cases[0].name, cases[0].body), AbortSignal.abort())
  expect(result.status).toBe("timeout")
  expect(result.receipt).toBeUndefined()
  expect(result.verifiedCount).toBe(0)
})
