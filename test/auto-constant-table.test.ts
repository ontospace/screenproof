import { expect, test } from "bun:test"
import { runAutoProofs } from "../src/verify/auto-proof"
import { evalTerm, knownGuard, literal, not, term, type Term } from "../src/verify/auto-proof/float-terms"

const source = `const table = new Uint8Array([1, 2, 3])
const output = new Uint8Array(3)
let count = 0
function copy(index: number, bytes: ArrayLike<number>) {
  const word = bytes[index - 0]
  if (word === 0) return
  output[count++] = word
  if (word >> 8) output[count++] = word >> 8
}
export function decode(n: number) {
  if (!(n >= 10 && n <= 15)) return false
  count = 0
  const i = Math.floor((n - 10) / 2)
  if (i < table.length) copy(i, table)
  if (count === 0) return true
  return false
}`
const path = "src/protocol.ts"
const location = path + ":15"
const code = "ts/unreachable-or-assertion-fail"
const inspect = async (input: string) => runAutoProofs([{ path, code: input }], { enabledRuleIds: new Set([code]), explainBranches: new Set([location]) })
const native = (input: string) => {
  const body = new Bun.Transpiler({ loader: "ts" }).transformSync(input.replaceAll("export ", ""))
  return Function(body + "\nreturn {decode, clear: typeof clear === 'function' ? clear : undefined}")() as { decode: (n: number) => boolean; clear?: () => void }
}

for (const body of [source, source.replaceAll("table", "lookup").replaceAll("copy", "write")])
  test(
    "an indexed lookup and a mutable output preserve the counter through " + (body.includes("lookup") ? "write" : "copy"),
    async () => {
      const result = await inspect(body)
      expect(result.findings.filter((f) => f.location === location)).toEqual([expect.objectContaining({ code, location, column: 7, severity: "error", level: "smt-proved" })])
      expect(result.branches).toMatchObject([
        { location, condition: "count === 0", arm: "then", status: "unreachable", level: "static-ir-proved" },
        { location, arm: "else", status: "reachable", level: "smt-proved" },
      ])
      const decoder = native(body)
      for (const n of [10, 10.5, 12.5, 15, 10, NaN, Infinity]) expect(decoder.decode(n)).toBe(false)
    },
    15000
  )

test("byte conversion to zero exposes a reachable then arm", async () => {
  const body = source.replace("[1, 2, 3]", "[1, 256, 3]")
  const result = await inspect(body)
  expect(result.findings.filter((f) => f.location === location)).toEqual([])
  expect(result.branches).toHaveLength(2)
  const decoder = native(body)
  for (const item of result.branches!) {
    expect(item).toMatchObject({ location, condition: "count === 0", status: "reachable", level: "smt-proved" })
    if (item.status !== "reachable") throw new Error("missing counterexample")
    const input = Number(item.witness[0]?.replace("n = ", ""))
    expect(Number.isFinite(input)).toBe(true)
    expect(decoder.decode(input)).toBe(item.arm === "then")
  }
  expect(decoder.decode(13.5)).toBe(true)
}, 15000)

test("an escaping shorthand alias prevents a constant-table proof across calls", async () => {
  const body = source + "\nexport function clear() { const alias = {table}; alias.table[1] = 0 }"
  const result = await inspect(body)
  expect(result.findings.filter((f) => f.location === location && f.severity === "error")).toEqual([])
  expect(result.branches).toMatchObject([
    { location, arm: "then", status: "inconclusive" },
    { location, arm: "else", status: "reachable", level: "static-ir-proved", witness: ["decode(10)"] },
  ])
  const decoder = native(body)
  expect(decoder.decode(13.5)).toBe(false)
  decoder.clear!()
  expect(decoder.decode(13.5)).toBe(true)
}, 15000)

test("guard arithmetic includes fractional inputs and shifts use the encoded scale", () => {
  const x: Term = { kind: "symbol", id: "x", label: "x", sort: "Float64", input: true }
  const lower = term("ge", x, literal(0))
  const facts = [lower, term("le", x, literal(511.5))]
  const rem = term("mod", x, literal(32))
  const tests = [
    term("lt", rem, literal(32)),
    term("integer", term("floor", term("divide", rem, literal(2)))),
    term("le", term("signedShift", x, literal(256)), literal(1)),
    term("ge", term("unsignedShift", x, literal(256)), literal(0)),
  ]
  for (const t of tests) {
    expect(knownGuard(facts, t)).toBe(true)
    for (const n of [-0, Number.MIN_VALUE, 0.25, 31.999999999999996, 32, 255.5, 256, 510, 511.5]) expect(evalTerm(t, new Map([["x", n]]))).toBe(true)
  }
  expect(knownGuard(facts, term("truth", term("signedShift", x, literal(256))))).toBeUndefined()
  expect(knownGuard([not(term("lt", x, literal(0)))], lower)).toBeUndefined()
  expect(knownGuard(facts, term("integer", rem))).toBeUndefined()
})
