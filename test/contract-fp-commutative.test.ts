import { expect, test } from "bun:test"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny/verify"

const check = (op: string, precondition: string, postcondition = `result === y ${op} x`) =>
  verifyTsModuleWithBayleaf(
    `//@ requires ${precondition}
//@ ensures ${postcondition}
export function compute(x: number, y: number): number {
  return x ${op} y
}`,
    { filePath: "arithmetic.ts", resolveImports: false, timeoutMs: 5_000 }
  )

test("commuting finite operands preserves the rounded sum and product even on overflow", async () => {
  for (const op of ["+", "*"]) {
    const safe = await check(op, "Number.isFinite(x) && Number.isFinite(y)")
    expect(safe.status).toBe("verified")
    expect(safe.receipt).toMatchObject({ engine: "smt", status: "verified" })
    const overflow = await check(op, "x === 1e308 && y === 1e308", "Number.isFinite(result)")
    expect(overflow.status).toBe("sat")
    expect(overflow.findings[0]?.functionName).toBe("compute")
  }
}, 25_000)

test("a shared NaN result fails strict equality, and subtraction and division stay ordered", async () => {
  for (const [op, precondition] of [
    ["+", "x > 1e308 && y < -1e308 && !Number.isFinite(x) && !Number.isFinite(y)"],
    ["*", "x === 0 && y > 1e308 && !Number.isFinite(y)"],
    ["-", "x === 8 && y === 2"],
    ["/", "x === 8 && y === 2"],
  ] as const) {
    const broken = await check(op, precondition)
    expect(broken.status).toBe("sat")
    expect(broken.findings[0]).toMatchObject({ ruleId: "ts/contract-violation", functionName: "compute" })
  }
}, 25_000)
