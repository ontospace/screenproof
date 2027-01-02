import { describe, expect, test } from "bun:test"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"

const source = String.raw`
interface Item { label: string }
type Selection = { kind: "selected"; child: Item } | { kind: "empty" };
type Event = { kind: "load"; child: Item } | { kind: "clear" };
//@ ensures event.kind === "load" ==> \result !== null && \result.kind === "selected" && \result.child === event.child
//@ ensures event.kind === "clear" ==> \result === null
export function select(event: Event): Selection | null {
  if (event.kind === "load") return { kind: "selected", child: event.child }
  return null
}
`
const verify = async (code: string) => verifyTsModuleWithBayleaf(code, { filePath: "discriminated-identity.ts", resolveImports: false, backend: "native", timeoutMs: 8_000 })

describe("reference identity in discriminated unions", () => {
  test("preserves a selected child through a nullable result", async () => {
    const result = await verify(source)
    expect(result.status, result.reason).toBe("verified")
    expect(result.verifiedFunctions).toEqual(["select"])
    expect(result.receipt).toMatchObject({ engine: "bayleaf", status: "verified" })
    expect(result.dfySource).toMatch(/event\.Event_Load\? ==> \(spRef_\d+\.1 >= 0\)/)
  })

  test("a fresh copy with the same fields violates identity", async () => {
    const result = await verify(source.replace("child: event.child }", "child: { label: event.child.label } }"))
    expect(result.status, result.reason).toBe("sat")
    expect(result.verifiedFunctions).toEqual([])
    expect(result.counterexamples).toContainEqual(
      expect.objectContaining({
        functionName: "select",
        confirmedObligation: true,
        replayed: true,
      })
    )
  })

  test("writes through an alias into the active variant only", async () => {
    const mutation = String.raw`
interface Cell { label: string }
type Box = { mode: "cell"; value: Cell } | { mode: "empty" };
//@ requires box.mode === "cell" && box.value === alias
//@ ensures box.mode === "cell" && box.value.label === wanted
export function setLabel(box: Box, alias: Cell, wanted: string): void {
  alias.label = wanted
}
`
    const result = await verify(mutation)
    expect(result.status, result.reason).toBe("verified")
    expect(result.verifiedFunctions).toEqual(["setLabel"])
    const copied = await verify(mutation.replace("alias.label = wanted", "const copy: Cell = { label: alias.label }; copy.label = wanted"))
    expect(copied.status, copied.reason).toBe("sat")
    expect(copied.counterexamples).toContainEqual(expect.objectContaining({ functionName: "setLabel", confirmedObligation: true, replayed: true }))
  })

  test("does not certify reference equality through an inactive constructor field", async () => {
    const result = await verify(String.raw`
interface Item { label: string }
type Selection = { kind: "selected"; child: Item } | { kind: "empty" };
//@ ensures \result ==> left.child === right.child
export function bothEmpty(left: Selection, right: Selection): boolean {
  return left.kind === "empty" && right.kind === "empty"
}
`)
    expect(result.status, result.reason).toBe("unknown")
    expect(result.verifiedFunctions).toEqual([])
    expect(result.receipt).toBeUndefined()
  })
})
