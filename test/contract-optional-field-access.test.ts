import { describe, expect, test } from "bun:test"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"

const source = String.raw`
type Ticket = { review?: { note: string } }
//@ ensures ticket.review === undefined ==> \result === undefined
//@ ensures ticket.review !== undefined ==> \result === ticket.review.note
export function read(ticket: Ticket): string | undefined {
  return ticket.review?.note
}
`

const verify = async (code: string) =>
  verifyTsModuleWithBayleaf(code, {
    filePath: "optional-field-access.ts",
    backend: "native",
    timeoutMs: 5_000,
    resolveImports: false,
  })

describe("optional access on a projected record field", () => {
  test("preserves presence and absence in a nested field read", async () => {
    const result = await verify(source)
    expect(result.status, result.reason).toBe("verified")
    expect(result.verifiedFunctions).toEqual(["read"])
    expect(result.receipt).toMatchObject({ engine: "bayleaf", status: "verified" })
    expect(result.dfySource).toContain("OptionIsSome(ticket.review)")
  })

  test("replays a wrong result when the nested field is absent", async () => {
    const result = await verify(source.replace("ticket.review?.note", 'ticket.review?.note ?? "missing"'))
    expect(result.status, result.reason).toBe("sat")
    expect(result.verifiedFunctions).toEqual([])
    expect(result.counterexamples).toContainEqual(
      expect.objectContaining({
        functionName: "read",
        confirmedObligation: true,
        replayed: true,
      })
    )
  })
})
