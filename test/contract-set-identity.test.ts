import { describe, expect, it } from "bun:test"
import * as ts from "../src/lang/ts"
import { findBayleafBinary } from "../src/verify/bayleaf"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"

const native = findBayleafBinary() !== undefined
const filePath = "src/set-identity.ts"
const verify = async (source: string) => verifyTsModuleWithBayleaf(source, { ts, filePath, backend: "native", timeoutMs: 12_000 })

describe("scalar Set identity paths", () => {
  it.skipIf(!native)(
    "tracks shallow copies and edits of a Set stored in a Map",
    async () => {
      const source = (construction: string, remove: string) => String.raw`
        interface Catalog { entries: Map<string, Set<string>> }
        //@ ensures \result !== catalog.entries.get("active")
        //@ ensures \result.has("flag") === enabled
        //@ ensures catalog.entries.get("active")!.has("flag") === old(catalog.entries.get("active")!.has("flag"))
        //@ requires catalog.entries.has("active")
        export function adjust(catalog: Catalog, enabled: boolean): Set<string> {
          const original = catalog.entries.get("active")!
          const copied = ${construction}
          const alias = copied
          if (enabled) alias.add("flag")
          else ${remove}
          return copied
        }
      `
      const result = await verify(source("new Set(original)", 'alias.delete("flag")'))
      expect(result.status, result.reason).toBe("verified")
      expect(result.findings).toEqual([])
      expect(result.verifiedFunctions).toEqual(["adjust"])
      expect(result.receipt).toMatchObject({ engine: "bayleaf", status: "verified" })
      expect(result.dfySource).toContain("SetCopy(original)")
      expect(result.dfySource).toContain('+ {"flag"}')
      expect(result.dfySource).toContain('- {"flag"}')
      const aliases = await verify(source("original", "alias.clear()"))
      expect(aliases.status, aliases.reason).toBe("sat")
      expect(aliases.verifiedFunctions).toEqual([])
      expect(aliases.findings).toContainEqual(
        expect.objectContaining({
          ruleId: "ts/contract-violation",
          functionName: "adjust",
          filePath,
          severity: "error",
          level: "smt-proved",
          counterexample: expect.stringContaining('new Map([["active"'),
        })
      )
      const original = new Set(["flag"])
      const entries = new Map([["active", original]])
      const alias = entries.get("active")!
      alias.clear()
      expect(entries.get("active")).toBe(alias)
      expect(original.has("flag")).toBe(false)
    },
    45_000
  )

  it.skipIf(!native)(
    "checks disjointness before preserving a structural size view",
    async () => {
      const source = (same: boolean) => String.raw`
        interface SizeView { size: number }
        //@ requires entries ${same ? "===" : "!=="} view && !entries.has("selected") && view.size === view.size
        //@ ensures view.size === old(view.size)
        export function put(entries: Map<string, string>, view: SizeView): void {
          entries.set("selected", "value")
        }
      `
      const separate = await verify(source(false))
      expect(separate.status, separate.reason).toBe("verified")
      expect(separate.verifiedFunctions).toEqual(["put"])
      expect(separate.dfySource).toContain("The mutated reference may alias another live view with an incompatible payload type.")
      const aliased = await verify(source(true))
      expect(aliased.status, aliased.reason).toBe("unknown")
      expect(aliased.verifiedFunctions).toEqual([])
      expect(aliased.receipt).toBeUndefined()
      expect(aliased.findings).toContainEqual(expect.objectContaining({ functionName: "put", severity: "inconclusive", ruleId: "ts/contract-error" }))
      const entries = new Map<string, string>()
      const view: { size: number } = entries
      const before = view.size
      entries.set("selected", "value")
      expect(view.size).not.toBe(before)
    },
    35_000
  )
})
