import { describe, expect, it } from "bun:test"
import { findBayleafBinary } from "../src/verify/bayleaf"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny/verify"

const native = findBayleafBinary() !== undefined
const verify = async (name: string, source: string, signal?: AbortSignal) =>
  verifyTsModuleWithBayleaf(source, { filePath: `${name}.ts`, backend: "native", timeoutMs: 8_000, resolveImports: false, signal })

describe("heap updates across guarded object and array paths", () => {
  it.skipIf(!native)(
    "does not infer insertion order from a Set cardinality view",
    async () => {
      const result = await verify(
        "set-iteration-order-unresolved",
        `
    //@ requires entries.length === 1
    //@ ensures \\result === entries[0]
    export function first(entries: string[]): string { return [...new Set(entries)][0]! }
    `
      )
      expect(result.status).toBe("unknown")
      expect(result.verifiedFunctions).toEqual([])
      expect(result.findings).toContainEqual(
        expect.objectContaining({
          ruleId: "ts/contract-error",
          functionName: "first",
          severity: "inconclusive",
          message: expect.stringContaining("insertion order"),
        })
      )
    },
    25_000
  )

  it.skipIf(!native)(
    "reads one heap cell through different structural record views",
    async () => {
      const source = `
    interface CompactView { active: boolean }
    interface FullView { active: boolean; title: string }
    //@ requires full === compact && !compact.active
    //@ ensures \\result === wanted
    export function change(full: FullView, compact: CompactView, wanted: boolean): boolean {
      full.active = wanted
      return compact.active
    }
    `
      const result = await verify("cross-record-view-mutation", source)
      expect(result.status, result.reason).toBe("verified")
      expect(result.receipt).toMatchObject({ engine: "bayleaf", status: "verified" })
      const bad = await verify("disjoint-record-views", source.replace("full === compact", "full !== compact && wanted === true"))
      expect(bad.status, bad.reason).toBe("sat")
      expect(bad.findings).toContainEqual(expect.objectContaining({ ruleId: "ts/contract-violation", functionName: "change", level: "smt-proved" }))
    },
    25_000
  )

  it.skipIf(!native)(
    "returns an optional reference from Array.at without creating a second option",
    async () => {
      const result = await verify(
        "optional-tail-reference",
        `
    interface Cell { active: boolean }
    //@ requires entries.length === 1
    //@ ensures \\result === entries[0]
    export function tail(entries: Cell[]): Cell | undefined {
      return entries.at(-1)
    }
    `
      )
      expect(result.status, result.reason).toBe("verified")
      expect(result.receipt).toMatchObject({ engine: "bayleaf", status: "verified" })
      expect(result.dfySource).toMatch(/result, spRef_\d+ := SeqAtOption\(entries, -1\),/)
    },
    25_000
  )

  it.skipIf(!native)(
    "uses JavaScript search offsets and relative element indices",
    async () => {
      const source = `
    interface Cell { active: boolean }
    //@ requires Number.isSafeInteger(from) && from === 1
    //@ requires entries.length === 2 && entries[0] !== entries[1]
    //@ ensures \\result
    export function tail(entries: Cell[], from: number): boolean {
      return !entries.includes(entries[0]!, from) && entries.lastIndexOf(entries[1]!, -2) === -1 && entries.at(-1) === entries[1]
    }
    `
      const result = await verify("array-relative-search-offsets", source)
      expect(result.status, result.reason).toBe("verified")
      expect(result.receipt).toMatchObject({ engine: "bayleaf", status: "verified" })
      expect(result.dfySource).toContain("SeqIncludesFrom")
      expect(result.dfySource).toContain("SeqLastIndexOfClamp")
      const bad = await verify("array-relative-wrong-element", source.replace("entries.at(-1)", "entries.at(-2)"))
      expect(bad.status, bad.reason).toBe("sat")
      expect(bad.findings).toContainEqual(expect.objectContaining({ ruleId: "ts/contract-violation", functionName: "tail", level: "smt-proved" }))
      const items = [{ active: false }, { active: false }]
      expect(items.includes(items[0]!, 1)).toBe(false)
      expect(items.lastIndexOf(items[1]!, -2)).toBe(-1)
      expect(items.at(-2)).toBe(items[0])
    },
    25_000
  )

  it.skipIf(!native)(
    "keeps repeated allocations distinct from references retained by a loop",
    async () => {
      const source = `
    interface Cell { active: boolean }
    //@ ensures \\result
    export function allocate(): boolean {
      let prior: Cell | null = null
      for (let i = 0; i < 3; i++) {
        //@ invariant 0 <= i && i <= 3
        //@ decreases 3 - i
        const next: Cell = { active: false }
        if (prior !== null) {
          //@ assert next !== prior
        }
        prior = next
      }
      return true
    }
    `
      const result = await verify("array-loop-fresh-identities", source)
      expect(result.status, result.reason).toBe("verified")
      expect(result.receipt).toMatchObject({ engine: "bayleaf", status: "verified" })
      expect(result.dfySource).toMatch(/:= \(spRef_\d+ - 1\)/)
    },
    25_000
  )

  it.skipIf(!native)(
    "changes the old child only on the path where the shallow copy retains its alias",
    async () => {
      const source = `
    interface Cell { active: boolean }
    interface Tray { cell: Cell | null; pinned: boolean }
    //@ requires tray.cell !== null && !tray.cell.active && !alternate.active && tray.cell !== alternate
    //@ ensures \\result === !swap
    //@ ensures tray.cell !== null
    //@ ensures tray.cell.active === !swap
    export function activate(tray: Tray, alternate: Cell, swap: boolean): boolean {
      const mirror: Tray = { ...tray }
      if (swap) mirror.cell = alternate
      if (mirror.cell !== null) mirror.cell.active = true
      return tray.cell!.active
    }
    `
      const safe = await verify("guarded-nested-reference-replacement", source)
      expect(safe.status, safe.reason).toBe("verified")
      expect(safe.verifiedFunctions).toEqual(["activate"])
      expect(safe.receipt).toMatchObject({ engine: "bayleaf", status: "verified" })
      const mutated = source.replace("if (swap) mirror.cell = alternate", "if (!swap) mirror.cell = alternate")
      const bad = await verify("inverted-nested-reference-replacement", mutated)
      expect(bad.status, bad.reason).toBe("sat")
      expect(bad.findings).toContainEqual(expect.objectContaining({ ruleId: "ts/contract-violation", functionName: "activate", level: "smt-proved" }))

      const activate = (tray: { cell: { active: boolean } }, alternate: { active: boolean }, swap: boolean): boolean => {
        const mirror = { ...tray }
        if (!swap) mirror.cell = alternate
        mirror.cell.active = true
        return tray.cell.active
      }
      expect(activate({ cell: { active: false } }, { active: false }, true)).toBe(true)
    },
    25_000
  )

  it.skipIf(!native)(
    "writes a guarded nullable array through the parent and synchronizes the shallow copy",
    async () => {
      const source = `
    interface Cell { active: boolean }
    interface Tray { cells: Cell[] | null; pinned: boolean }
    //@ requires tray.cells !== null && tray.cells.length === 0
    //@ ensures \\result === item
    //@ ensures tray.cells !== null && tray.cells.length === 1
    export function append(tray: Tray, item: Cell): Cell {
      const mirror: Tray = { ...tray }
      if (mirror.cells !== null) mirror.cells.push(item)
      return tray.cells![0]!
    }
    `
      const safe = await verify("nullable-array-parent-push", source)
      expect(safe.status, safe.reason).toBe("verified")
      expect(safe.verifiedFunctions).toEqual(["append"])
      expect(safe.receipt).toMatchObject({ engine: "bayleaf", status: "verified" })
      const bad = await verify("nullable-array-parent-push-replaced-item", source.replace("mirror.cells.push(item)", "mirror.cells.push({ active: item.active })"))
      expect(bad.status, bad.reason).toBe("sat")
      expect(bad.findings).toContainEqual(expect.objectContaining({ ruleId: "ts/contract-violation", functionName: "append", level: "smt-proved" }))
    },
    25_000
  )

  it.skipIf(!native)(
    "searches copied array elements by identity",
    async () => {
      const source = `
    interface Cell { active: boolean }
    //@ requires items.length === 1 && items[0] !== undefined && items[0].active === other.active && items[0] !== other
    //@ ensures !\\result
    export function contains(items: Cell[], other: Cell): boolean {
      const copy: Cell[] = [...items]
      return copy.includes(other)
    }
    `
      const safe = await verify("contains-distinct-same-content-row", source)
      expect(safe.status, safe.reason).toBe("verified")
      expect(safe.receipt).toMatchObject({ engine: "bayleaf", status: "verified" })
      const bad = await verify("contains-copied-row", source.replace("copy.includes(other)", "copy.includes(items[0]!)"))
      expect(bad.status, bad.reason).toBe("sat")
      expect(bad.findings).toContainEqual(expect.objectContaining({ ruleId: "ts/contract-violation", functionName: "contains", level: "smt-proved" }))
    },
    25_000
  )

  it.skipIf(!native)(
    "preserves ghost scalar snapshots and BigInt division alongside reference identity",
    async () => {
      const result = await verify(
        "bigint-counter-alias-and-ghost",
        `
    interface Gauge { reading: bigint }
    //@ requires gauge.reading === -7n
    //@ ensures \\result === -3n
    export function halve(gauge: Gauge): bigint {
      const alias = gauge
      //@ ghost let initial = gauge.reading
      alias.reading = alias.reading / 2n
      //@ assert initial === -7n
      return gauge.reading
    }
    `
      )
      expect(result.status, result.reason).toBe("verified")
      expect(result.dfySource).toMatch(/ghost var initial := spRef_\d+\.reading;/)
      expect(result.dfySource).toMatch(/JsIntDiv\(alias\.reading, 2\)/)
      expect(result.receipt).toMatchObject({ engine: "bayleaf", status: "verified" })
    },
    25_000
  )

  it.skipIf(!native)(
    "does not credit a cancelled engine with a reference proof",
    async () => {
      const controller = new AbortController()
      controller.abort()
      const result = await verify(
        "cancelled-reference-proof",
        `
    interface Cell { active: boolean }
    //@ ensures \\result === cell
    export function retain(cell: Cell | null): Cell | null { return cell }
    `,
        controller.signal
      )
      expect(result.status).not.toBe("verified")
      expect(result.verifiedFunctions).toEqual([])
      expect(result.receipt).toBeUndefined()
    },
    25_000
  )
})
