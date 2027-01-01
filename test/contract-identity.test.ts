import { describe, expect, it } from "bun:test"
import { findBayleafBinary } from "../src/verify/bayleaf"
import type { TsDafnyVerifyResult } from "../src/verify/ts-dafny/types"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny/verify"

const native = findBayleafBinary() !== undefined
const verify = async (name: string, source: string) => verifyTsModuleWithBayleaf(source, { filePath: `${name}.ts`, backend: "native", timeoutMs: 8_000, resolveImports: false })

const proved = (result: TsDafnyVerifyResult, name: string): void => {
  expect(result.status, result.reason).toBe("verified")
  expect(result.findings).toEqual([])
  expect(result.verifiedFunctions).toEqual([name])
  expect(result.receipt).toMatchObject({ engine: "bayleaf", status: "verified" })
}

const violated = (result: TsDafnyVerifyResult, name: string, witness: string): void => {
  expect(result.status, result.reason).toBe("sat")
  expect(result.findings).toContainEqual(
    expect.objectContaining({
      ruleId: "ts/contract-violation",
      functionName: name,
      filePath: result.filePath,
      severity: "error",
      level: "smt-proved",
      counterexample: expect.stringContaining(witness),
    })
  )
}

describe("JavaScript object identity in TypeScript contracts", () => {
  it.skipIf(!native)(
    "distinguishes same-content nullable records and preserves distinct absent values",
    async () => {
      const source = (op: string) => `
    interface Cell { active: boolean }
    //@ ensures \\result ${op} ((a === null && b === null) || (a === undefined && b === undefined) || (a !== null && a !== undefined && b !== null && b !== undefined && a.active === b.active))
    export function same(a: Cell | null | undefined, b: Cell | null | undefined): boolean { return a === b }
    `
      proved(await verify("nullable-cell-identity", source("==>")), "same")
      violated(await verify("nullable-cell-value-is-not-identity", source("<==>")), "same", "result = false")
      const left = { active: false }
      const right = { active: false }
      expect(left.active).toBe(right.active)
      expect(left).not.toBe(right)
      expect(Object.is(null, undefined)).toBe(false)
    },
    25_000
  )

  it.skipIf(!native)(
    "allocates fresh outer spreads and preserves the identity of their children",
    async () => {
      const source = `
    interface Cell { active: boolean }
    interface Tray { cells: Cell[] | null; pinned: boolean }
    //@ requires tray.cells !== null && tray.cells.length === 1
    //@ ensures \\result !== tray
    //@ ensures \\result.cells !== null && \\result.cells.length === 1
    //@ ensures \\result.cells !== tray.cells
    //@ ensures \\result.cells[0] === tray.cells[0]
    export function copy(tray: Tray): Tray {
      const cells: Cell[] = [...tray.cells!]
      const next: Tray = { ...tray, cells }
      return next
    }
    `
      const result = await verify("record-with-array-spread", source)
      proved(result, "copy")
      expect(result.dfySource).toContain("SeqCopy")
      expect(result.dfySource).toMatch(/returns \(result: Tray, spRef_\d+: \(int, \(int, seq<int>\)\)\)/)
      const revised = source.replace("const cells: Cell[] = [...tray.cells!]", "const cells: Cell[] = [{ active: tray.cells![0]!.active }]")
      const bad = await verify("record-with-copied-array-element", revised)
      expect(bad.status, bad.reason).toBe("sat")
      // Check the sparse dereference separately from the identity violation.
      expect(bad.findings).toContainEqual(
        expect.objectContaining({
          ruleId: "ts/contract-violation",
          functionName: "copy",
          level: "property-checked",
          message: expect.stringContaining("property .active on undefined"),
        })
      )
      expect(bad.counterexamples[0]?.replayed).toBe(true)
      const distinct = await verify("record-with-known-cell-copy", revised.replace("tray.cells.length === 1", "tray.cells.length === 1 && tray.cells[0] !== undefined"))
      expect(distinct.status, distinct.reason).toBe("sat")
      expect(distinct.findings).toContainEqual(expect.objectContaining({ ruleId: "ts/contract-violation", functionName: "copy", level: "smt-proved" }))
      expect(distinct.counterexamples[0]?.replayed).toBe(true)
      const original = { cells: [{ active: false }], pinned: true }
      const shallow = { ...original, cells: [...original.cells] }
      const deep = { ...original, cells: original.cells.map((cell) => ({ ...cell })) }
      expect(shallow.cells[0]).toBe(original.cells[0])
      expect(deep.cells[0]).not.toBe(original.cells[0])
    },
    25_000
  )

  it.skipIf(!native)(
    "observes guarded element writes through an array and the original parameter",
    async () => {
      const source = (written: string) => `
    interface Cell { active: boolean }
    //@ requires entries.length === 1 && entries[0] !== undefined && !entries[0].active
    //@ ensures entries[0].active === enabled
    //@ ensures old(entries[0].active) === false
    //@ ensures old(entries[0]) === entries[0]
    //@ ensures \\result === enabled
    export function mark(entries: Cell[], enabled: boolean): boolean {
      const first = entries[0]!
      if (enabled) first.active = ${written}
      return entries[0]!.active
    }
    `
      const result = await verify("array-guarded-alias-write", source("true"))
      proved(result, "mark")
      expect(result.dfySource).toMatch(/seq\(\|spRef_\d+\|, .* requires .* => .*if .*==/)
      expect(result.dfySource).toMatch(/ensures .*0 < \|spRef_\d+\|/)
      expect(result.dfySource).toMatch(/ensures \(entries\[0\]\.active == false\)/)
      const unsafe = source("false").replace(
        "entries.length === 1 && entries[0] !== undefined && !entries[0].active",
        "entries.length === 1 && entries[0] !== undefined && !entries[0].active && enabled === true"
      )
      violated(await verify("array-guarded-alias-wrong-value", unsafe), "mark", "enabled = true")
      const entries = [{ active: false }]
      const alias = entries[0]!
      alias.active = false
      expect(entries[0]!.active).toBe(false)
    },
    25_000
  )

  it.skipIf(!native)(
    "tracks the caller-owned object after a parameter binding changes",
    async () => {
      const source = `
    interface Cell { active: boolean }
    //@ requires !cell.active
    //@ ensures cell.active === wanted
    export function select(cell: Cell, redirect: boolean, wanted: boolean): void {
      const incoming = cell;
      if (redirect) cell = { active: false };
      cell.active = wanted;
      if (redirect) incoming.active = wanted;
    }
    `
      proved(await verify("caller-heap-after-rebind", source), "select")
      const unsafe = source.replace("if (redirect) incoming.active = wanted;", "").replace("requires !cell.active", "requires !cell.active && redirect === true && wanted === true")
      violated(await verify("caller-heap-missed-after-rebind", unsafe), "select", "redirect = true")
    },
    25_000
  )

  it.skipIf(!native)(
    "lowers loop appends of existing compound values",
    async () => {
      const source = `
    interface Item { active: boolean }
    //@ ensures \\result.length === records.length
    export function gather(records: Item[]): Item[] {
      const chosen: Item[] = []
      for (let i = 0; i < records.length; i++) {
        //@ invariant 0 <= i && i <= records.length
        //@ invariant chosen.length === i
        //@ decreases records.length - i
        chosen.push(records[i]!)
      }
      return chosen
    }
    `
      proved(await verify("compound-array-builder", source), "gather")
      const bad = await verify("compound-array-builder-wrong-size", source.replace("\\result.length === records.length", "\\result.length > records.length"))
      expect(bad.status, bad.reason).toBe("sat")
      expect(bad.findings).toContainEqual(expect.objectContaining({ ruleId: "ts/contract-violation", functionName: "gather", level: "smt-proved" }))
    },
    25_000
  )

  it.skipIf(!native)(
    "leaves an unresolved recursive alias outside the proved set",
    async () => {
      const result = await verify(
        "unresolved-recursive-reference",
        `
    interface Branch { active: boolean; next: Branch | null }
    //@ ensures branch.active
    export function open(branch: Branch): void { branch.active = true }
    //@ ensures \\result
    export function independent(): boolean { return true }
    `
      )
      expect(result.status).toBe("unknown")
      expect(result.verifiedFunctions).toEqual(["independent"])
      expect(result.findings).toContainEqual(
        expect.objectContaining({
          ruleId: "ts/contract-error",
          functionName: "open",
          severity: "inconclusive",
          message: expect.stringContaining("unmodeled reference edge"),
        })
      )
      expect(result.receipt).toBeUndefined()
    },
    25_000
  )
})
