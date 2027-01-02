import { describe, expect, it } from "bun:test"
import * as ts from "../src/lang/ts"
import { findBayleafBinary } from "../src/verify/bayleaf"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"
import type { TsDafnyVerifyResult } from "../src/verify/ts-dafny/types"

const native = findBayleafBinary() !== undefined
const filePath = "src/map-identity.ts"
const verify = async (source: string, signal?: AbortSignal) =>
  verifyTsModuleWithBayleaf(source, { ts, filePath, backend: "native", timeoutMs: 12_000, ...(signal ? { signal } : {}) })

const proved = (result: TsDafnyVerifyResult, name: string): void => {
  expect(result.status, result.reason).toBe("verified")
  expect(result.findings).toEqual([])
  expect(result.verifiedFunctions).toEqual([name])
  expect(result.receipt).toMatchObject({ engine: "bayleaf", status: "verified" })
}

const violated = (result: TsDafnyVerifyResult, name: string, witness: string): void => {
  expect(result.status, result.reason).toBe("sat")
  expect(result.verifiedFunctions).toEqual([])
  expect(result.findings).toContainEqual(
    expect.objectContaining({
      ruleId: "ts/contract-violation",
      functionName: name,
      filePath,
      severity: "error",
      level: "smt-proved",
      counterexample: expect.stringContaining(witness),
    })
  )
}

describe("reference paths through Map values", () => {
  it.skipIf(!native)(
    "keeps the selected value's identity across presence tests and rebindings",
    async () => {
      const source = (body: string) => String.raw`
        interface Cell { active: boolean }
        interface Catalog { entries: Map<string, Cell> }
        //@ ensures catalog.entries.has("selected") ==> \result === catalog.entries.get("selected")
        //@ ensures !catalog.entries.has("selected") ==> \result === fallback
        export function resolve(catalog: Catalog, fallback: Cell): Cell {
          ${body}
        }
      `
      const direct = await verify(source('const choice = catalog.entries.get("selected"); if (choice !== undefined) return choice; return fallback'))
      proved(direct, "resolve")
      expect(direct.dfySource).toContain("map<string, int>")
      expect(direct.dfySource).toContain(".Keys")
      expect(direct.dfySource).toContain('["selected"]')
      proved(
        await verify(source('let answer: Cell | undefined = fallback; if (catalog.entries.has("selected")) answer = catalog.entries.get("selected"); return answer!')),
        "resolve"
      )
      violated(
        await verify(source('const choice = catalog.entries.get("selected"); if (choice !== undefined) return { ...choice }; return fallback')),
        "resolve",
        'new Map([["selected"'
      )
      const choice = { active: false }
      const catalog = { entries: new Map([["selected", choice]]) }
      expect({ ...catalog.entries.get("selected")! }).not.toBe(choice)
    },
    40_000
  )

  it.skipIf(!native)(
    "writes through a retrieved value and updates the live Map view",
    async () => {
      const source = (write: string) => String.raw`
        interface Cell { active: boolean }
        //@ requires entries.has("selected") && !entries.get("selected")!.active
        //@ ensures entries.has("selected") && entries.get("selected")!.active === enabled
        //@ ensures entries.get("selected") === old(entries.get("selected"))
        //@ ensures !old(entries.get("selected")!.active)
        //@ ensures \result === enabled
        export function turn(entries: Map<string, Cell>, enabled: boolean): boolean {
          const chosen = entries.get("selected")!
          chosen.active = ${write}
          return chosen.active
        }
      `
      const result = await verify(source("enabled"))
      proved(result, "turn")
      expect(result.dfySource).toMatch(/map spRef\w+\s*:\s*string\s*\|/)
      violated(await verify(source("!enabled")), "turn", "enabled = true")
      const entries = new Map([["selected", { active: false }]])
      const enabled = true
      entries.get("selected")!.active = !enabled
      expect(entries.get("selected")!.active).not.toBe(enabled)
    },
    35_000
  )

  it.skipIf(!native)(
    "writes Map slots through a shallow owner copy and preserves entry aliases",
    async () => {
      const source = (stored: string) => String.raw`
        interface Cell { active: boolean }
        interface Catalog { entries: Map<string, Cell> }
        function put(map: Map<string, Cell>, item: Cell): void {
          map.set("selected", ${stored})
        }
        //@ ensures catalog.entries.get("selected") === replacement
        //@ ensures catalog.entries.get("retained") === old(catalog.entries.get("retained"))
        //@ ensures old(catalog.entries) === catalog.entries
        export function update(catalog: Catalog, replacement: Cell): void {
          const copied = { ...catalog }
          put(copied.entries, replacement)
        }
      `
      const result = await verify(source("item"))
      proved(result, "update")
      expect(result.dfySource).toContain('["selected" :=')
      violated(await verify(source("{ ...item }")), "update", "replacement = {")
      const replacement = { active: true }
      const catalog = { entries: new Map<string, typeof replacement>() }
      const copied = { ...catalog }
      copied.entries.set("selected", { ...replacement })
      expect(catalog.entries.get("selected")).not.toBe(replacement)
    },
    40_000
  )

  it.skipIf(!native)(
    "allocates a shallow Map copy and keeps the stored objects",
    async () => {
      const source = (construction: string) => String.raw`
        interface Cell { active: boolean }
        //@ ensures \result !== entries
        //@ ensures \result.get("retained") === entries.get("retained")
        //@ ensures \result.get("new") === added
        //@ ensures entries.get("new") === old(entries.get("new"))
        export function copy(entries: Map<string, Cell>, added: Cell): Map<string, Cell> {
          const output: Map<string, Cell> = ${construction}
          output.set("new", added)
          return output
        }
      `
      const result = await verify(source("new Map(entries)"))
      proved(result, "copy")
      expect(result.dfySource).toContain("MapCopy(entries)")
      violated(await verify(source("entries")), "copy", "entries = new Map(")
      const entries = new Map([["retained", { active: false }]])
      const copy = new Map(entries)
      expect(copy).not.toBe(entries)
      expect(copy.get("retained")).toBe(entries.get("retained"))
    },
    40_000
  )

  it.skipIf(!native)(
    "keeps the last entry's identity for a repeated key in a Map initializer",
    async () => {
      const source = (last: string) => String.raw`
        interface Cell { active: boolean }
        //@ ensures \result === latest
        export function read(first: Cell, latest: Cell): Cell {
          const entries: Map<string, Cell> = new Map([["slot", first], ["slot", ${last}]])
          return entries.get("slot")!
        }
      `
      const result = await verify(source("latest"))
      proved(result, "read")
      violated(await verify(source("first")), "read", "latest = {")
      const latest = { active: false }
      const first = { active: false }
      expect(
        new Map([
          ["slot", first],
          ["slot", latest],
        ]).get("slot")
      ).toBe(latest)
    },
    35_000
  )

  it.skipIf(!native)(
    "preserves or clears the remaining key domain on the selected edit path",
    async () => {
      const source = (removed: string) => String.raw`
        interface Cell { active: boolean }
        //@ requires entries.has("removed") && entries.has("retained")
        //@ ensures !entries.has("removed")
        //@ ensures keep ==> entries.get("retained") === old(entries.get("retained"))
        //@ ensures !keep ==> entries.size === 0
        export function prune(entries: Map<string, Cell>, keep: boolean): void {
          const alias = entries
          if (keep) alias.delete("${removed}")
          else alias.clear()
        }
      `
      const result = await verify(source("removed"))
      proved(result, "prune")
      expect(result.dfySource).toContain('- {"removed"}')
      expect(result.dfySource).toContain("map[]")
      violated(await verify(source("retained")), "prune", "keep = true")
      const kept = { active: true }
      const entries = new Map([
        ["removed", { active: false }],
        ["retained", kept],
      ])
      entries.delete("retained")
      expect(entries.has("removed")).toBe(true)
    },
    40_000
  )

  it.skipIf(!native)(
    "updates aliases even when the contract observes only fields",
    async () => {
      const source = (assigned: string) => String.raw`
        interface Cell { active: boolean }
        function set(cell: Cell): void { cell.active = ${assigned} }
        //@ requires entries.has("selected") && !entries.get("selected")!.active
        //@ ensures entries.get("selected")!.active
        export function change(entries: Map<string, Cell>): void {
          const mirror = entries
          const cell = mirror.get("selected")!
          set(cell)
        }
      `
      const result = await verify(source("true"))
      proved(result, "change")
      expect(result.dfySource).toContain("map spRef")
      expect(result.dfySource).not.toMatch(/requires .*entries\[.*\] == entries\[/)
      violated(await verify(source("false")), "change", 'new Map([["selected"')
      const cell = { active: false }
      const entries = new Map([["selected", cell]])
      const mirror = entries
      mirror.get("selected")!.active = false
      expect(entries.get("selected")!.active).toBe(false)
    },
    35_000
  )

  it.skipIf(!native)(
    "keeps stored null distinct from a missing Map key",
    async () => {
      const source = (onNull: string) => String.raw`
        interface Cell { active: boolean }
        type Catalog = Map<string, Cell | null>
        //@ ensures entries.get("selected") === null ==> \result === null
        //@ ensures entries.get("selected") === undefined ==> \result === fallback
        //@ ensures entries.get("selected") !== null && entries.get("selected") !== undefined ==> \result === entries.get("selected")
        export function resolve(entries: Catalog, fallback: Cell): Cell | null {
          const selected = entries.get("selected")
          if (selected === null) return ${onNull}
          return selected ?? fallback
        }
      `
      const result = await verify(source("selected"))
      proved(result, "resolve")
      expect(result.dfySource).toContain('MapGetOption(entries, "selected")')
      expect(result.dfySource).not.toContain("Option<Option<Cell>>")
      violated(await verify(source("fallback")), "resolve", 'new Map([["selected", null]]')
      const entries = new Map<string, { active: boolean } | null>([["selected", null]])
      expect(entries.get("selected")).toBeNull()
      expect(entries.get("invalid")).toBeUndefined()
    },
    35_000
  )

  it.skipIf(!native)(
    "returns a required reference after rejecting both absent values",
    async () => {
      const source = (present: string) => String.raw`
        interface Cell { active: boolean }
        //@ ensures entries.get("selected") == null ==> \result === fallback
        //@ ensures entries.get("selected") != null ==> \result === entries.get("selected")
        export function present(entries: Map<string, Cell | null>, fallback: Cell): Cell {
          const choice = entries.get("selected")
          if (choice === null || choice === undefined) return fallback
          return ${present}
        }
      `
      const result = await verify(source("choice"))
      proved(result, "present")
      expect(result.dfySource).toContain("choice.value")
      violated(await verify(source("fallback")), "present", 'new Map([["selected"')
      const chosen = { active: true }
      const fallback = { active: true }
      expect(new Map([["selected", chosen]]).get("selected")).not.toBe(fallback)
    },
    35_000
  )

  it.skipIf(!native)(
    "checks concrete Map witnesses against the entire entry domain",
    async () => {
      const source = (value: string) => String.raw`
        interface Cell { active: boolean }
        //@ requires entries.has("selected") && entries.get("selected") === undefined
        //@ ensures \result === entries
        export function retain(entries: Map<string, ${value}>): Map<string, ${value}> {
          return entries
        }
      `
      proved(await verify(source("Cell | undefined")), "retain")
      const impossible = await verify(source("Cell"))
      expect(impossible.status).toBe("unknown")
      expect(impossible.verifiedFunctions).toEqual([])
      expect(impossible.receipt).toBeUndefined()
      expect(impossible.findings).toContainEqual(
        expect.objectContaining({
          ruleId: "ts/contract-error",
          severity: "error",
          functionName: "retain",
          filePath,
          message: expect.stringContaining("semantically contradictory"),
        })
      )
      const stored = new Map([["selected", undefined]])
      expect(stored.has("selected")).toBe(true)
      expect(stored.get("selected")).toBeUndefined()
    },
    30_000
  )

  it.skipIf(!native)(
    "copies a stored optional reference through Array.at with a relative index",
    async () => {
      const source = (position: string) => String.raw`
        interface Cell { active: boolean }
        //@ ensures rows.at(-1) === undefined ==> \result === fallback
        //@ ensures rows.at(-1) !== undefined ==> \result === rows.at(-1)
        export function last(rows: (Cell | null | undefined)[], fallback: Cell): Cell | null {
          const choice = rows.at(${position})
          if (choice === undefined) return fallback
          return choice
        }
      `
      const result = await verify(source("-1"))
      proved(result, "last")
      // The input carries a slot and a nullable payload. Get projects the
      // slot away before .at returns the single payload option.
      expect(result.dfySource).toContain("rows: seq<Option<Option<Cell>>>")
      expect(result.dfySource).toContain("var choice: Option<Cell> := SeqAtOption(SpReadSlots(rows), -1);")
      violated(await verify(source("0")), "last", "rows = [")
      const rows = [undefined, null]
      expect(rows.at(-1)).toBeNull()
      expect(rows.at(0)).toBeUndefined()
    },
    35_000
  )

  it.skipIf(!native)(
    "checks a hole and a present undefined through the same relative lookup",
    async () => {
      const source = String.raw`interface Cell { active: boolean }
        //@ requires rows.length === 1 && rows.at(-1) === undefined
        //@ ensures \result === Object.hasOwn(rows, 0)
        function found(rows: (Cell | null | undefined)[]): boolean { return rows.indexOf(undefined) === 0 }`
      proved(await verify(source), "found")
      const present = await verify(source.replace("=== Object.hasOwn(rows, 0)", "=== false"))
      const absent = await verify(source.replace("=== Object.hasOwn(rows, 0)", "=== true"))
      violated(present, "found", "rows = [undefined]")
      violated(absent, "found", "new Array(1)")
      for (const failure of [present, absent]) expect(failure.counterexamples[0]).toMatchObject({ replayed: true, confirmedObligation: true })
      const own = [undefined],
        hole = new Array<undefined>(1)
      expect([own.at(-1), hole.at(-1)]).toEqual([undefined, undefined])
      expect([own.indexOf(undefined), hole.indexOf(undefined)]).toEqual([0, -1])
    },
    35000
  )

  it.skipIf(!native)(
    "leaves unsupported reference-valued keys unproved beside a verified function",
    async () => {
      const result = await verify(String.raw`
        interface Key { flag: boolean }
        interface Cell { active: boolean }
        //@ ensures \result === entries.get(key)
        export function load(entries: Map<Key, Cell>, key: Key): Cell | undefined {
          return entries.get(key)
        }
        //@ ensures \result
        export function independent(): boolean { return true }
      `)
      expect(result.status).toBe("unknown")
      expect(result.verifiedFunctions).toEqual(["independent"])
      expect(result.findings).toContainEqual(expect.objectContaining({ functionName: "load", severity: "inconclusive", ruleId: "ts/contract-error" }))
    },
    20_000
  )

  it.skipIf(!native)(
    "leaves Map identity unproved when native verification is interrupted",
    async () => {
      const controller = new AbortController()
      controller.abort()
      const result = await verify(
        String.raw`
        interface Cell { active: boolean }
        //@ ensures \result === entries.get("selected")
        export function load(entries: Map<string, Cell>): Cell | undefined {
          return entries.get("selected")
        }
      `,
        controller.signal
      )
      expect(result.status).toBe("timeout")
      expect(result.receipt).toBeUndefined()
      expect(result.verifiedFunctions).toEqual([])
    },
    20_000
  )
})
