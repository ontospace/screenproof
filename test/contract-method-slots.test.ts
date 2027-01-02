import { describe, expect, it } from "bun:test"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"

const filePath = "src/list-methods.ts"
const check = async (source: string, signal?: AbortSignal) => verifyTsModuleWithBayleaf(source, { filePath, resolveImports: false, backend: "native", signal })
const prove = async (name: string, source: string) => {
  const evidence = await check(source)
  expect(evidence.status, evidence.reason).toBe("verified")
  expect(evidence.verifiedFunctions).toEqual([name])
  expect(evidence.findings).toEqual([])
  expect(evidence.receipt).toMatchObject({ engine: "bayleaf", status: "verified" })
  expect(evidence.receipt?.assertionCount).toBeGreaterThan(0)
  return evidence.dfySource
}
const missing = async (name: string, source: string, operation: string) => {
  const failure = await check(source)
  expect(failure.status, failure.reason).toBe("sat")
  expect(failure.verifiedFunctions).toEqual([])
  expect(failure.receipt).toBeUndefined()
  expect(failure.findings[0]).toMatchObject({
    filePath,
    functionName: name,
    ruleId: "ts/contract-violation",
    level: "property-checked",
    message: expect.stringContaining(operation + "() on undefined"),
  })
  expect(failure.counterexamples[0]).toMatchObject({ functionName: name, confirmedObligation: true, replayed: true })
  return failure.counterexamples[0]?.bindings
}

// Real list transformations from the SQL inventory reader. Keep the source
// declarations intact to exercise both the callee and its caller's obligations.
const contains = String.raw`const sameList = (a: string[], b: string[]): boolean => a.join(",") === b.join(",")
const hasList = (lists: string[][], list: string[]): boolean => {
  for (let i = 0; i < lists.length; i++) {
    //@ invariant 0 <= i && i <= lists.length
    const existing = lists[i]
    if (existing !== undefined && sameList(existing, list)) return true
  }
  return false
}`

const rename = String.raw`const rekeyed = (lists: string[][], from: string, to: string): string[][] => {
  const out: string[][] = []
  for (let i = 0; i < lists.length; i++) {
    //@ invariant 0 <= i && i <= lists.length
    const list = lists[i]
    if (list === undefined) continue
    if (!list.includes(from)) out.push(list)
    else if (to !== "") {
      const next: string[] = []
      for (let k = 0; k < list.length; k++) {
        //@ invariant 0 <= k && k <= list.length
        const key = list[k]
        if (key !== undefined) next.push(key === from ? to : key)
      }
      out.push(next)
    }
  }
  return out
}`

const columns = String.raw`export interface SqlNamed {
  name: string
  table: string
  /** The schema of that table, "" for the default one. */
  schema: string
  what: string
  columns: string[]
  text: string
  /** The project of the statement that declared it. */
  root: string
}
const declaredElsewhere = (named: SqlNamed[], at: number, known: SqlNamed): boolean => {
  for (let i = 0; i < named.length; i++) {
    //@ invariant 0 <= i && i <= named.length
    const item = named[i]
    if (item === undefined) continue
    const key = item.what === "unique" || item.what === "primary"
    if (i !== at && key && item.table === known.table && item.schema === known.schema && item.root === known.root && sameColumns(item.columns, known.columns)) return true
  }
  return false
}
const sameColumns = (a: string[], b: string[]): boolean => a.length === b.length && a.every((column) => b.includes(column))`

const note = String.raw`export interface ColumnReference {
  table?: string
  column?: string | null | undefined
  schema?: string
  variable?: string
  property?: string
}
export interface ColumnRelation {
  fields: string[]
  references: string[]
  model: string
}
export interface InventoryColumn {
  name: string
  property?: string
  type?: string | null
  nullable?: boolean
  list?: boolean
  references?: ColumnReference
  relation?: ColumnRelation
  values?: string[] | null
  enum?: string
}
export interface ConstraintNote {
  kind: "partial-unique" | "functional-unique"
  name: string | null
  columns: string[]
  where?: string
  expression?: string
  /** Some item of the index is not known, so the columns are not the whole key. */
  incomplete?: boolean
}
export interface InventoryTable {
  /** The SQL schema of a table outside the default one. */
  schema?: string
  name: string
  /** The SQL dialects disagree on whether the statement of this table is inside a quoted value. */
  doubtfulQuoting?: boolean
  variable?: string
  source?: string
  kind?: string
  columns: InventoryColumn[]
  uniques?: string[][]
  checks?: string[]
  constraintNotes?: ConstraintNote[]
}
const sameList = (a: string[], b: string[]): boolean => a.join(",") === b.join(",")
export const withNote = (table: InventoryTable, note: ConstraintNote): InventoryTable => {
  const notes = table.constraintNotes !== undefined ? table.constraintNotes : []
  const where = note.where !== undefined ? note.where : ""
  for (let i = 0; i < notes.length; i++) {
    //@ invariant 0 <= i && i <= notes.length
    const previous = notes[i]
    if (previous === undefined) continue
    const other = previous.where !== undefined ? previous.where : ""
    if (sameList(previous.columns, note.columns) && other === where) return table
  }
  return { ...table, constraintNotes: [...notes, note] }
}`

const rows = String.raw`const rowsEnd = (lines: string[], from: number): boolean => {
  //@ requires 0 <= from
  for (let i = from + 1; i < lines.length; i++) {
    //@ invariant from + 1 <= i
    if (lines[i]!.trim() === "\\.") return true
  }
  return false
}`

describe("typed method receivers and nested payloads", () => {
  it("checks the actual join helper at a guarded nested index and replays the missing receiver", async () => {
    const model = await prove("hasList", contains)
    expect(model).toContain("function sameList(a: seq<Option<string>>, b: seq<Option<string>>)")
    expect(model).toContain('StrJoinSlots(a, ",")')
    expect(model).toContain("sameList(existing.value, list)")
    const witness = await missing("hasList", contains.replace("existing !== undefined && ", ""), ".join")
    expect(witness).toContain("new Array(1)")
    const lists = new Array<string[]>(1)
    expect(() => lists[0]!.join(",")).toThrow(TypeError)
  }, 45000)

  it("verifies nested allocation identities through both loop back edges", async () => {
    const model = await prove("rekeyed", rename)
    expect(model).toContain("SeqIncludes(list.value, Some(from))")
    expect(model).toMatch(/invariant .*\.1\[.*\] >= 0.*JsMod/)
    expect(model).toContain("The mutated reference may alias another live view")
    expect(await missing("rekeyed", rename.replace("if (list === undefined) continue", ""), ".includes")).toContain("new Array(1)")
  }, 60000)

  it("carries nested length domains across helper calls and empty-list fallback expressions", async () => {
    const model = await prove("declaredElsewhere", columns)
    expect(model).toContain("|known.columns| <= 4294967295")
    expect(model).toMatch(/\|named\[\w+\]\.value\.columns\| <= 4294967295/)
    expect(await prove("withNote", note)).toContain("sameList(previous.value.columns, note.columns)")
  }, 90000)

  it("distinguishes fractional and sparse lookups from checked array accesses", async () => {
    const witness = await missing("rowsEnd", rows, ".trim")
    expect(witness).toMatch(/new Array\(|from = 0\.5/)
    const lines = ["\\.", "0"]
    expect(() => lines[1.5]!.trim()).toThrow(TypeError)
    const guarded = rows
      .replace("0 <= from", "Number.isSafeInteger(from) && 0 <= from && from <= lines.length")
      .replace("lines[i]!.trim()", "lines[i] !== undefined && lines[i]!.trim()")
    expect(await prove("rowsEnd", guarded)).toContain("StrTrim")
  }, 45000)

  it("evaluates the receiver before the argument and short-circuits the whole optional chain", async () => {
    const optional = String.raw`//@ requires a.length===1 && b.length===1 && a[0]===undefined && b[0]===undefined
//@ ensures \result==="ok"
function pair(a:string[][], b:string[]):string { return a[0]?.join(b[0]!.trim()) ?? "ok" }`
    const skipped = await check(optional)
    expect(skipped.status, skipped.reason).toBe("verified")
    expect(skipped.verifiedFunctions).toEqual(["pair"])
    expect(skipped.receipt).toMatchObject({ ruleId: "ts-dafny/fp-probe", engine: "smt", status: "verified" })
    expect(skipped.receipt?.assertionCount).toBeGreaterThan(0)
    expect(await missing("pair", optional.replace("?.join", "!.join"), ".join")).toContain("a = Object.assign(new Array(1)")
    expect(await missing("pair", optional.replace("a[0]===undefined", "a[0]!==undefined"), ".trim")).toContain("b = Object.assign(new Array(1)")
    const items = new Array<string[]>(1)
    let calls = 0
    const sep = () => String(++calls)
    expect(items[0]?.join(sep()) ?? "ok").toBe("ok")
    expect(() => items[0]!.join(sep())).toThrow(TypeError)
    expect(calls).toBe(0)
  }, 45000)

  it("projects aliases and renamed bracket calls onto the string receiver", async () => {
    const source = String.raw`//@ requires xs.length===1
//@ ensures \result
function clean(xs:string[]):boolean { const value=xs[0]; return value===undefined || value["trim"]().length<=value.length }`
    expect(await prove("clean", source)).toContain("StrTrim(value.value)")
    expect(await missing("clean", source.replace("value===undefined || ", ""), ".trim")).toContain("new Array(1)")
    const split = String.raw`//@ requires xs.length===1
//@ ensures \result.length>=1
function splitList(xs:string[]):string[]{ const x=xs[0]; return x===undefined ? ["empty"] : x.split(",") }`
    expect(await prove("splitList", split)).toContain("SpWrapSlots(StrSplit(x.value")
  }, 45000)

  it("keeps interrupted and unsupported obligations out of the proof", async () => {
    const halted = await check(contains, AbortSignal.abort())
    expect(halted.status).toBe("timeout")
    expect(halted.verifiedFunctions).toEqual([])
    expect(halted.receipt).toBeUndefined()
    const partial = await check(
      contains +
        String.raw`
//@ ensures \result.length===1
function limited(s:string):string[]{return s.split(",",1)}`
    )
    expect(partial.status, partial.reason).toBe("unknown")
    expect(partial.verifiedFunctions).toEqual(["hasList"])
    expect(partial.findings[0]).toMatchObject({ functionName: "limited", severity: "inconclusive" })
    expect(partial.receipt).toBeUndefined()
  }, 45000)
})
