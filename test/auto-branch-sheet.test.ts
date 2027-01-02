import { expect, test } from "bun:test"
import { runAutoProofs } from "../src/verify/auto-proof"
import { replayBranchInputs } from "../src/verify/auto-proof/float-replay"

const body = `import * as tab from "xlsx"
const KEY = "Name", MARK = "- active"
const tags = {de:"de",en:"en"}
const state = {enabled:true}
function keep(text:string, record:{current:string|null}){
 const flagged=text.endsWith(MARK)
 const code=flagged ? text.slice(0,-MARK.length).trimEnd() : text
 if(!Object.prototype.hasOwnProperty.call(tags,code)) return false
 if(Intl.getCanonicalLocales(code)[0] !== code)return false
 if(flagged)record.current=code
 return true
}
export function read(book:tab.WorkBook){
 const sheet=book.Sheets[book.SheetNames[0]]
 const range=tab.utils.decode_range(sheet["!ref"])
 const rows=tab.utils.sheet_to_json(sheet,{range,header:1,raw:false,blankrows:true,defval:""})
 const row=rows[0]
 const first=row[0]
 if(first.trim()!==KEY || !state.enabled)return false
 const selected=[]
 const record={current:null}
 for(const text of row.slice(1)){
   if(keep(text,record))selected.push(text)
 }
 if(!record.current)return false
 if(selected.length<2)return false
 return true
}`

const path = "sheet.ts",
  ruleId = "ts/unreachable-or-assertion-fail"
const sites = [10, 25, 26].map((n) => path + ":" + n)
const site = path + ":26"
const options = { enabledRuleIds: new Set([ruleId]) }
const explain = (code: string) => runAutoProofs([{ path, code }], { ...options, explainBranches: new Set(sites) })

test("a workbook passes range decoding, header checks, callback mutation and a minimum size query", async () => {
  for (const code of [body, body.replaceAll("tab", "xl").replaceAll("selected", "chosen").replaceAll("record", "currentState")]) {
    const result = await explain(code)
    expect(result.branches?.map((b) => [b.location, b.arm, b.status, b.status === "reachable" && b.level])).toEqual(
      sites.flatMap((s) => ["then", "else"].map((arm) => [s, arm, "reachable", "static-ir-proved"]))
    )
    for (const b of result.branches!.filter((v) => v.location === site)) {
      if (b.status !== "reachable") throw Error("missing workbook")
      expect(b.premises).toContainEqual(expect.stringContaining("SheetJS 0.20"))
      expect(b.premises).toContainEqual(expect.stringContaining('Intl.getCanonicalLocales("de")'))
      const premise = b.premises?.join(" ")
      expect(premise).not.toContain("module initialization remains incomplete")
      expect(result.trustBoundary).toContainEqual(expect.objectContaining({ surface: expect.stringContaining(site + ":5 " + b.arm), reason: premise }))
      expect(b.witness).toHaveLength(1)
      const call = b.witness[0]!
      expect(call.startsWith("JavaScript call read(")).toBe(true)
      const sheet = JSON.parse(call.slice(call.indexOf("(") + 1, -1)).Sheets.Sheet1
      expect(sheet["!ref"]).toBe(b.arm === "then" ? "A1:B1" : "A1:C1")
      expect(sheet["!data"][0].map((c: { w: string }) => c.w)).toEqual(b.arm === "then" ? ["Name", "de - active"] : ["Name", "de - active", "en"])
    }
  }
  const regular = await runAutoProofs([{ path, code: body }], options)
  expect(regular.proved).toContainEqual(
    expect.objectContaining({
      subject: site,
      ruleId,
      level: "static-ir-proved",
      property: expect.stringContaining("SheetJS 0.20"),
      detail: expect.stringContaining("else via JavaScript call read("),
    })
  )
  expect(regular.branches).toBeUndefined()
})

test("inverting the write blocks the one-column witness", async () => {
  const changed = await explain(body.replace("if(flagged)record.current=code", "if(!flagged)record.current=code"))
  expect(changed.branches?.filter((v) => v.location === site).map((b) => [b.arm, b.status])).toEqual([
    ["then", "inconclusive"],
    ["else", "reachable"],
  ])
  expect(changed.proved.some((p) => p.subject === site)).toBeFalse()
})

test("a conditional post-startup trace retains binding and heap consistency", async () => {
  const conditional = await explain(body + ";new WeakMap()")
  expect(conditional.branches?.filter((v) => v.location === site)).toEqual(
    ["then", "else"].map((arm) => expect.objectContaining({ arm, status: "reachable", premises: expect.arrayContaining([expect.stringContaining("Binding digest")]) }))
  )
  expect(conditional.proved).toContainEqual(expect.objectContaining({ subject: site, property: expect.stringContaining("Ordinary module initialization remains incomplete") }))
  for (const suffix of [";const other=state;other.enabled=false;new WeakMap()", ";throw 1", ";import {f} from './absent'; f()"]) {
    const failed = await explain(body + suffix)
    expect(failed.branches?.filter((v) => v.location === site).map((v) => v.status)).toEqual(["inconclusive", "inconclusive"])
    expect(failed.proved.some((p) => p.subject === site)).toBeFalse()
  }
})

test("other SheetJS options, mismatched cache content and unknown locale methods cannot inherit a trace", async () => {
  for (const code of [
    body.replace("raw:false", "raw:true"),
    body.replace("const rows=", 'sheet["!data"][0][0].v="changed";const rows='),
    body.replace("Intl.getCanonicalLocales(code)", "Intl(code)"),
    body.replace("Intl.getCanonicalLocales(code)", 'Intl.getCanonicalLocales("bad tag")'),
  ]) {
    const result = await explain(code)
    expect(result.branches?.filter((b) => b.location === site).map((b) => b.status)).toEqual(["inconclusive", "inconclusive"])
    expect(result.proved.some((p) => p.subject === site)).toBeFalse()
  }
  const bare = await replayBranchInputs([{ path, code: body }], [{ file: path, exportName: "read", args: [{ SheetNames: ["S"], Sheets: { S: { "!ref": "A1" } } }] }])
  expect(bare[0]).toMatchObject({ completion: "inconclusive", reached: [] })
  const cancelled = await runAutoProofs([{ path, code: body }], { ...options, signal: AbortSignal.abort() })
  expect(cancelled.proved).toEqual([])
  expect(cancelled.trustBoundary).toContainEqual(expect.objectContaining({ surface: "auto-proof:cancelled" }))
})

test("an aliased workbook type keeps the runtime namespace binding separate", async () => {
  const named = body.replace('import * as tab from "xlsx"', 'import * as tab from "xlsx"; import type {WorkBook as Input} from "xlsx"').replace("book:tab.WorkBook", "book:Input")
  const result = await explain(named)
  expect(result.branches?.filter((b) => b.location === site).map((b) => [b.arm, b.status])).toEqual([
    ["then", "reachable"],
    ["else", "reachable"],
  ])
  const local = named.replace('import type {WorkBook as Input} from "xlsx"', "type Input = {Sheets:never, SheetNames:never}")
  const mismatched = await explain(local)
  expect(mismatched.proved.some((p) => p.subject === site)).toBeFalse()
  expect(mismatched.branches?.some((b) => b.status === "reachable" && b.premises?.some((p) => p.includes("SheetJS")))).toBeFalse()
})
