import { test, expect } from "bun:test"
import { runAutoProofs } from "../src/verify/auto-proof"
const path = "calendar.ts"
const code = "ts/non-termination"
const check = (source: string, skipSmt = false) => runAutoProofs([{ path, code: source }], { enabledRuleIds: new Set([code]), skipSmt })
const fixture = `import * as d from "date-fns"
export function run(start:number,limit:number,skip:boolean){
  const cursor = new Date(start)
  while (cursor <= limit){
    const label=d.format(cursor,"yyyy-MM-dd")
    if(skip) show(label)
    cursor.setDate(cursor.getDate()+1)
  }
}`
const subject = path + ":4"

test("the Date projection proves a strict calendar rank at every back edge", async () => {
  for (const source of [
    fixture,
    fixture.replaceAll("cursor", "tick").replace("if(skip) show(label)", "if(skip){tick.setDate(tick.getDate()+2); continue}"),
    fixture.replaceAll("setDate", "setUTCDate").replaceAll("getDate", "getUTCDate"),
  ]) {
    const result = await check(source)
    const proof = result.proved.find((p) => p.subject === subject && p.ruleId === code)
    expect(proof?.level).toBe("smt-proved")
    expect(proof?.property).toContain("TimeClip")
    expect(proof?.property).toContain("date-fns.format")
    expect(proof?.detail).toContain("Obligation digests")
    expect(result.findings.some((f) => f.location === subject)).toBe(false)
  }
})
test("a skipped update, escaped receiver, overridden binding or missing solver blocks the rank", async () => {
  for (const [source, skip] of [
    [fixture.replace("show(label)", "continue"), false],
    [fixture.replace("show(label)", "{const copy=cursor; copy.setTime(1)}"), false],
    [fixture.replace("show(label)", "reset(cursor)"), false],
    [fixture.replace("show(label)", "({cursor}).cursor.setTime(0)"), false],
    [fixture.replace("show(label)", '\\u0065val("cursor.setTime(0)")'), false],
    [fixture.replace("show(label)", "process.env.TZ='UTC'"), false],
    [fixture.replace('import * as d from "date-fns"', "const d={format(p:Date){p.setTime(0)}}"), false],
    [fixture.replace("start:number", "Date:any,start:number"), false],
    [fixture, true],
  ] as const) {
    const result = await check(source, skip)
    expect(result.proved.some((p) => p.subject === subject)).toBe(false)
    expect(result.trustBoundary.some((b) => b.surface.includes(subject))).toBe(true)
  }
  const shadow = await runAutoProofs(
    [
      { path, code: fixture, imports: new Map([["date-fns", "local.ts"]]) },
      { path: "local.ts", code: "export function format(d:Date){ d.setTime(0) }" },
    ],
    { enabledRuleIds: new Set([code]) }
  )
  expect(shadow.proved.some((p) => p.subject === subject)).toBe(false)
  expect(shadow.findings).toContainEqual(expect.objectContaining({ location: subject, severity: "inconclusive" }))
})
test("only replayed fixed points are violations, including truncation to the same day", async () => {
  for (const n of [0, 0.5, 1]) {
    const result = await check(`export function run(){
   const next=new Date(0)
   while(next <= 1000){
    next.setUTCDate(next.getUTCDate()+${n})
   }
  }`)
    if (n < 1) {
      expect(result.findings).toContainEqual(
        expect.objectContaining({ location: path + ":3", severity: "error", level: "static-ir-proved", counterexample: expect.stringContaining("next.getTime() = 0") })
      )
      expect(result.proved.some((p) => p.subject === path + ":3")).toBe(false)
    } else expect(result.proved).toContainEqual(expect.objectContaining({ subject: path + ":3", ruleId: code, level: "smt-proved" }))
  }
})
test("calendar steps span gaps, folds, leap days, a skipped day and clipping", () => {
  const run = (zone: string, input: string) => {
    const result = Bun.spawnSync({
      cmd: [
        process.execPath,
        "-e",
        `
 const d=new Date("${input}")
 const t=d.getTime()
 d.setDate(d.getDate()+1)
 console.log(JSON.stringify([d.getDate(),d.getHours(),(d.getTime()-t)/3600000]))
 `,
      ],
      env: { ...process.env, TZ: zone },
    })
    expect(result.exitCode).toBe(0)
    return JSON.parse(result.stdout.toString())
  }
  expect(run("America/New_York", "2024-03-09T12:00:00")).toEqual([10, 12, 23])
  expect(run("America/New_York", "2024-03-09T02:30:00")).toEqual([10, 3, 24])
  expect(run("America/New_York", "2024-11-02T12:00:00")).toEqual([3, 12, 25])
  expect(run("Pacific/Apia", "2011-12-29T12:00:00")).toEqual([31, 12, 24])
  expect(run("UTC", "2024-02-28T12:00:00")).toEqual([29, 12, 24])
  expect(run("UTC", "+275760-09-13T00:00:00.000Z")).toEqual([null, null, null])
})
