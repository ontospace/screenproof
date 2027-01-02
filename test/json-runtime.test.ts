import { expect, test } from "bun:test"
import { mkdtempSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join, resolve } from "node:path"
import { corePlugin, runPlugin } from "../src/authoring"
import type { VerificationReceipt } from "../src/receipt"

const rule = "core/json-runtime"
const run = async (source: string, options = {}, maxStates = 1000) =>
  runPlugin(corePlugin, { "input.ts": source }, { config: { extends: [], rules: { [rule]: ["error", options] }, engines: { maxStates } } })

const example = `declare function answer(): string
function print(value: unknown) { return String(value) }
export function example() {
  return print(JSON.parse(answer())?.user?.name)
}
export function parseGuard(data:string) {
  let value: unknown
  try { value = JSON.parse(data)?.user?.name } catch { return "" }
  return print(value)
}
export function typeGuard(data:string) {
  const value = JSON.parse(data)?.user?.name
  return typeof value === "string" ? print(value) : ""
}
export function guarded(data:string) {
  let value: unknown
  try { value = JSON.parse(data)?.user?.name } catch { return "" }
  return typeof value === "string" ? print(value) : ""
}`

test("the parser and the converting printer have independent exceptional exits", async () => {
  const report = await run(example)
  const findings = report.findings.map((f) => [f.meta?.subject, f.meta?.exception, f.severity, f.level])
  expect(findings).toEqual([
    ["input.ts:3:1 example", "SyntaxError", "error", "model-checked"],
    ["input.ts:3:1 example", "TypeError", "error", "model-checked"],
    ["input.ts:6:1 parseGuard", "TypeError", "error", "model-checked"],
    ["input.ts:11:1 typeGuard", "SyntaxError", "error", "model-checked"],
  ])
  expect(report.proved.map((p) => [p.subject, p.level])).toEqual([["input.ts:15:1 guarded", "model-checked"]])
})

test("replay every reported input against the original fixture including nested array join", async () => {
  // This fixture is static. Screenproof itself never imports or executes project code.
  const js = new Bun.Transpiler({ loader: "ts" }).transformSync(example.replaceAll("export ", ""))
  const bind = new Function("answer", js + "\nreturn { example, parseGuard, typeGuard, guarded }") as (answer: () => string) => Record<string, (raw: string) => string>
  const report = await runPlugin(corePlugin, { "input.ts": example }, { config: { extends: ["recommended"] } })
  const failures = report.findings.filter((f) => f.code === rule)
  expect(failures).toHaveLength(4)
  for (const f of failures) {
    expect(f.receipt).toMatchObject({ engine: "model-checker", projection: "violated", status: "sat", ruleId: rule })
    const item = JSON.parse(f.counterexample!) as {
      subject: string
      exception: string
      trace: string[]
      inputs: Record<string, string>
      alternatives: { inputs: Record<string, string> }[]
    }
    const name = item.subject.split(" ")[1]!
    if (item.exception === "TypeError") {
      expect(Object.values(item.inputs)).toEqual(['{"user":{"name":{"toString":null}}}'])
      expect(item.trace).toContain("toString=own")
      expect(item.alternatives).toHaveLength(1)
      expect(Object.values(item.alternatives[0]!.inputs)).toEqual(['{"user":{"name":[[{"toString":null}]]}}'])
    }
    for (const sample of [item, ...item.alternatives]) {
      const raw = Object.values(sample.inputs)[0]!
      const fixture = bind(() => raw)
      expect(() => fixture[name]!(raw)).toThrow(item.exception === "TypeError" ? TypeError : SyntaxError)
      expect(fixture.guarded!(raw)).toBe("")
    }
  }
  expect(bind(() => "").guarded!('{"user":{"name":"Ada"}}')).toBe("Ada")
  const safe = report.proved.find((p) => p.ruleId === rule)!
  expect(safe.receipt).toMatchObject({ engine: "model-checker", projection: "holds", status: "verified", ruleId: rule })
  expect(safe.receipt!.assertionCount).toBeGreaterThan(1)
  expect(JSON.parse(safe.detail).conversions).toBeGreaterThan(0)
})

test("destructured parser, aliased sink, early exits, interpolation and intervening mutation", async () => {
  const source = `const {parse:decode}=JSON
const emit=(x:unknown)=>\`name=\${x}\`
export const render=(body:string)=>{
  let profile
  try { profile=decode(body)?.["customer"] } catch {return ""}
  if(typeof profile?.display!=="string") return ""
  const alias=profile
  CHANGE
  return emit(profile.display)
}`
  const safe = await run(source.replace("CHANGE", 'alias.display="changed"'))
  expect(safe.findings).toEqual([])
  expect(safe.proved.map((p) => [p.subject, p.level])).toEqual([["input.ts:3:14 render", "model-checked"]])
  const changed = await run(source.replace("CHANGE", "alias.display={toString:null}"))
  expect(changed.proved).toEqual([])
  expect(changed.findings.map((f) => [f.meta?.exception, f.level, f.meta?.inputs])).toEqual([["TypeError", "model-checked", { body: '{"customer":{"display":""}}' }]])
})

test("catch filters, rethrows and finally completions preserve the escaped exception", async () => {
  const report = await run(`
function read(body:string){return ""+JSON.parse(body)?.display}
export function filter(body:string){try{return read(body)}catch(e){if(e instanceof SyntaxError)return ""; throw e}}
export function swallowed(body:string){try{return read(body)}catch{return ""}}
export function suppressed(body:string){try{return read(body)}finally{return ""}}
export function cleanup(body:string){try{return read(body)}finally{void 0}}`)
  expect(report.findings.map((f) => [f.meta?.subject, f.meta?.exception, f.level])).toEqual([
    ["input.ts:3:1 filter", "TypeError", "model-checked"],
    ["input.ts:6:1 cleanup", "SyntaxError", "model-checked"],
    ["input.ts:6:1 cleanup", "TypeError", "model-checked"],
  ])
  expect(report.proved.map((p) => p.subject)).toEqual(["input.ts:4:1 swallowed", "input.ts:5:1 suppressed"])
})

test("a check on the top object does not guard the array elements", async () => {
  const source = `export function show(raw:string){
    let field
    try{field=JSON.parse(raw)?.nested}catch{return ""}
    if(!field || typeof field!=="object" || Object.hasOwn(field,"toString"))return ""
    return String(field)
  }`
  const bad = await run(source)
  expect(bad.findings.map((f) => [f.meta?.throughArray, f.meta?.inputs, f.level])).toEqual([[true, { raw: '{"nested":[[{"toString":null}]]}' }, "model-checked"]])
  const good = await run(source.replace("!field ||", "!field || Array.isArray(field) ||"))
  expect(good.findings).toEqual([])
  expect(good.proved.map((p) => p.level)).toEqual(["model-checked"])
})

test("re-parsing keeps the same input tree but returns a fresh object", async () => {
  const result = await run(`
export function same(raw:string) {
 let first
 try {first=JSON.parse(raw)} catch {return ""}
 if (typeof first?.name === "string") return String(JSON.parse(raw)?.name)
 return ""
}
export function identity(raw:string) {
 let first
 try {first=JSON.parse(raw)} catch {return ""}
 const second=JSON.parse(raw)
 if(first!==second && Array.isArray(first))return String(second)
 return ""
}`)
  expect(result.proved.map((p) => p.subject)).toEqual(["input.ts:2:1 same"])
  expect(result.findings.map((f) => [f.meta?.subject, f.meta?.exception, f.meta?.inputs])).toEqual([["input.ts:8:1 identity", "TypeError", { raw: '[[{"toString":null}]]' }]])
})

test("local implementations override host names, and ambient printers require a contract", async () => {
  const source = "declare function supply():string; print(JSON.parse(supply())?.user?.name)"
  const unknown = await run(source)
  expect(unknown.findings.filter((f) => f.severity === "error").map((f) => f.meta?.exception)).toEqual(["SyntaxError"])
  const conditional = unknown.findings.find((f) => f.meta?.exception === "TypeError")!
  expect(conditional).toMatchObject({ severity: "inconclusive", level: "unverified" })
  expect(conditional.receipt).toBeUndefined()
  const config = { stringPrinters: ["print"], stringSources: ["supply"] }
  const contracted = await run("print(JSON.parse(supply())?.user?.name)", config)
  expect(contracted.findings.map((f) => [f.meta?.exception, f.level])).toEqual([
    ["SyntaxError", "model-checked"],
    ["TypeError", "model-checked"],
  ])
  const local = await run(
    `function print(x:unknown){return 42}
    function supply(){return '{"user":{"name":{"toString":null}}}'}
    print(JSON.parse(supply())?.user?.name)`,
    config
  )
  expect(local.findings).toEqual([])
  expect(local.proved.map((p) => p.level)).toEqual(["model-checked"])
  const shadow = await run("const JSON={parse:(x:string)=>x}; export function run(raw:string){return String(JSON.parse(raw))}")
  expect(shadow.findings).toEqual([])
  expect(shadow.proved).toEqual([])
})

test("constant JSON, skipped chains and grouped property reads", async () => {
  const result = await run(`export function safe(){return String(JSON.parse("null")?.u.name)}
export function grouped(){return String((JSON.parse("null")?.u).name)}
export function nested(){return String(JSON.parse('[null, [null, {"toString": false}]]'))}
export function inherited(){return String(JSON.parse('{"__proto__":{"toString":false},"valueOf":false}'))}
export function unreachable(){if(false)return JSON.parse('!')}`)
  expect(result.findings.map((f) => [f.meta?.subject, f.meta?.exception, f.meta?.throughArray])).toEqual([
    ["input.ts:2:1 grouped", "TypeError", false],
    ["input.ts:3:1 nested", "TypeError", true],
  ])
  expect(result.proved.map((p) => p.subject)).toEqual(["input.ts:1:1 safe", "input.ts:4:1 inherited"])
})

test("a reviver or exhausted search leaves no proof for that entry", async () => {
  const report = await run(`export function parse(raw:string, custom:boolean){
    try {if(custom)return JSON.parse(raw, (k,v)=>v); return JSON.parse(raw)}
    catch{return ""}
  }`)
  expect(report.proved).toEqual([])
  expect(report.findings.map((f) => [f.severity, f.level])).toEqual([["inconclusive", "unverified"]])
  expect(report.findings[0]!.message).toContain("reviver")
  const interrupted = await run("export const decode=(text:string)=>{try{return JSON.parse(text)}catch{return null}}", {}, 1)
  expect(interrupted.proved).toEqual([])
  expect(interrupted.findings.map((f) => [f.severity, f.level])).toEqual([["inconclusive", "unverified"]])
  expect(interrupted.findings[0]!.message).toContain("budget exhausted")
})

test("object method calls, array join and text providers use their runtime bindings", async () => {
  const report = await run(`export default (read:()=>string)=>{
    let value
    try {value=JSON.parse(read())?.box?.label} catch {return ""}
    return value?.toString()
  }`)
  expect(report.findings.map((f) => [f.meta?.subject, f.meta?.inputs, f.meta?.exception, f.level])).toEqual([
    ["input.ts:1:1 default", { "read()#1": '{"box":{"label":{"toString":null}}}' }, "TypeError", "model-checked"],
  ])
  expect(report.findings[0]!.meta?.alternatives).toEqual([expect.objectContaining({ throughArray: true })])
  const join = await run(`export function join(raw:string){
    let list
    try{list=JSON.parse(raw)}catch{return ""}
    if(!Array.isArray(list))return ""
    return list.join()
  }`)
  expect(join.findings.map((f) => [f.meta?.throughArray, f.meta?.exception, f.level])).toEqual([[true, "TypeError", "model-checked"]])
})

test("module execution cannot verify unreachable functions or duplicate startup faults", async () => {
  const source = `const payload=JSON.parse('{"name":{"toString":false}}')
export function unused(body:string){if(false)return JSON.parse(body)}
export function display(){return String(payload.name)}`
  const valid = await run(source)
  expect(valid.findings.map((f) => [f.meta?.subject, f.meta?.exception])).toEqual([["input.ts:3:1 display", "TypeError"]])
  expect(valid.proved.map((p) => p.subject)).toEqual(["input.ts:1:1 <module>"])
  const broken = await run(source.replace('{"name":{"toString":false}}', "{"))
  expect(broken.findings.map((f) => [f.meta?.subject, f.meta?.exception])).toEqual([["input.ts:1:1 <module>", "SyntaxError"]])
  expect(broken.proved).toEqual([])
})

test("cold CLI defaults check syntax and coercion in the same file", () => {
  const cwd = mkdtempSync(join(tmpdir(), "screenproof-json-"))
  try {
    writeFileSync(join(cwd, "answer.ts"), example)
    const cli = Bun.spawnSync({
      cmd: [process.execPath, resolve(import.meta.dir, "../src/bin/screenproof.ts"), "check", ".", "--no-cache", "--format", "json"],
      cwd,
      timeout: 25000,
    })
    expect(cli.exitCode, cli.stderr.toString()).toBe(1)
    const report = JSON.parse(cli.stdout.toString()) as VerificationReceipt
    expect(
      report.findings
        .filter((f) => f.code === rule)
        .map((f) => [f.meta?.subject, f.meta?.exception, f.level])
        .sort()
    ).toEqual(
      [
        ["answer.ts:3:1 example", "SyntaxError", "model-checked"],
        ["answer.ts:3:1 example", "TypeError", "model-checked"],
        ["answer.ts:6:1 parseGuard", "TypeError", "model-checked"],
        ["answer.ts:11:1 typeGuard", "SyntaxError", "model-checked"],
      ].sort()
    )
    expect(report.proved.filter((p) => p.ruleId === rule).map((p) => [p.subject, p.level])).toEqual([["answer.ts:15:1 guarded", "model-checked"]])
  } finally {
    rmSync(cwd, { recursive: true, force: true })
  }
}, 30000)
