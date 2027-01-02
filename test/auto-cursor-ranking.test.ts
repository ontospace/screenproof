import { expect, test } from "bun:test"
import { runAutoProofs } from "../src/verify/auto-proof"
const path = "grammar.ts",
  ruleId = "ts/non-termination"
const verify = (code: string, skipSmt = false) => runAutoProofs([{ path, code }], { enabledRuleIds: new Set([ruleId]), skipSmt })
const grammar = `type S={text:string,index:number}
function ch(s:S){return s.text[s.index]}
function step(s:S){ if(s.index>=s.text.length)return; s.index++ }
function nested(s:S){
 if(ch(s)==="("){
   step(s)
   return nested(s)
 }
}
export function go(){const p={text:"(",index:0};return nested(p)}`

for (const [style, source] of [
  ["postfix", grammar],
  ["compound", grammar.replaceAll("index", "at").replaceAll("text", "base").replace("s.at++", "s.at += 1").replaceAll("nested", "run")],
  ["assignment", grammar.replace("s.index++", "s.index=s.index+1").replace("s.index>=s.text.length", "s.text.length<=s.index")],
] as const)
  test("a consuming recursive call ranks by the number of remaining UTF-16 units via " + style, async () => {
    const result = await verify(source)
    const ok = result.proved.find((p) => p.ruleId === ruleId && p.subject === path + ":7")
    expect(ok?.level).toBe("smt-proved")
    expect(ok?.property).toContain("at least one UTF-16 unit")
    expect(ok?.detail).toContain("Obligation digests")
    expect(result.findings).toEqual([])
  })
test("removing the step produces an executable unchanged frame", async () => {
  const bad = await verify(grammar.replace("   step(s)", ""))
  expect(bad.findings).toContainEqual(expect.objectContaining({ location: path + ":4", severity: "error", counterexample: expect.stringContaining("nested -> nested") }))
  expect(bad.proved.some((p) => p.subject === path + ":7")).toBe(false)
})
const mutual = `type X={name:string, pos:number}
function letter(x:X){return x.name[x.pos]}
function consume(x:X,key:string){if(letter(x)===key){x.pos++;return true}return false}
function a(x:X){return next(x)}
function b(x:X){
 let c=letter(x)
 while(c && c===" "){x.pos++;c=letter(x)}
 if(consume(x,"*")||consume(x,"^"))return a(x)
}
const next=b
export function run(name:string){return a({name,pos:0})}`
test("a private cursor can be followed through mutually recursive calls, short-circuiting and a loop", async () => {
  const result = await verify(mutual)
  for (const [n, expected] of [
    [4, "descends"],
    [7, "All continuing"],
    [8, "at least one"],
  ] as const)
    expect(result.proved.some((p) => p.subject === path + ":" + n && p.level === "smt-proved" && p.property.includes(expected))).toBe(true)
  expect(result.findings).toEqual([])
})
test("a stale character guard must be re-established after the index changes", async () => {
  const stale = await verify(mutual.replace("x.pos++;c=letter(x)", "x.pos++"))
  expect(stale.proved.some((p) => p.property.includes("private pos"))).toBe(false)
})
for (const [name, source, skip] of [
  ["decrease", grammar.replace("s.index++", "s.index--"), false],
  ["fraction", grammar.replace("s.index++", "s.index += 0.25"), false],
  ["conditional", grammar.replace("step(s)", "if (random()) step(s)"), false],
  ["external mutation", grammar.replace("step(s)", "step(s); mutate(s)"), false],
  ["alias reset", grammar.replace("step(s)", "step(s); const other=s;other.index=0"), false],
  ["leak before entry", grammar.replace("return nested(p)", "mutate(p); return nested(p)"), false],
  ["optional call", grammar.replace("step(s)", "skip?.(step(s))"), false],
  ["exported under another name", grammar + "\nexport { nested as publicParser }", false],
  ["shorthand mutation", grammar.replace("step(s)", "step(s); ({s}).s.index=0"), false],
  ["disabled solver", grammar, true],
] as const)
  test(name + " cannot justify a cursor ranking", async () => {
    const result = await verify(source, skip)
    expect(result.proved.some((p) => p.subject === path + ":7")).toBe(false)
    expect(result.findings.some((f) => f.location === path + ":4") || result.trustBoundary.some((b) => b.surface.includes(path + ":4"))).toBe(true)
  })
