import { parseSource } from "../src/lang/ts/client"
import { expect, it } from "bun:test"
import { loadTypeScript } from "../src/verify/ast-utils"
import { createVcCache } from "../src/verify/cache"
import { lowerTsModule, verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"
import { verifyNativeBatches } from "../src/verify/ts-dafny/native-batch"
import { createOrderCompiler } from "../src/verify/ts-dafny/order-module"

const ts = (await loadTypeScript())!
const opts = { ts, filePath: "cursor.ts", resolveImports: false, backend: "native" as const, cache: createVcCache() }
const run = async (source: string) => verifyTsModuleWithBayleaf(source, opts)
const signed = async (source: string) => {
  const mod = await lowerTsModule(ts, await parseSource(opts.filePath, source))
  const compiler = createOrderCompiler(mod, false, false, true)
  const fn = await compiler.lower(mod.functions[0]!)
  expect(fn).toBeDefined()
  const [proof] = await verifyNativeBatches(compiler.compiledModule(), [fn!], opts)
  return proof!
}

const cursor = String.raw`
type Cursor = { pos:number; high:number; labels:Map<number,string> }
export function record(s:Cursor,k:number,v:string): Cursor {
  //@ ensures Object.is(\result.pos,s.pos)
  //@ ensures Object.is(\result.high,Math.max(s.high,s.pos))
  //@ ensures !Number.isNaN(s.high) && !Number.isNaN(s.pos) ==> \result.high >= s.high && \result.high >= s.pos
  //@ ensures \result.labels.get(k) === v
  //@ ensures k===0 ==> \result.labels.get(-k) === v
  let next: Cursor = {...s, high:Math.max(s.high,s.pos)}
  next.labels.set(k,v)
  return next
}`

it("proves signed numeric payloads while coalescing both zero keys in a mutable Map", async () => {
  const result = await run(cursor)
  expect(result.status, JSON.stringify(result.findings)).toBe("verified")
  expect(result.verifiedFunctions).toEqual(["record"])
  expect(result.receipt).toMatchObject({ status: "verified", engine: "bayleaf", ruleId: "ts-dafny/contract" })
  expect(result.dfySource).toContain("SpZeroRank(k)")
  expect(result.dfySource).toMatch(/ensures \(result\.pos == spRef_\d+\.pos\)/)
  expect(result.members).toContainEqual(expect.objectContaining({ name: "SP_Cursor_Order.record", kind: "correctness", outcome: "Correct" }))
})

it("refutes a changed maximum and replays the original postcondition", async () => {
  const wrong = await run(cursor.replace("high:Math.max(s.high,s.pos)", "high:s.pos"))
  expect(wrong.status, JSON.stringify(wrong.findings)).toBe("sat")
  expect(wrong.receipt).toBeUndefined()
  expect(wrong.findings).toContainEqual(expect.objectContaining({ ruleId: "ts/contract-violation", functionName: "record", filePath: opts.filePath, level: "property-checked" }))
  expect(wrong.counterexamples).toContainEqual(expect.objectContaining({ functionName: "record", replayed: true, confirmedObligation: true }))
  const replay = (high: number, pos: number) => Object.is(pos, Math.max(high, pos))
  expect(replay(NaN, 0)).toBe(false)
  expect(replay(0, -0)).toBe(false)
})

const distinct = String.raw`export function equal(x:number,y:number):boolean {
  //@ ensures \result <==> x === y || Number.isNaN(x) && Number.isNaN(y)
  return Object.is(x,y) || x === 0 && y === 0
}`

it("distinguishes SameValue and strict equality on zero and NaN in the rank VCs", async () => {
  const good = await signed(distinct)
  expect(good.status, JSON.stringify(good.findings)).toBe("verified")
  expect(good.verifiedFunctions).toEqual(["equal"])
  expect(good.receipt?.engine).toBe("bayleaf")
  expect(good.dfySource).toContain("SpZeroRank(x)")
  const bad = await run(distinct.replace(" || x === 0 && y === 0", ""))
  expect(bad.status, JSON.stringify(bad.findings)).toBe("sat")
  expect(bad.counterexamples[0]).toMatchObject({ functionName: "equal", confirmedObligation: true, replayed: true })
  expect(bad.counterexamples[0]?.bindings).toContain("-0")
  expect(Object.is(0, -0)).toBe(false)
  const strictEqual = (a: number, b: number) => a === b
  expect(strictEqual(0, -0)).toBe(true)
})

const advance = String.raw`
type Cell = { code:string }
type State = { ok:boolean; pos:number; seen:Map<number,string> }
function readable(rows:Cell[],i:number):boolean {
  return Number.isSafeInteger(i) && i>=0 && i<rows.length && rows[i]!==undefined
}
export function advance(rows:Cell[],s:State):State {
  //@ requires 0 <= s.pos && s.pos <= rows.length
  //@ ensures \result.ok ==> \result.pos == s.pos + 1
  //@ ensures !\result.ok ==> Object.is(\result.pos,s.pos)
  //@ ensures \result.pos <= rows.length
  //@ ensures \result.ok ==> readable(rows,s.pos)
  if (readable(rows,s.pos)) {
    let next:State = {...s,ok:true,pos:s.pos+1}
    next.seen.set(s.pos,"read")
    return next
  }
  return {...s,ok:false}
}`
it("checks the cursor conversion only on the branch that consumes a present element", async () => {
  const good = await run(advance)
  expect(good.status, JSON.stringify(good.findings)).toBe("verified")
  expect(good.verifiedFunctions).toEqual(["advance"])
  expect(good.receipt).toMatchObject({ status: "verified", engine: "bayleaf" })
  expect(good.dfySource).toContain("seq<Option<Cell>>")
  expect(good.dfySource).toMatch(/ensures \(spRef_\d+ == rows\)/)
  expect(good.dfySource).toMatch(/ensures \(result\.ok ==>[^\n]*SpExactNumber\(\(SpBigIntOfRank/)
  expect(good.dfySource).toMatch(/ensures \(result\.ok ==>[^\n]*JsMod/)
})
it("replays a position increment on the absent-element path", async () => {
  const broken = await run(advance.replace("return {...s,ok:false}", "return {...s,ok:false,pos:s.pos+1}"))
  expect(broken.status, JSON.stringify(broken.findings)).toBe("sat")
  expect(broken.verifiedFunctions).toEqual([])
  expect(broken.receipt).toBeUndefined()
  expect(broken.findings[0]).toMatchObject({ ruleId: "ts/contract-violation", filePath: opts.filePath, functionName: "advance", level: "smt-proved" })
  expect(broken.counterexamples[0]).toMatchObject({ functionName: "advance", replayed: true, confirmedObligation: true })
  expect(broken.counterexamples[0]?.bindings).toMatch(/rows = (?:\[\]|Object\.assign\(new Array\(1\), \{\}\)), s\.pos = -?0,/)
  const hole = Array<{ code: string }>(1)
  expect(hole[0]).toBeUndefined()
  expect(Object.is(0 + 1, 0)).toBe(false)
})
