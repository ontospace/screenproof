import { describe, expect, it } from "bun:test"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"

const filePath = "src/keyed-array.ts"
const check = async (code: string) => verifyTsModuleWithBayleaf(code, { filePath, resolveImports: false, backend: "native" })
const prove = async (code: string, name = "check") => {
  const proof = await check(code)
  expect(proof.status, proof.reason).toBe("verified")
  expect(proof.verifiedFunctions).toEqual([name])
  expect(proof.receipt).toMatchObject({ status: "verified", engine: "bayleaf" })
  expect(proof.receipt?.assertionCount).toBeGreaterThan(0)
  expect(proof.findings).toEqual([])
  return proof.dfySource
}
const failure = async (code: string, name = "check") => {
  const result = await check(code)
  expect(result.status, result.reason).toBe("sat")
  expect(result.receipt).toBeUndefined()
  expect(result.verifiedFunctions).toEqual([])
  expect(result.findings[0]).toMatchObject({ ruleId: "ts/contract-violation", functionName: name, filePath, severity: "error" })
  expect(result.counterexamples[0]).toMatchObject({ functionName: name, replayed: true, confirmedObligation: true })
  return result.counterexamples[0]?.bindings
}
const slots = (body: string) => String.raw`//@ requires xs.length===1 && xs[0]===undefined
//@ ensures \result
function check(xs:(string|undefined)[]):boolean { ${body} }`

describe("array own keys and values", () => {
  it("distinguishes an absent key from an own undefined in both directions", async () => {
    const model = await prove(slots("return xs.indexOf(undefined)===(Object.hasOwn(xs,0)?0:-1)"))
    expect(model).toContain("seq<Option<Option<string>>>")
    expect(model).toContain("SeqIndexOf(xs, Some(None))")
    expect(model).toContain("xs[0].Some?")
    expect(model).toContain("SpReadSlot(xs[0])")
    expect(await failure(slots("return xs.includes(undefined)===Object.hasOwn(xs,0)"))).toContain("new Array(1)")
    expect(await failure(slots("return xs.indexOf(undefined)===-1").replace("xs[0]===undefined", "xs[0]===undefined && Object.hasOwn(xs,0)"))).toBe(
      "xs = [undefined], result = false"
    )
    const holes = new Array<string | undefined>(1),
      owned = [undefined]
    expect([holes.includes(undefined), owned.includes(undefined)]).toEqual([true, true])
    expect([holes.indexOf(undefined), owned.indexOf(undefined)]).toEqual([-1, 0])
  }, 45000)

  it("retains the own bit through callbacks and aliases", async () => {
    await prove(slots("return xs.some(item=>item===undefined)===Object.hasOwn(xs,0)"))
    await prove(slots("return xs.filter(item=>item===undefined).length===(Object.hasOwn(xs,0)?1:0)"))
    expect(await failure(slots("return !xs.some(value=>value===undefined)"))).toContain("[undefined]")
    const alias = slots("const a=xs; xs[0]=undefined; return Object.hasOwn(a,0) && a.indexOf(undefined)===0")
    await prove(alias)
    expect(await failure(alias.replace("xs[0]=undefined;", ""))).toContain("new Array(1)")
  }, 45000)

  it("visits every key for find and findIndex and only own keys for flatMap", async () => {
    const find = slots("return xs.findIndex(value=>value===undefined)===0").replace("xs.length===1", "xs.length===1 && Object.hasOwn(xs,0)")
    expect(await prove(find)).toContain("OptionIsSome(SpReadSlot(")
    expect(await failure(find.replace("===0", "===-1"))).toContain("xs = [undefined]")
    const result = find.replace("xs.findIndex(value=>value===undefined)===0", "xs.find(value=>true)===undefined")
    expect(await prove(result)).toContain("then SpReadSlot(xs[spMatchedIndex")
    expect(await failure(result.replace("true)===undefined", "true)!==undefined"))).toContain("xs = [undefined]")
    const mixed = String.raw`//@ requires xs.length===2 && xs[0]===undefined && xs[1]===null && Object.hasOwn(xs,0)
//@ ensures \result
function check(xs:(string|null|undefined)[]):boolean {return xs.findIndex(x=>x===null)===1 && xs.find(x=>x===null)===null}`
    await prove(mixed)
    const mapped = slots("const result=xs.flatMap(item=>[item]); return Object.hasOwn(xs,0)===Object.hasOwn(result,0) && result.length===(Object.hasOwn(xs,0)?1:0)")
    await prove(mapped)
    expect(await failure(mapped.replace("===Object.hasOwn(result,0)", "!==Object.hasOwn(result,0)"))).toContain("result = false")
    for (const values of [new Array<string | undefined>(1), [undefined]]) {
      expect(values.findIndex((item) => item === undefined)).toBe(0)
      expect(values.flatMap((item) => [item]).length).toBe(Object.hasOwn(values, 0) ? 1 : 0)
    }
  }, 45000)

  it("preserves null and SameValueZero semantics including NaN", async () => {
    const present = String.raw`//@ requires xs.length===1 && xs[0]===null
//@ ensures \result
function check(xs:(string|null|undefined)[]):boolean {return xs.includes(null) && xs.indexOf(null)===0 && xs.lastIndexOf(undefined)===-1 && Object.hasOwn(xs,0)}`
    await prove(present)
    expect(await failure(present.replace("xs.includes(null)", "xs.includes(undefined)"))).toContain("[null]")
    const nan = String.raw`//@ requires xs.length===1 && Number.isNaN(xs[0])
//@ ensures \result
function check(xs:(number|undefined)[]):boolean { return xs.includes(NaN) && xs.indexOf(NaN)===-1 && Object.hasOwn(xs,0) }`
    await prove(nan)
    expect(await failure(nan.replace("===-1", "===0"))).toContain("[NaN]")
  }, 45000)

  it("creates own undefined values on spread and toReversed while slice and concat keep holes", async () => {
    const copy = slots(`const copy=[...xs]
      return Object.hasOwn(copy,0) && copy[0]===undefined && Object.hasOwn(xs.toReversed(),0) &&
        Object.hasOwn(xs.slice(),0)===Object.hasOwn(xs,0) && Object.hasOwn(xs.concat(),0)===Object.hasOwn(xs,0)`)
    expect(await prove(copy)).toContain("SeqCopy(SpWrapSlots(SpReadSlots(xs)))")
    const nominal = copy.replace("(string|undefined)[]", "string[]").replace("return ", "return !Object.hasOwn(xs,0) && ")
    expect(await prove(nominal)).toContain("SeqReverse(SpWrapSlots(SpReadSlots(xs)))")
    expect(await failure(nominal.replace("[...xs]", "xs.slice()"))).toContain("new Array(1)")
    const input = new Array<string>(1)
    expect([input, input.slice(), input.concat(), [...input], input.toReversed()].map((a) => Object.hasOwn(a, 0))).toEqual([false, false, false, true, true])
  }, 45000)

  it("retains holes before a push and replays a failing own-key assertion", async () => {
    const change = slots("xs.push(undefined); return !Object.hasOwn(xs,0) && Object.hasOwn(xs,1) && xs.indexOf(undefined)===1").replace("xs[0]===undefined", "!Object.hasOwn(xs,0)")
    await prove(change)
    expect(await failure(change.replace("!Object.hasOwn(xs,0) &&", "Object.hasOwn(xs,0) &&"))).toContain("new Array(1)")
    const array = new Array<string | undefined>(1)
    array.push(undefined)
    expect(Object.keys(array)).toEqual(["1"])
  }, 45000)

  it("checks nested aliases without equating a slot with its payload", async () => {
    const nested = String.raw`//@ requires lists.length===1
//@ ensures \result
function check(lists:(string|undefined)[][]):boolean {
 const x=lists[0]
 if(x===undefined || x.length!==1 || x[0]!==undefined) return true
 return x.includes(undefined) && (x.indexOf(undefined)===0)===Object.hasOwn(x,0)
}`
    expect(await prove(nested)).toContain("SeqIncludes(SpReadSlots(x.value), None)")
    expect(await failure(nested.replace("x.includes(undefined)", "!x.includes(undefined)"))).toContain("lists = [")
  }, 45000)

  it("checks own-key searches by reference, including absent and null array entries", async () => {
    const search = slots("return xs.includes(undefined) && xs.indexOf(undefined)===(Object.hasOwn(xs,0)?0:-1)").replace("string|undefined", "string[]|undefined")
    const model = await prove(search)
    expect(model).toContain("SeqIndexOf(seq(")
    expect(model).toContain("Some(-1)")
    expect(await failure(search.replace("0:-1", "0:0"))).toContain("new Array(1)")
    const nullable = search.replace("string[]|undefined", "string[]|null|undefined").replace("===undefined", "===null").replaceAll("(undefined)", "(null)")
    await prove(nullable)
    const found = search.replace("===undefined", "!==undefined").replaceAll("(undefined)", "(xs[0])")
    await prove(found)
    expect(await failure(found.replace("includes(xs[0])", "includes([])"))).toContain("xs = [[]]")
  }, 45000)

  it("keeps the nested identity when spread materializes missing keys", async () => {
    const copy = String.raw`//@ requires xs.length===1
//@ ensures \result
function check(xs:string[][]):boolean {
 const copy=[...xs]
 return Object.hasOwn(copy,0) && copy[0]===xs[0]
}`
    const model = await prove(copy)
    expect(model).toMatch(/SeqCopy\(spRef_\d+\.1\)/)
    expect(await failure(copy.replace("copy[0]===xs[0]", "copy[0]===[]"))).toContain("result = false")
    const write = String.raw`//@ requires xs.length===2
//@ ensures \result
function check(xs:string[][]):boolean {
 const copy=[...xs]
 const item=copy[0]
 if(!Object.hasOwn(copy,0)) return false
 if(item===undefined || item.length===0 || item!==copy[1]) return true
 item[0]="written"
 return xs[1]![0]==="written"
}`
    expect(await prove(write)).toContain("The mutated reference may alias another live view")
    expect(await failure(write.replace('item[0]="written"', 'item[0]="other"'))).toContain("xs[0]")
    const original = [""]
    const rows = [original, original]
    const shallow = [...rows]
    shallow[0]![0] = "written"
    expect(rows[1]![0]).toBe("written")
  }, 60000)

  it("joins holes, explicit null and nested arrays with all separators intact", async () => {
    const join = String.raw`//@ requires xs.length===3 && xs[0]==="a" && xs[1]===undefined && xs[2]==="b"
//@ ensures \result==="a--b"
function check(xs:(string|null|undefined)[]):string { return xs.join("-") }`
    expect(await prove(join)).toContain("StrJoinSlots(SpReadSlots(xs)")
    const nullable = join.replace("xs[1]===undefined", "xs[1]===null")
    await prove(nullable)
    expect(await failure(nullable.replace("a--b", "a-b"))).toContain('result = "a--b"')
    const nested = String.raw`//@ requires xs.length===2 && xs[0]===undefined && xs[1]!==undefined && xs[1].length===2 && xs[1][0]==="a" && xs[1][1]==="b"
//@ ensures \result === "-a,b"
function check(xs:string[][]):string {return xs.join("-")}`
    await prove(nested)
    expect(await failure(nested.replace('"-a,b"', '"a,b"'))).toContain('result = "-a,b"')
    const xs = new Array<string[]>(2)
    xs[1] = ["a", "b"]
    expect(xs.join("-")).toBe("-a,b")
  }, 45000)

  it("uses default versus explicit separator values for join and split", async () => {
    const pair = String.raw`//@ requires xs.length===2 && xs[0]==="a" && xs[1]==="b" && sep===undefined
//@ ensures \result==="a,b"
function check(xs:string[],sep?:string):string {return xs.join(sep)}`
    await prove(pair)
    const none = pair.replace("sep?:string", "sep:string|null").replace("sep===undefined", "sep===null").replace("a,b", "anullb")
    await prove(none)
    expect(await failure(none.replace("anullb", "a,b"))).toContain('result = "anullb"')
    const split = String.raw`//@ requires sep===undefined
//@ ensures \result
function check(s:string,sep?:string):boolean { const tokens=s.split(sep);return tokens.length===1 && tokens[0]===s }`
    await prove(split)
  }, 45000)
})
