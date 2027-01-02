import { parseSource } from "../src/lang/ts/client"
import { expect, it } from "bun:test"
import { loadTypeScript } from "../src/verify/ast-utils"
import { lowerTsModule, verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"
import { probeFloat64Contracts } from "../src/verify/ts-dafny/fp-probe"
import { checkDafnyVacuity } from "../src/verify/vacuity-dafny"

const ts = (await loadTypeScript())!
const verify = async (source: string) => verifyTsModuleWithBayleaf(source, { filePath: "src/indices.ts", ts, resolveImports: false, backend: "native", timeoutMs: 18_000 })

const probe = async (text: string) => {
  const module = await lowerTsModule(ts, await parseSource("position.ts", text))
  const [result] = await probeFloat64Contracts(
    module.functions.filter((f) => f.hasContracts),
    { module, timeoutMs: 10_000 }
  )
  return result
}
const read = (pre: string, expr: string, post: string, type = "number") =>
  "function read(text:string, k:number):" + type + " {\n//@ requires " + pre + "\n//@ ensures " + post + "\nreturn " + expr + "\n}"

it("checks initiation and preservation when the user supplies only a loop invariant", async () => {
  const source = String.raw`
  export function countdown(n:number):number {
    //@ requires Number.isSafeInteger(n) && n >= 0
    let i=n
    while(i>0) {
      //@ invariant 0 <= i && i <= n
      //@ decreases i
      i=i-1
    }
    return i
  }`
  const good = await verify(source)
  expect(good.status, good.reason).toBe("verified")
  expect(good.verifiedFunctions).toContain("countdown")
  const bad = await verify(source.replace("i=i-1", "i=i-2"))
  expect(bad.status, bad.reason).toBe("sat")
  expect(bad.counterexamples.some((c) => c.functionName === "countdown" && c.replayed)).toBeTrue()
  for (const body of ["/* /* abc */ invariant x >= 1 */", 'print "invariant x >= 1";', "while x>0 invariant true { x := x-1; }", "while x>0 invariant x>=0;"]) {
    expect(checkDafnyVacuity("method f(x:int) { " + body + " }").vacuous).toBeTrue()
  }
}, 60000)

it("replays a fractional offset through an actual loop and certifies the normalized loop for arbitrary strings", async () => {
  const source = String.raw`
    function skip(s:string, pos:number):number {
      //@ requires 0 <= pos && pos <= s.length
      let i = pos
      while (i > 0 && s.charCodeAt(i-1) === 32) {
        //@ invariant 0 <= i && i <= pos
        //@ decreases i
        i = i-1
      }
      return i
    }`
  const violation = await probe(source)
  expect(violation?.verdict, violation?.reason).toBe("refuted")
  expect(violation?.finding).toMatchObject({ functionName: "skip", level: "smt-proved", severity: "error" })
  expect(violation?.counterexample).toContain('s = " "')
  expect(violation?.counterexample).toContain("pos = 0.5")
  const safe = await verify(source.replace("let i = pos", "let i = Math.trunc(pos)"))
  expect(safe.status, safe.reason).toBe("verified")
  expect(safe.verifiedFunctions).toContain("skip")
}, 45000)

it("preserves UTF-16 code units, truncation, invalid positions, overlaps and lone surrogates", async () => {
  const cases = [
    read('text==="A" && k===0.9', "text.charCodeAt(k)", "\\result===65"),
    read("k < -1", "text.charCodeAt(k)", "Number.isNaN(\\result)"),
    read('text==="ABABA" && k===2.4', 'text.lastIndexOf("ABA", k)', "\\result===2"),
    read('text==="abc" && k===-1.2', "text.slice(k)", '\\result==="c"', "string"),
    read("k===65537.5", "String.fromCharCode(k)", "\\result.charCodeAt(0)===1", "string"),
    read('text==="\\ud800" && k===0', "text.charCodeAt(k)", "\\result===55296"),
    read('text==="😀" && k===0', "text.codePointAt(k)!", "\\result===128512"),
  ]
  for (const source of cases) {
    const proof = await probe(source)
    expect(proof?.verdict, source + " " + proof?.reason).toBe("proved")
    expect(proof?.queryDigest).toBeDefined()
  }
  const wrong = await probe(cases[0]!.replace("===65", "===66"))
  expect(wrong?.verdict).toBe("refuted")
  expect(wrong?.counterexample).toContain("result = 65")
}, 90000)

it("shares a code-unit length with slice without bounding a symbolic string", async () => {
  const clipped = await probe(read("k>text.length && text.length>0", "text.slice(0,k)", "\\result===text", "string"))
  expect(clipped?.verdict, clipped?.reason).toBe("proved")
  const invalid = await probe(read("k>=0 && k<text.length", "text.slice(0,k)", "\\result===text", "string"))
  expect(invalid?.verdict, invalid?.reason).toBe("refuted")
  const fractional = await probe(read("text.length===0 && k===-0.5", "k<text.length", "\\result", "boolean"))
  expect(fractional?.verdict, fractional?.reason).toBe("proved")
  const nan = await probe(read("Number.isNaN(k)", "k>=text.length || k<text.length || k===text.length", "!\\result", "boolean"))
  expect(nan?.verdict, nan?.reason).toBe("proved")
}, 50000)
