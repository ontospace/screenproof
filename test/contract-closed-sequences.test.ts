import { parseSource } from "../src/lang/ts/client"
import { describe, expect, it } from "bun:test"
import { loadTypeScript } from "../src/verify/ast-utils"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"
import { lowerTsModule } from "../src/verify/ts-dafny/lower-stmt"

const verify = async (code: string) => verifyTsModuleWithBayleaf(code, { filePath: "sequences.ts", resolveImports: false, timeoutMs: 15000 })
const constant = 'const first = "up"; const directions = [first,"down"] as const;'

describe("closed sequence frames", () => {
  it("uses one binding in contract member reads, loop invariants, and method receivers", async () => {
    const code =
      constant +
      String.raw`
    export function contains(s:string):boolean{
      //@ ensures \result === (s === directions[0] || s === directions[1])
      return directions.includes(s as "up"|"down")
    }
    export function size():number{
      //@ ensures \result === directions.length && \result === 2
      let k=0
      while(k<directions.length){
        //@ invariant 0<=k && k<=directions.length
        k++
      }
      return k
    }
    export function shadow(directions:string):string {
      //@ ensures \result === directions
      return directions
    }`
    const good = await verify(code)
    expect(good.status, good.reason).toBe("verified")
    expect(good.verifiedCount).toBe(3)
    const bad = await verify(code.replace("=== 2", "=== 3"))
    expect(bad.status, bad.reason).toBe("sat")
    expect(bad.counterexamples.some((c) => c.functionName === "size" && c.replayed)).toBeTrue()
  }, 45000)

  it("does not treat aliases, mutation, exports or dynamic method calls as read-only frames", async () => {
    const ts = await loadTypeScript()
    if (!ts) throw new Error("TypeScript is required to check binding frames")
    const arrays = async (src: string) => {
      const sf = await parseSource("frames.ts", src + "\nexport {}")
      return (await lowerTsModule(ts, sf)).consts.filter((c) => c.type.kind === "seq")
    }
    const base = 'const items=["a","b"];'
    expect(await arrays(base + 'function f(items:string[]){items[0]="x"}')).toHaveLength(1)
    for (const use of [
      'items[1]="c"',
      "items.length=0",
      "delete (items as string[])[0]",
      "++items[1]",
      '[items[1]]=["x"]',
      'items.push("d")',
      "const xs=items",
      "const ref={items}",
      "returnIt(items)",
      "export {items as list}",
      'const op="reverse"; items[op]()',
      'eval("items.reverse()")',
      'for(items[1] of ["z"]){}',
    ])
      expect(await arrays(base + use), use).toHaveLength(0)
    expect(await arrays("export " + base)).toHaveLength(0)
    expect(await arrays("const list=[1,,3]")).toHaveLength(0)
  }, 20000)
})

describe("JavaScript UTF-16 relational order", () => {
  it("orders by the first different unit, then by prefix, and handles a missing unit", async () => {
    const code = String.raw`
      export function example():boolean{
        //@ ensures \result
        return "a" < "b" && "ab" < "abc" && "a4" > "a2" && "😀" < "\ue000" && "x" >= "x"
      }
      export function isDigit(s:string):boolean{
        //@ ensures s.length === 0 ==> !\result
        //@ ensures s === "4" ==> \result
        return s[0]! >= "0" && s[0]! <= "9"
      }`
    const good = await verify(code)
    expect(good.status, good.reason).toBe("verified")
    expect(good.verifiedCount).toBe(2)
    const bad = await verify(code.replace('"a" < "b"', '"a" >= "b"'))
    expect(bad.status, bad.reason).toBe("sat")
    expect(bad.counterexamples.some((c) => c.functionName === "example" && c.replayed)).toBeTrue()
  }, 45000)
})
