import { describe, expect, it } from "bun:test"
import * as ts from "../src/lang/ts"
import { resolveCrossModuleUnit, verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"

const verify = async (entry: string, files: Record<string, string> = {}) =>
  verifyTsModuleWithBayleaf(entry, { ts, filePath: "src/main.ts", timeoutMs: 15_000, files: new Map(Object.entries(files)) })

describe("lexical identity in modular proofs", () => {
  it("follows checked calls through renamed re-exports, default and namespace imports", async () => {
    const result = await verify(
      String.raw`
      import positive, { neg as negative } from "./public.js"
      import * as model from "./model"
      //@ ensures \result == model.keep(x)
      export function run(x:boolean) { return negative(positive(x)) }
    `,
      {
        "src/public.ts": 'export { invert as default, invert as neg } from "./model.js"',
        "src/model.ts": String.raw`
        export const keep = (x:boolean) => x
        export function invert(flag:boolean) {
          //@ ensures \result == !flag
          return !flag
        }
        export function unrelated() {throw Error("unrelated")}
      `,
      }
    )
    expect(result.status).toBe("verified")
    expect(result.verifiedFunctions).toEqual(["run"])
    expect(result.dfySource).toContain("!(flag)")
    expect(result.dfySource).not.toContain("unrelated")
  })

  it("separates local definitions, helper names, aliases, exported constants and types", async () => {
    const result = await verify(
      String.raw`
      import { type Box as Left, read as left } from "./a.js"
      import * as right from "./b.js"
      const enabled = false
      function read(x:boolean) { return x }
      //@ ensures \result == (a.value && !b.active)
      export function run(a:Left, b:right.Box):boolean { return read(left(a)) && right.read(b) }
    `,
      {
        "src/a.ts": "export type Box={value:boolean};export const enabled=true; export function read(x:Box){return x.value && enabled}",
        "src/b.ts": "import {enabled as yes} from './a.js';export type Box={active:boolean};export function read(x:Box){return yes && !x.active}",
      }
    )
    expect(result.status).toBe("verified")
    expect(result.verifiedFunctions).toEqual(["run"])
    expect(result.dfySource).toContain("value: bool")
    expect(result.dfySource).toContain("active: bool")
  })

  it("resolves JSONC aliases and a cyclic re-export graph beyond four hops", async () => {
    const entry = String.raw`
      import { id } from "@helpers/public"
      //@ ensures \result == value
      export const ok = (value:boolean) => id(value)
    `
    const files: Record<string, string> = {
      "tsconfig.json": '{"extends":"./base.json", // paths can contain a slash and a star\n "compilerOptions": {"strict":true,}}',
      "base.json": '{"compilerOptions":{"paths":{"@helpers/*":["./lib/*"]}}}',
      "lib/public.ts": 'export {id} from "./0.js"',
      "lib/5.ts": 'export const id = (x:boolean)=>x;export * from "./public"',
    }
    for (let i = 0; i < 5; i++) files["lib/" + i + ".ts"] = 'export {id} from "./' + (i + 1) + '.js"'
    const unit = await resolveCrossModuleUnit({ ts, entryCode: entry, entryPath: "src/main.ts", files: new Map(Object.entries(files)) })
    expect(unit.dependencies).toHaveLength(7)
    expect(unit.unresolvedImports).toEqual([])
    expect((await verify(entry, files)).status).toBe("verified")
  })

  it("does not use a helper from another module or a shadowed implementation to prove a caller", async () => {
    const shadow = await verify(
      String.raw`
      import { flip } from "./other"
      //@ ensures \result == !x
      function use(x:boolean,flip:(arg:boolean)=>boolean) { return flip(x) }
      //@ ensures \result == !x
      function missing(x:boolean) { return notImported(x) }
    `,
      { "src/other.ts": "export function flip(x:boolean){return !x}; export function notImported(x:boolean){return !x}" }
    )
    expect(shadow.verifiedCount).toBe(0)
    expect(shadow.status).toBe("unknown")
    expect(shadow.receipt).toBeUndefined()
  })

  it("checks the helper implementation and preserves an independent proof if it fails", async () => {
    const result = await verify(
      String.raw`
      import {flip} from "./bad"
      //@ ensures \result == x
      export function caller(x:boolean){return flip(x)}
      //@ ensures \result == x
      export function sibling(x:boolean){return x}
    `,
      {
        "src/bad.ts": String.raw`
      //@ ensures \result == x
      export function flip(x:boolean){return !x}
    `,
      }
    )
    expect(result.verifiedFunctions).toEqual(["sibling"])
    expect(result.verifiedCount).toBe(1)
    expect(result.receipt).toBeUndefined()
    expect(result.dfySource).toContain("!(x)")
  })

  it("projects a structural Pick with nullable and optional fields at the call boundary", async () => {
    const entry = String.raw`
      interface Input { locale:string|null; timezone?:string|null; day:bigint }
      function only(x: Pick<Input,"locale"|"timezone">): boolean { return x.locale === "es" }
      //@ ensures \result == (x.locale == "es")
      export function f(x:Input):boolean { return only(x) }
    `
    const result = await verify(entry)
    expect(result.status).toBe("verified")
    expect(result.dfySource).toContain("spView")
    expect((await verify(entry.replace("===", "!=="))).verifiedCount).toBe(0)
  })

  it("keeps a numerical return value when TypeScript infers the return type", async () => {
    const result = await verify(String.raw`
      //@ ensures \result >= 0
      export function windowStart(count:number){return Math.floor(Math.max(0,count - 8)/4)*4}
    `)
    expect(result.status).toBe("sat")
    expect(result.reason).toContain("count = NaN")
    expect(result.reason).toContain("result = NaN")
    expect(result.reason).not.toContain("result = false")
  })
})
