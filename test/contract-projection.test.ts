import { parseSource } from "../src/lang/ts/client"
import { describe, expect, it } from "bun:test"
import { loadTypeScript } from "../src/verify/ast-utils"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"
import { lowerConstants } from "../src/verify/ts-dafny/module-constants"

const verify = async (code: string) => verifyTsModuleWithBayleaf(code, { filePath: "projection.ts", resolveImports: false, timeoutMs: 15000 })

describe("source and contract projections", () => {
  it("uses runtime primitive values and closed bindings for module constants", async () => {
    const code = String.raw`
      const HOURS = 72 as const
      const MS = 60 * 60 * 1000
      const WINDOW = HOURS * MS
      const LABEL = "trial " + HOURS
      const ROUND = 9007199254740992 + 1 - 9007199254740992
      let changing = 2
      const OPEN = changing + 3
      const EFFECT = run()
      function windowSize(): number {
        //@ ensures \result == 259200000
        return WINDOW
      }
      function label(): string {
        //@ ensures \result == "trial 72"
        return LABEL
      }
    `
    const ts = (await loadTypeScript())!
    const values = await lowerConstants(ts, await parseSource("projection.ts", code))
    expect(values.map((v) => v.name)).toEqual(["HOURS", "MS", "WINDOW", "LABEL", "ROUND"])
    expect(values.at(-1)?.value).toEqual({ kind: "int", value: 0 })
    const good = await verify(code)
    expect(good.verifiedCount).toBe(2)
    expect(good.status).toBe("verified")
    expect((await verify(code.replace("72 as const", "73 as const"))).status).toBe("sat")
  })

  it("distinguishes a record's value and length fields from option and array operations", async () => {
    const code = String.raw`
      interface Row { value: boolean; length: boolean }
      function read(r: Row | null): boolean {
        //@ ensures r == null ==> !\result
        //@ ensures r != null ==> (\result == (r.value && r.length))
        if (r === null) return false
        return r.value && r.length
      }
    `
    const good = await verify(code)
    expect(good.dfySource).toContain("r.value.value")
    expect(good.dfySource).toContain("r.value.length")
    expect(good.status).toBe("verified")
    const bad = await verify(code.replace("return r.value &&", "return !r.value &&"))
    expect(bad.members.some((m) => m.outcome === "Errors")).toBe(true)
  })

  it("proves the constructor check on the result of a nullable state transition", async () => {
    const code = String.raw`
      type View = {kind: "empty"} | {kind:"busy", fresh:boolean}
      function transition(show: boolean): View | null {
        //@ ensures show ==> (\result != null && \result.kind === "busy" && \result.fresh)
        //@ ensures !show ==> \result === null
        if (!show) return null
        return { kind:"busy", fresh:true }
      }
    `
    const good = await verify(code)
    expect(good.dfySource).toContain("result.value.View_Busy?")
    expect(good.status).toBe("verified")
    expect((await verify(code.replace("fresh:true", "fresh:false"))).members.some((m) => m.outcome === "Errors")).toBe(true)
  })

  it("does not silently assume the user guarded a null access", async () => {
    const code = String.raw`
      interface Entry { ok: boolean }
      function read(entry: Entry | null): boolean {
        //@ ensures \result == entry.ok
        return entry !== null && entry.ok
      }
    `
    const result = await verify(code)
    expect(result.status).not.toBe("verified")
    expect(result.members.some((m) => m.kind === "well-formedness" && m.outcome === "Errors")).toBe(true)
  })
})
