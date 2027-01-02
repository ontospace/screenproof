import { describe, expect, it } from "bun:test"
import { loadTypeScript } from "../src/verify/ast-utils"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"

const ts = (await loadTypeScript())!
const verify = async (code: string, files?: ReadonlyMap<string, string>) =>
  verifyTsModuleWithBayleaf(code, {
    ts,
    filePath: "src/main.ts",
    ...(files ? { files } : { resolveImports: false }),
    timeoutMs: 15_000,
    backend: "native",
  })

describe("contextual records", () => {
  it("uses the helper parameter's record type for each argument across imports", async () => {
    const dependency = String.raw`
      export interface State { active: boolean; paused: boolean }
      export interface Change { enabled?: boolean | null }
      export function apply(state: State, change: Change): State {
        return { active: change.enabled ?? state.active, paused: state.paused }
      }
    `
    const files = new Map([["src/change.ts", dependency]])
    const program = String.raw`
      import { apply, type State as RemoteState } from "./change"
      interface State { enable: boolean }
      export function applyChoice(input: State, state: RemoteState): RemoteState {
        //@ ensures \result.active === input.enable && \result.paused === state.paused
        return apply(state, { enabled: input.enable })
      }
    `
    const result = await verify(program, files)
    expect(result.status).toBe("verified")
    expect(result.verifiedFunctions).toEqual(["applyChoice"])
    expect(result.receipt?.engine).toBe("bayleaf")
    expect(result.dfySource).toMatch(/Change\(Some\(input\.enable\)/)
    const unsafe = await verify(program.replace("enabled: input.enable", "enabled: !input.enable"), files)
    expect(unsafe.status).toBe("sat")
    expect(unsafe.verifiedFunctions).toEqual([])
    expect(unsafe.counterexamples).toContainEqual(expect.objectContaining({ functionName: "applyChoice" }))
  }, 45_000)

  it("checks finite array elements at a record field of the matching carrier", async () => {
    const program = String.raw`
      type Action = "map" | "dismiss"
      interface View { actions: Action[] }
      function choices(open: boolean): View {
        //@ verify
        return { actions: [open ? "map" : "dismiss"] }
      }
    `
    const result = await verify(program)
    expect(result.status).toBe("verified")
    expect(result.verifiedFunctions).toEqual(["choices"])
    expect(result.receipt?.engine).toBe("bayleaf")
    expect(result.dfySource).toContain('View([(if open then "map" else "dismiss")])')
    const unsafe = await verify(program.replace('open ? "map" : "dismiss"', 'open ? "map" : "trapped"'))
    expect(unsafe.status).toBe("sat")
    expect(unsafe.verifiedFunctions).toEqual([])
    expect(unsafe.counterexamples).toContainEqual(expect.objectContaining({ functionName: "choices" }))
  }, 45_000)

  it("checks the defined UTF-16 numeric projection when storing a code unit", async () => {
    const program = String.raw`
      interface Unit { value: number }
      function first(text: string): Unit {
        //@ requires text === "xy"
        //@ ensures \result.value === 120
        return { value: text.charCodeAt(0) }
      }
    `
    const result = await verify(program)
    expect(result.status).toBe("verified")
    expect(result.verifiedFunctions).toEqual(["first"])
    expect(result.receipt?.engine).toBe("bayleaf")
    expect(result.dfySource).toContain("SpUtf16Exact(SpUtf16CharCodeAt(text, 0))")
    const unsafe = await verify(program.replace("text.charCodeAt(0)", "text.charCodeAt(1)"))
    expect(unsafe.status).toBe("sat")
    expect(unsafe.verifiedFunctions).toEqual([])
  }, 45_000)

  it("retains the literal domain and lexical member binding of an imported string enum", async () => {
    const files = new Map([
      ["src/local.ts", 'export enum Panel { Main = "home", Child = "child" }'],
      ["src/other.ts", 'export enum Panel { Main = "other" }'],
    ])
    const program = String.raw`
      import { Panel as Sheet } from "./local"
      import { Panel as OtherSheet } from "./other"
      //@ declare-type Sheet = string
      //@ declare-type OtherSheet = string
      export function isHome(current: Sheet): boolean {
        //@ ensures \result <==> current === Sheet.Main
        return current === Sheet.Main
      }
      export function localBinding(input: { Main: string }): boolean {
        //@ ensures \result <==> input.Main === "other"
        const Sheet = input
        return Sheet.Main === "other"
      }
    `
    const result = await verify(program, files)
    expect(result.status).toBe("verified")
    expect(result.verifiedFunctions).toEqual(["isHome", "localBinding"])
    expect(result.receipt?.engine).toBe("bayleaf")
    expect(result.dfySource).toContain('requires ((current == "home") || (current == "child"))')
    const unsafe = await verify(program.replace("return current === Sheet.Main", "return current === OtherSheet.Main"), files)
    expect(unsafe.status).toBe("sat")
    expect(unsafe.verifiedFunctions).toEqual(["localBinding"])
    expect(unsafe.counterexamples).toContainEqual(expect.objectContaining({ functionName: "isHome" }))

    const conflict = await verify(program.replace("declare-type Sheet = string", 'declare-type Sheet = "other"'), files)
    expect(conflict.status).toBe("unknown")
    expect(conflict.findings).toContainEqual(expect.objectContaining({ severity: "error", message: expect.stringContaining('Declaration "Sheet = "other"" conflicts') }))

    const writable = await verify(program.replace("export function isHome", '(Sheet as unknown as { Main: string }).Main = "other"\nexport function isHome'), files)
    expect(writable.status).toBe("unknown")
    expect(writable.verifiedFunctions).toEqual(["localBinding"])
    expect(writable.trustBoundary).toContainEqual(expect.objectContaining({ reason: "The enum object can escape or have a member changed." }))
    expect(writable.receipt).toBeUndefined()
  }, 45_000)
})

describe("record property presence", () => {
  it("applies an optional spread in source order even when its own value is undefined", async () => {
    const program = String.raw`
      type Patch = { label?: string | undefined }
      export function overwritten(patch: Patch, fallback: string): boolean {
        //@ ensures \result <==> Object.hasOwn(patch, "label") && patch.label === undefined
        const merged = { label: fallback, ...patch }
        return merged.label === undefined
      }
    `
    const result = await verify(program)
    expect(result.status).toBe("verified")
    expect(result.verifiedFunctions).toEqual(["overwritten"])
    expect(result.receipt?.engine).toBe("bayleaf")
    expect(result.dfySource).toMatch(/!\(patch\.spOwn_label_?\).*patch\.label_?\.None\?/)
    expect(result.dfySource).toMatch(/if spProp_\d+ then spProp_\d+ else Some\(spProp_\d+\)/)

    const unsafe = await verify(program.replace("label: fallback, ...patch", "...patch, label: fallback"))
    expect(unsafe.status).toBe("sat")
    expect(unsafe.verifiedFunctions).toEqual([])
    expect(unsafe.counterexamples).toContainEqual(expect.objectContaining({ functionName: "overwritten", bindings: expect.stringContaining('"label": undefined') }))
  }, 45_000)

  it("keeps copies distinct from an alias that gains an own undefined property", async () => {
    const program = String.raw`
      interface Patch { label?: string | undefined }
      function apply(patch: Patch): boolean {
        //@ requires !Object.hasOwn(patch, "label")
        //@ ensures \result && Object.hasOwn(patch, "label") && patch.label === undefined
        const alias = patch
        const earlier = { ...alias }
        alias.label = undefined
        const later = { ...patch }
        return !Object.hasOwn(earlier, "label") && Object.hasOwn(later, "label")
      }
    `
    const result = await verify(program)
    expect(result.status).toBe("verified")
    expect(result.verifiedFunctions).toEqual(["apply"])
    expect(result.receipt?.engine).toBe("bayleaf")
    expect(result.dfySource).toMatch(/spOwn_label_? := true/)

    const unsafe = await verify(program.replace("const earlier = { ...alias }", "const earlier = alias"))
    expect(unsafe.status).toBe("sat")
    expect(unsafe.verifiedFunctions).toEqual([])
    expect(unsafe.counterexamples).toContainEqual(expect.objectContaining({ functionName: "apply", bindings: expect.stringContaining("patch = {}") }))
  }, 45_000)

  it("does not infer absence for a key hidden by a structural type", async () => {
    const program = String.raw`
      interface Narrow { checked: boolean }
      function overlay(patch: Narrow): boolean {
        //@ ensures \result
        const merged = { label: "fixed", ...patch }
        return merged.label === "fixed"
      }
      function independent(flag: boolean): boolean {
        //@ ensures \result === flag
        return flag
      }
    `
    const result = await verify(program)
    expect(result.status).toBe("unknown")
    expect(result.verifiedFunctions).toEqual(["independent"])
    expect(result.receipt).toBeUndefined()
    expect(result.trustBoundary).toContainEqual(expect.objectContaining({ reason: expect.stringContaining('undeclared property "label"') }))
  }, 45_000)
})
