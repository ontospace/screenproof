import { describe, expect, it } from "bun:test"
import { loadTypeScript } from "../src/verify/ast-utils"
import { findBayleafBinary } from "../src/verify/bayleaf"
import { emitTsModuleDafny, lowerTsModule, verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"

const HAS_BAYLEAF = findBayleafBinary() !== undefined

describe("ts-dafny reachability tree-shaking and string indexing", () => {
  it("excludes unrelated unlowerable types from contracted helper verification", async () => {
    const code = `
      export interface Unrelated {
        sym: unique symbol
        meta: Record<string, unknown>
      }

      export interface AlsoUnused {
        nested: Unrelated
      }

      export const isPositive = (x: number): boolean => {
        //@ ensures \\result == (x > 0)
        return x > 0
      }
    `
    const res = await verifyTsModuleWithBayleaf(code, { filePath: "isolated-check.ts", resolveImports: false, timeoutMs: 15_000 })
    expect(res.dfySource).not.toContain("Unrelated")
    expect(res.dfySource).not.toContain("AlsoUnused")
    expect(res.dfySource).not.toContain("__UnresolvedType__")
    if (HAS_BAYLEAF) {
      expect(res.status).toBe("verified")
      expect(res.verifiedCount).toBe(1)
    }
  }, 20_000)

  it("keeps transitively referenced types and helpers while pruning unreachable siblings", async () => {
    const ts = (await loadTypeScript())!
    const code = `
      export interface Leaf { value: number }
      export interface Wrapper { leaf: Leaf }
      export interface Poison { sym: unique symbol; meta: Record<string, unknown> }
      export const unusedPoison = (p: Poison): unknown => p.meta

      const helper = (w: Wrapper): number => w.leaf.value

      export const readWrapped = (w: Wrapper): number => {
        //@ ensures \\result == w.leaf.value
        return helper(w)
      }
    `
    const sf = ts.createSourceFile("transitive.ts", code, ts.ScriptTarget.ES2024, true, ts.ScriptKind.TS)
    const mod = lowerTsModule(ts, sf)
    const emitted = emitTsModuleDafny(mod, { treeShake: true })
    expect(emitted.dfySource).toContain("datatype Leaf")
    expect(emitted.dfySource).toContain("datatype Wrapper")
    expect(emitted.dfySource).toContain("function helper")
    expect(emitted.dfySource).not.toContain("Poison")
    expect(emitted.dfySource).not.toContain("unusedPoison")

    const res = await verifyTsModuleWithBayleaf(code, { filePath: "transitive.ts", resolveImports: false, timeoutMs: 15_000 })
    if (HAS_BAYLEAF) {
      expect(res.status, res.reason).toBe("sat")
      expect(res.counterexamples[0]).toMatchObject({ replayed: true, bindings: expect.stringContaining("NaN") })
      const positive = await verifyTsModuleWithBayleaf(code.replace("== w.leaf.value", "== w.leaf.value || (Number.isNaN(w.leaf.value) && Number.isNaN(\\result))"), {
        filePath: "transitive.ts",
        resolveImports: false,
        timeoutMs: 15000,
      })
      expect(positive.status, positive.reason).toBe("verified")
      expect(positive.verifiedCount).toBe(1)
      expect(positive.dfySource).not.toContain("Poison")
    }
  }, 20_000)

  it("verifies a clean contracted helper alongside an uncontracted unlowerable sibling", async () => {
    const code = `
      export function brokenSibling(obj: { callback: () => void }): number {
        obj.callback()
        return { a: 1 } as unknown as number
      }

      export const clampNonNeg = (x: number): number => {
        //@ ensures \\result >= 0
        return x < 0 ? 0 : x
      }
    `
    const res = await verifyTsModuleWithBayleaf(code, { filePath: "sibling.ts", resolveImports: false, timeoutMs: 15_000 })
    expect(res.dfySource).not.toContain("brokenSibling")
    expect(res.dfySource).not.toContain("__Unlowerable__")
    if (HAS_BAYLEAF) {
      expect(res.status, res.reason).toBe("sat")
      expect(res.counterexamples[0]).toMatchObject({ replayed: true, bindings: expect.stringContaining("NaN") })
      const positive = await verifyTsModuleWithBayleaf(code.replace("x < 0 ? 0 : x", "x >= 0 ? x : 0"), { filePath: "sibling.ts", resolveImports: false, timeoutMs: 15000 })
      expect(positive.status, positive.reason).toBe("verified")
      expect(positive.verifiedCount).toBe(1)
      expect(positive.dfySource).not.toContain("brokenSibling")
    }
  }, 20_000)

  it("lowers string indexing and charAt comparisons against single-char literals cleanly", async () => {
    const indexCode = `
      export const startsWithBrace = (s: string): boolean => {
        //@ requires s.length > 0
        //@ ensures \\result == (s[0] == "{")
        return s[0] === "{"
      }

      export const isBraceAt = (s: string, i: number): boolean => {
        //@ requires 0 <= i && i < s.length
        //@ ensures \\result == (s[i] == "{")
        const ch = s[i]
        return ch === "{"
      }

      export const startsWithBraceCharAt = (s: string): boolean => {
        //@ ensures \\result == (s.charAt(0) == "{")
        return s.charAt(0) === "{"
      }
    `
    const res = await verifyTsModuleWithBayleaf(indexCode, { filePath: "str-index.ts", resolveImports: false, timeoutMs: 15_000 })
    expect(res.dfySource).toContain('SpUtf16StringEq(SpUtf16Index(s, 0), "{")')
    expect(res.dfySource).toContain("SpUtf16Index(s, SpUtf16OrderKey(i))")
    expect(res.dfySource).toContain("s[i..i + 1]")
    expect(res.dfySource).toContain("s.Some? && s.value == expected")
    expect(res.dfySource).toContain("StrCharAt(s, 0)")
    if (HAS_BAYLEAF) {
      expect(res.status).toBe("verified")
      expect(res.verifiedCount).toBeGreaterThanOrEqual(3)
      expect(res.failedCount).toBe(0)
    }
  }, 20_000)

  it("preserves full emission when treeShake is omitted and when no functions have contracts", async () => {
    const ts = (await loadTypeScript())!
    const code = `
      export interface Info { count: number }
      export const inc = (x: number): number => x + 1
    `
    const sf = ts.createSourceFile("nocontract.ts", code, ts.ScriptTarget.ES2024, true, ts.ScriptKind.TS)
    const mod = lowerTsModule(ts, sf)
    const emittedDefault = emitTsModuleDafny(mod)
    const emittedShaken = emitTsModuleDafny(mod, { treeShake: true })
    expect(emittedDefault.dfySource).toContain("datatype Info")
    expect(emittedDefault.dfySource).toContain("inc")
    expect(emittedShaken.dfySource).toContain("datatype Info")
    expect(emittedShaken.dfySource).toContain("inc")
  })
})
