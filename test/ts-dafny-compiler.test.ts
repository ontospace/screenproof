import { describe, expect, it } from "bun:test"
import { readFileSync } from "node:fs"
import { join } from "node:path"
import { loadTypeScript } from "../src/verify/ast-utils"
import { findBayleafBinary } from "../src/verify/bayleaf"
import { createVcCache } from "../src/verify/cache"
import {
  checkContractMutations,
  emitTsModuleDafny,
  generateContractMutants,
  lowerTsModule,
  parseContractLines,
  verifyTsFilesWithBayleaf,
  verifyTsModuleWithBayleaf,
} from "../src/verify/ts-dafny"

const ROOT = join(import.meta.dir, "..")
const HAS_NATIVE_BAYLEAF = findBayleafBinary() !== undefined

describe("ts-dafny contract parser", () => {
  it("parses all //@ directives and @screenproof-* JSDoc tags", async () => {
    const ts = (await loadTypeScript())!
    const code = `
      //@ option rlimit 100000
      //@ backend bayleaf
      //@ declare-type Token
      //@ type n nat
      /**
       * @screenproof-requires n >= 0
       * @screenproof-ensures \\result >= n
       */
      export const bump = (n: number): number => {
        //@ decreases n
        //@ assert n >= 0
        return n + 1
      }
      //@ extern host-crypto
      export const hash = (x: string): string => x
      //@ skip
      export const ignored = (x: number): number => x
      //@ ghost var g: int := 0
    `
    const res = parseContractLines(ts, code, "sample.ts")
    const kinds = res.directives.map((d) => d.kind)
    expect(kinds).toContain("option")
    expect(kinds).toContain("backend")
    expect(kinds).toContain("declare-type")
    expect(kinds).toContain("type")
    expect(kinds).toContain("requires")
    expect(kinds).toContain("ensures")
    expect(kinds).toContain("decreases")
    expect(kinds).toContain("assert")
    expect(kinds).toContain("extern")
    expect(kinds).toContain("skip")
    expect(kinds).toContain("ghost")
    expect(res.findings.filter((f) => f.ruleId === "ts/contract-assume-forbidden")).toHaveLength(0)
  })

  it("flags //@ assume and @screenproof-assume as hard errors", async () => {
    const ts = (await loadTypeScript())!
    const code = `
      /** @screenproof-assume true */
      export const bad = (x: number): number => {
        //@ assume x > 0
        return x
      }
    `
    const res = parseContractLines(ts, code, "assume.ts")
    const assumeFindings = res.findings.filter((f) => f.ruleId === "ts/contract-assume-forbidden")
    expect(assumeFindings).toHaveLength(2)
    expect(assumeFindings.every((f) => f.severity === "error")).toBe(true)

    const verified = await verifyTsModuleWithBayleaf(code, { filePath: "assume.ts" })
    expect(verified.status).toBe("error")
  })

  it("flags unread/misplaced //@ annotations", async () => {
    const ts = (await loadTypeScript())!
    const code = `
      //@ ensures \\result > 0
      //@ unknown-directive foo
      export const value = 42
    `
    const sf = ts.createSourceFile("unread.ts", code, ts.ScriptTarget.ES2024, true, ts.ScriptKind.TS)
    const mod = lowerTsModule(ts, sf)
    const unread = mod.findings.filter((f) => f.ruleId === "ts/contract-unread-annotation")
    expect(unread.length).toBeGreaterThanOrEqual(2)
  })
})

describe("ts-dafny lowering and emission", () => {
  it("lowers interfaces, discriminated unions, collections, and Math/string helpers", async () => {
    const ts = (await loadTypeScript())!
    const code = `
      export interface Point { x: number; y?: number }
      export type Msg = { kind: "inc"; n: number } | { kind: "reset" }
      export const clampMin = (a: number, b: number, s: string, xs: readonly number[]): number => {
        //@ ensures \\result <= a && \\result <= b
        const m = Math.min(a, b)
        const _t = s.trim().toLowerCase()
        const _len = xs.slice(0, 2).length
        return m
      }
    `
    const sf = ts.createSourceFile("types.ts", code, ts.ScriptTarget.ES2024, true, ts.ScriptKind.TS)
    const mod = lowerTsModule(ts, sf)
    const emitted = emitTsModuleDafny(mod)
    expect(emitted.dfySource).toContain("datatype Point = Point(x: int, y: Option<int>)")
    expect(emitted.dfySource).toContain("datatype Msg = Msg_Inc(n: int) | Msg_Reset")
    expect(emitted.dfySource).toContain("MathMin(a, b)")
    expect(emitted.dfySource).toContain("StrTrim")
    expect(emitted.dfySource).toContain("StrToLower")
    expect(emitted.dfySource).toContain("SeqSlice")
  })

  it("lowers switch, for..of, destructuring, template literals, ??, ?., and try/catch", async () => {
    const ts = (await loadTypeScript())!
    const code = `
      interface Box { val?: number }
      export const demo = (xs: readonly number[], b: Box, code: number): number => {
        //@ ensures \\result >= 0
        const { val } = b
        let acc = val ?? 0
        for (const x of xs) {
          //@ invariant acc >= 0
          if (x > 0) acc += x
        }
        const _msg = \`acc=\${acc}\`
        switch (code) {
          case 1: return acc
          default: break
        }
        try {
          return acc >= 0 ? acc : 0
        } catch {
          return 0
        }
      }
    `
    const sf = ts.createSourceFile("stmts.ts", code, ts.ScriptTarget.ES2024, true, ts.ScriptKind.TS)
    const mod = lowerTsModule(ts, sf)
    const emitted = emitTsModuleDafny(mod)
    expect(emitted.dfySource).toContain(".Some?")
    expect(emitted.dfySource).toContain("while (")
    expect(emitted.dfySource).toContain("invariant (acc >= 0)")
  })

  it("extracts pure functions from mixed-IO files with explicit trust boundaries", async () => {
    const code = `
      export async function fetchUser(id: string): Promise<string> {
        const res = await fetch("/users/" + id)
        return res.text()
      }

      export const isPositive = (n: number): boolean => {
        //@ ensures \\result == (n > 0)
        return n > 0
      }
    `
    const res = await verifyTsModuleWithBayleaf(code, { filePath: "mixed.ts", timeoutMs: 15_000 })
    expect(res.trustBoundary.some((t) => t.name === "fetchUser" && t.kind === "mixed-io")).toBe(true)
    if (HAS_NATIVE_BAYLEAF) {
      expect(res.status).toBe("verified")
      expect(res.verifiedCount).toBeGreaterThanOrEqual(1)
    } else {
      expect(["verified", "unavailable", "unknown"]).toContain(res.status)
    }
  })

  it("resolves local cross-module imports using shared files map", async () => {
    const files = new Map<string, string>([
      ["types.ts", `export type Score = number\nexport interface Bounds { lo: number; hi: number }\n`],
      [
        "main.ts",
        `import type { Score, Bounds } from "./types"\nexport const inBounds = (s: Score, b: Bounds): boolean => {\n  //@ ensures \\result == (s >= b.lo && s <= b.hi)\n  return s >= b.lo && s <= b.hi\n}\n`,
      ],
    ])
    const res = await verifyTsModuleWithBayleaf(files.get("main.ts")!, { filePath: "main.ts", files, timeoutMs: 15_000 })
    expect(res.dfySource).toContain("datatype Bounds")
    if (HAS_NATIVE_BAYLEAF) expect(res.status).toBe("verified")
  })
})

describe("ts-dafny real Bayleaf verification", () => {
  it("verifies pure arithmetic, branching, JSDoc contracts, and caching", async () => {
    const cache = createVcCache()
    const code = `
      /**
       * @screenproof-requires lo <= hi
       * @screenproof-ensures lo <= \\result && \\result <= hi
       */
      export const clamp = (x: number, lo: number, hi: number): number => {
        if (x < lo) return lo
        if (x > hi) return hi
        return x
      }
    `
    const first = await verifyTsModuleWithBayleaf(code, { filePath: "clamp.ts", cache, seeds: [0], timeoutMs: 15_000 })
    if (HAS_NATIVE_BAYLEAF) {
      expect(first.status).toBe("verified")
      expect(first.receipt?.engine).toBe("bayleaf")
      const second = await verifyTsModuleWithBayleaf(code, { filePath: "clamp.ts", cache, seeds: [0], timeoutMs: 15_000 })
      expect(second.status).toBe("verified")
      expect(second.cached).toBe(true)
    }
  })

  it("refutes broken contracts with human-readable counterexamples", async () => {
    const buggy = `
      export const isPositive = (n: number): boolean => {
        //@ ensures \\result == (n > 0)
        return n >= 0
      }
    `
    const res = await verifyTsModuleWithBayleaf(buggy, { filePath: "buggy.ts", timeoutMs: 15_000 })
    if (HAS_NATIVE_BAYLEAF) {
      expect(res.status).toBe("sat")
      expect(res.failedCount).toBeGreaterThanOrEqual(1)
      expect(res.counterexample).toBeDefined()
      expect(res.counterexample!).not.toMatch(/DafnyDt!|poly!|\$Heap|\(define-fun/)
    }
  })

  it("verifies loop invariants and rejects vacuous contracts", async () => {
    const vacuous = `
      export const bad = (n: number): number => {
        //@ requires false
        //@ ensures \\result > 0
        return n
      }
    `
    const vRes = await verifyTsModuleWithBayleaf(vacuous, { filePath: "vac.ts" })
    expect(vRes.status).toBe("unknown")
    expect(vRes.reason).toMatch(/vacuous/i)

    const loopCode = `
      export const countPos = (items: readonly number[]): number => {
        //@ ensures 0 <= \\result && \\result <= items.length
        let count = 0
        for (let i = 0; i < items.length; i += 1) {
          //@ invariant 0 <= i && i <= items.length
          //@ invariant 0 <= count && count <= i
          if (items[i]! > 0) count = count + 1
        }
        return count
      }
    `
    const lRes = await verifyTsModuleWithBayleaf(loopCode, { filePath: "loop.ts", timeoutMs: 15_000 })
    if (HAS_NATIVE_BAYLEAF) expect(lRes.status).toBe("verified")
  })

  it("kills operator-flip mutations via Bayleaf", async () => {
    const ts = (await loadTypeScript())!
    const code = `
      export const isStrictlyPositive = (n: number): boolean => {
        //@ ensures \\result == (n > 0)
        return n > 0
      }
      export const bump = (n: number): number => {
        //@ requires n >= 0 && n <= 1000000
        //@ ensures \\result == n + 1
        return n + 1
      }
    `
    const mutants = generateContractMutants(ts, code, "mut.ts", 6)
    expect(mutants.length).toBeGreaterThanOrEqual(2)
    if (HAS_NATIVE_BAYLEAF) {
      const report = await checkContractMutations(code, { filePath: "mut.ts", maxMutants: 4, timeoutMs: 15_000 })
      expect(report.originalVerified).toBe(true)
      expect(report.killed).toBe(report.totalMutants)
      expect(report.survived).toBe(0)
    }
  })

  it("verifies multiple real LemmaScript-files.txt modules in batch", async () => {
    const paths = ["src/browser/geometry-rules.ts", "src/machine-rules.ts", "src/predicates.ts"]
    const files = paths.map((p) => ({ filePath: p, code: readFileSync(join(ROOT, p), "utf8") }))
    const results = await verifyTsFilesWithBayleaf(files, { timeoutMs: 20_000 })
    expect(results).toHaveLength(3)
    if (HAS_NATIVE_BAYLEAF) {
      for (const r of results) {
        if (r.status !== "verified") {
          console.error(`FAILED ${r.filePath}: status=${r.status} reason=${r.reason}\n${r.dfySource}`)
        }
        expect(r.status).toBe("verified")
      }
    }
  })
})
