import { describe, expect, test } from "bun:test"
import { loadTypeScript } from "../src/verify/ast-utils"
import { parseContractExpr } from "../src/verify/ts-dafny/contract-expr"
import { resolveCrossModuleUnit } from "../src/verify/ts-dafny/cross-module"
import { lowerTsModule } from "../src/verify/ts-dafny/lower-stmt"
import { dafnySafeName, escapeDafnyDollar } from "../src/verify/ts-dafny/lower-stmt-helpers"
import { toDafnyIdent } from "../src/verify/ts-dafny/lower-type-shapes"
import { createReferenceShapes } from "../src/verify/ts-dafny/reference-shapes"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny/verify"

describe("wave3 consumer contracts — Onto-New & Apparish lowering", () => {
  test("escapeDafnyDollar / dafnySafeName / toDafnyIdent are injective on $, _, and dollar_", () => {
    const inputs = ["$type", "_type", "dollar_type", "$_type", "dollardollar_type", "$dollar_type", "type"]
    const escaped = inputs.map(escapeDafnyDollar)
    expect(new Set(escaped).size).toBe(inputs.length)
    expect(new Set(inputs.map(dafnySafeName)).size).toBe(inputs.length)
    expect(new Set(inputs.map(toDafnyIdent)).size).toBe(inputs.length)
    expect(dafnySafeName("$type")).toBe("dollar_type")
    expect(dafnySafeName("_type")).toBe("_type")
    expect(dafnySafeName("foo_bar")).toBe("foo_bar")
    expect(dafnySafeName("dollar_type")).toBe("dollardollar_type")
  })

  test("parseContractExpr accepts $ and _ in quantifier type annotations", async () => {
    const expr = await parseContractExpr("forall x: $My_Type :: x == x", { usePrelude: () => {} })
    expect(expr.kind).toBe("quant")
    if (expr.kind === "quant") {
      expect(expr.vars[0]?.type).toEqual({ kind: "named", name: "$My_Type" })
    }
  })

  test("unread-annotations error upgrades orphan annotations to error severity and status", async () => {
    const bad = `
//@ option unread-annotations error
//@ ensures true
const unused = 1
//@ verify
//@ ensures \\result >= 0
export const ok = (x: number): number => (x >= 0 ? x : 0)
`
    const res = await verifyTsModuleWithBayleaf(bad, { filePath: "unread-err.ts" })
    expect(res.status).toBe("error")
    expect(res.findings.some((f) => f.ruleId === "ts/contract-unread-annotation" && f.severity === "error")).toBe(true)

    const warnOnly = `
//@ ensures true
const unused = 1
//@ verify
//@ ensures \\result >= 0
export const ok = (x: number): number => (x >= 0 ? x : 0)
`
    const warnRes = await verifyTsModuleWithBayleaf(warnOnly, { filePath: "unread-warn.ts" })
    expect(warnRes.findings.some((f) => f.ruleId === "ts/contract-unread-annotation" && f.severity === "warning")).toBe(true)
    expect(warnRes.status).not.toBe("error")
  })

  test("demand-driven import closure skips unreachable imports, keeps contract helpers, and keeps mutable-binding writers", async () => {
    const ts = (await loadTypeScript())!
    const files = new Map<string, string>([
      [
        "/app/entry.ts",
        `
import { heavy } from "./heavy"
import { specHelper } from "./spec-helper"
import { writerHelper } from "./writer"
let shared = 0
export const unverifiedSibling = () => heavy()
export const mutatingSibling = () => { shared = writerHelper() }
//@ verify
//@ ensures \\result >= specHelper(x)
export const pureRoot = (x: number): number => x + 1
//@ verify
//@ ensures \\result >= 0
export const readsShared = (): number => shared
`,
      ],
      ["/app/heavy.ts", `import { deep } from "./deep"; export const heavy = () => deep()`],
      ["/app/deep.ts", `export const deep = () => 1`],
      ["/app/spec-helper.ts", `export const specHelper = (x: number) => x`],
      ["/app/writer.ts", `export const writerHelper = () => 1`],
    ])
    const unit = await resolveCrossModuleUnit({ ts, entryPath: "/app/entry.ts", entryCode: files.get("/app/entry.ts")!, files, demandDriven: true })
    const deps = new Set<string>(unit.dependencies.map((d) => d.fileName))
    expect(deps.has("/app/spec-helper.ts")).toBe(true)
    expect(deps.has("/app/writer.ts")).toBe(true)
    expect(deps.has("/app/heavy.ts")).toBe(false)
    expect(deps.has("/app/deep.ts")).toBe(false)

    // Body-local `const` must NOT shadow a module import referenced inside `//@ requires`.
    const shadowFiles = new Map<string, string>([
      [
        "/app/entry.ts",
        `
import { LIMIT } from "./limit"
//@ verify
//@ requires LIMIT > 0
export const f = (x: number): number => {
  const LIMIT = x + 1
  return LIMIT
}
`,
      ],
      ["/app/limit.ts", `export const LIMIT = 10`],
    ])
    const shadowUnit = await resolveCrossModuleUnit({ ts, entryPath: "/app/entry.ts", entryCode: shadowFiles.get("/app/entry.ts")!, files: shadowFiles, demandDriven: true })
    expect(new Set<string>(shadowUnit.dependencies.map((d) => d.fileName)).has("/app/limit.ts")).toBe(true)
  })

  test("directly imported module //@ declare-type is inherited when no local declaration shadows it", async () => {
    const ts = (await loadTypeScript())!
    const files = new Map<string, string>([
      ["/app/dep.ts", `//@ declare-type Box { value: number }\nexport const tag = 1`],
      [
        "/app/main.ts",
        `import { tag } from "./dep"\n//@ verify\n//@ type b Box\n//@ ensures \\result === b.value + tag\nexport const read = (b: { value: number }): number => b.value + tag`,
      ],
    ])
    const unit = await resolveCrossModuleUnit({ ts, entryPath: "/app/main.ts", entryCode: files.get("/app/main.ts")!, files, demandDriven: true })
    const mod = await lowerTsModule(ts, unit.entry, unit.dependencies, unit.bindings)
    expect(mod.findings.filter((f) => f.message.includes("conflicts"))).toHaveLength(0)
    expect(mod.types.some((t) => t.name === "Box")).toBe(true)
  })

  test("pure exhaustive switch lowers to function usable inside ensures; non-exhaustive stays a method", async () => {
    const safe = `
type State = "a" | "b" | "c"
//@ verify
//@ ensures \\result === "x" || \\result === "y"
export const step = (s: State): "x" | "y" => {
  switch (s) {
    case "a":
    case "b":
      return "x"
    case "c":
      return "y"
  }
}
//@ verify
//@ ensures \\result ==> step(s) === "x"
export const isX = (s: State): boolean => s === "a" || s === "b"
`
    const res = await verifyTsModuleWithBayleaf(safe, { filePath: "pure-switch.ts" })
    expect(res.status).toBe("verified")
    expect(res.verifiedFunctions).toContain("step")
    expect(res.verifiedFunctions).toContain("isX")

    const ts = (await loadTypeScript())!
    const partial = `
type State = "a" | "b" | "c"
//@ verify
//@ ensures \\result === "x" || \\result === undefined
export const partialStep = (s: State): "x" | undefined => {
  switch (s) {
    case "a":
      return "x"
  }
}
`
    const unit = await resolveCrossModuleUnit({ ts, entryPath: "/app/partial.ts", entryCode: partial, files: new Map([["/app/partial.ts", partial]]) })
    const mod = await lowerTsModule(ts, unit.entry, unit.dependencies, unit.bindings)
    const fn = mod.functions.find((f) => f.name === "partialStep")!
    expect(fn.isMethod).toBe(true)
  })

  test("as const satisfies and imported as const spreads resolve to literal unions; unresolved field reads still fail closed", async () => {
    const files = new Map<string, string>([
      ["/app/base.ts", `export const BASE = ["alpha", "beta"] as const\nexport const ONE = "gamma" as const`],
      [
        "/app/main.ts",
        `import { BASE, ONE } from "./base"
export const EMPTY = [] as const satisfies readonly string[]
export const ALL = [...BASE, ONE, ...EMPTY] as const
export type Item = (typeof ALL)[number]
//@ verify
//@ ensures \\result === (x === "alpha")
export const isAlpha = (x: Item): boolean => x === "alpha"
`,
      ],
    ])
    const res = await verifyTsModuleWithBayleaf(files.get("/app/main.ts")!, { filePath: "/app/main.ts", files })
    expect(res.status).toBe("verified")
    expect(res.verifiedFunctions).toContain("isAlpha")

    const unresolved = `
import type { Missing } from "missing-pkg"
//@ verify
//@ ensures \\result === x.id
export const readMissing = (x: Missing): number => x.id
`
    const bad = await verifyTsModuleWithBayleaf(unresolved, { filePath: "/app/missing.ts", files: new Map([["/app/missing.ts", unresolved]]) })
    expect(bad.status).not.toBe("verified")
  })

  test("maybeUnmodeled trusts <T extends string | boolean> only, never <T extends number> or unconstrained <T>", () => {
    const shapes = createReferenceShapes(undefined, false, new Set(["S", "B"]))
    expect(shapes.maybeUnmodeled({ kind: "named", name: "S" })).toBe(false)
    expect(shapes.maybeUnmodeled({ kind: "named", name: "B" })).toBe(false)
    expect(shapes.maybeUnmodeled({ kind: "named", name: "N" })).toBe(true)
    expect(shapes.maybeUnmodeled({ kind: "named", name: "T" })).toBe(true)
  })

  test("incompatible //@ type annotation against Date | null vs string | null stays rejected", async () => {
    const code = `
interface Standing { enrolledAt: Date | null }
//@ declare-type StandingView { enrolledAt: string | null }
//@ verify
//@ type s StandingView
//@ ensures \\result <==> s.enrolledAt !== null
export const active = (s: Standing): boolean => s.enrolledAt !== null
`
    const res = await verifyTsModuleWithBayleaf(code, { filePath: "/app/gate.ts" })
    expect(res.status).not.toBe("verified")
    expect(res.findings.some((f) => f.message.includes("conflicts with the TypeScript type"))).toBe(true)
  })
})
