import { mapAsync } from "../src/lang/ts/async"
import { expect, it } from "bun:test"
import * as ts from "../src/lang/ts"
import { lowerTsModule, resolveCrossModuleUnit, verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"
import { verifyFloatBatches } from "../src/verify/ts-dafny/guarded-integers"
import { rootId } from "../src/verify/ts-dafny/native-batch"
import { createOrderCompiler } from "../src/verify/ts-dafny/order-module"

const filePath = "source.ts"
const source = String.raw`import {read as fromLibrary} from "./other"
export function read(value:number):number {
  //@ ensures Object.is(\result,value)
  return value
}
export function useLibrary(value:number):number {
  //@ ensures Object.is(\result,value)
  return fromLibrary(value)
}`
const declaration = String.raw`export function read(value:number):number {
  //@ ensures Object.is(\result,value)
  return value
}`
const mutation = declaration.replace("return value", "return -value")
const options = (lib: string) => ({ ts, filePath, backend: "native" as const, files: new Map([["other.ts", lib]]) })

it("does not attribute a local declaration's proof to an aliased import with the same name", async () => {
  const safe = await verifyTsModuleWithBayleaf(source, options(declaration))
  expect(safe.status, JSON.stringify(safe.findings)).toBe("verified")
  expect(safe.verifiedFunctions).toEqual(["read", "useLibrary"])
  expect(safe.receipt).toMatchObject({ engine: "smt", status: "verified" })
  const bad = await verifyTsModuleWithBayleaf(source, options(mutation))
  expect(bad.status, bad.reason).toBe("sat")
  expect(bad.verifiedFunctions).toEqual(["read"])
  expect(bad.receipt).toBeUndefined()
  expect(bad.findings[0]).toMatchObject({ level: "smt-proved", ruleId: "ts/contract-violation", filePath, functionName: "useLibrary", line: 6 })
  expect(bad.counterexamples[0]).toMatchObject({ functionName: "useLibrary", confirmedObligation: true, replayed: true })
  expect(bad.trustBoundary).toContainEqual(expect.objectContaining({ kind: "float-semantics", name: "read", filePath: "other.ts" }))
  const replay = (value: number) => Object.is(-value, value)
  expect(replay(0)).toBe(false)
})

it("checks a successful dependency closure independently of a same-named failed root", async () => {
  const opts = options(mutation)
  const unit = await resolveCrossModuleUnit({ ts, entryPath: filePath, entryCode: source, files: opts.files })
  const mod = await lowerTsModule(ts, unit.entry, unit.dependencies, unit.bindings)
  const roots = mod.functions.filter((fn) => fn.name === "read")
  expect(roots.map((fn) => fn.filePath)).toEqual([filePath, "other.ts"])
  const compiler = createOrderCompiler(mod, true)
  const compiled = await mapAsync(roots, async (root) => (await compiler.lower(root))!)
  const results = await verifyFloatBatches(mod, compiler.compiledModule(), compiled, opts)
  expect(results.map((item) => item.status)).toEqual(["verified", "sat"])
  const [good, bad] = results
  expect(good?.verifiedRootIds).toEqual([rootId(roots[0]!)])
  expect(good?.members.some((m) => m.name === "SP_Source_Order.read" && m.outcome === "Correct")).toBe(true)
  expect(good?.receipt?.engine).toBe("bayleaf")
  expect(good?.dfySource).not.toContain(roots[1]!.dafnyName)
  expect(bad?.verifiedRootIds).toEqual([])
  expect(bad?.findings[0]).toMatchObject({ filePath: "other.ts", functionName: "read", line: 1, level: "smt-proved" })
  expect(bad?.counterexamples[0]).toMatchObject({ bindings: "value = 0, result = -0", replayed: true, confirmedObligation: true })
  expect(bad?.receipt).toBeUndefined()
})
