import { mapAsync } from "../src/lang/ts/async"
import { parseSource } from "../src/lang/ts/client"
import { expect, it } from "bun:test"
import * as ts from "../src/lang/ts"
import { lowerTsModule, verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"
import { rootId, verifyNativeBatches } from "../src/verify/ts-dafny/native-batch"
import { createOrderCompiler } from "../src/verify/ts-dafny/order-module"
import { verifyScheduled } from "../src/verify/ts-dafny/proof-schedule"

const filePath = "src/segments.ts"
const opts = { ts, filePath, backend: "native" as const, resolveImports: false }
const source = String.raw`type S = { x:number, seen:Map<number,string> }
export function caller(s:S):S {
  //@ ensures Object.is(\result.x,s.x)
  return set(s)
}
export function independent(v:number):number {
  //@ ensures Object.is(\result,v)
  return v
}
export function set(s:S):S {
  //@ ensures Object.is(\result.x,s.x)
  //@ ensures \result.seen.get(s.x) === "used"
  let t:S={...s}
  t.seen.set(s.x,"used")
  return t
}`

const model = async () => {
  const mod = await lowerTsModule(ts, await parseSource(filePath, source))
  const compiler = createOrderCompiler(mod, false, false, true)
  const roots = await mapAsync(mod.functions, async (fn) => (await compiler.lower(fn))!)
  expect(roots.map((fn) => fn.name)).toEqual(["caller", "independent", "set"])
  expect(roots[0]!.expandedCalls).toContain(roots[2]!.dafnyName)
  return { mod: compiler.compiledModule(), roots }
}

it("certifies a forward dependency once and checks every expanded body at its actual arguments", async () => {
  const { mod, roots } = await model()
  const checks = await verifyScheduled(mod, roots, opts, verifyNativeBatches)
  expect(checks.map((b) => b.status)).toEqual(["verified", "verified"])
  expect(checks[0]!.verifiedRootIds).toContain(rootId(roots[2]!))
  expect(checks[1]!.verifiedRootIds).toEqual([rootId(roots[0]!)])
  expect(checks.every((batch) => batch.receipt?.engine === "bayleaf")).toBe(true)
  expect(checks[1]!.dfySource).toContain("spCallArg")
  expect(checks[1]!.dfySource).toContain(':= "used"')
  expect(checks[1]!.dfySource).not.toContain("method set_(")
  const ok = await verifyTsModuleWithBayleaf(source, opts)
  expect(ok.status, ok.reason).toBe("verified")
  expect(ok.verifiedFunctions?.toSorted()).toEqual(["caller", "independent", "set"])
  expect(ok.receipt?.status).toBe("verified")
  const bad = await verifyTsModuleWithBayleaf(source.replace("return set(s)", "return {...set(s), x:-s.x}"), opts)
  expect(bad.status, bad.reason).toBe("sat")
  expect(bad.verifiedFunctions).toEqual(["independent", "set"])
  expect(bad.receipt).toBeUndefined()
  expect(bad.counterexamples[0]).toMatchObject({ functionName: "caller", replayed: true, confirmedObligation: true })
  expect(bad.findings[0]).toMatchObject({ functionName: "caller", filePath, line: 2, ruleId: "ts/contract-violation" })
  expect(Object.is(-0, 0)).toBe(false)
})

it("keeps all callees when a previous stage has no complete certificate", async () => {
  const { mod, roots } = await model()
  const checked = await verifyScheduled(mod, roots, opts, async (part, active, options) => {
    const batches = await verifyNativeBatches(part, active, options)
    return active.length === 1
      ? batches
      : batches.map(({ receipt: _receipt, ...rest }) => ({ ...rest, status: "timeout" as const, verifiedCount: 0, verifiedRootIds: [], verifiedFunctions: [] }))
  })
  expect(checked.map((batch) => batch.status)).toEqual(["timeout", "verified"])
  expect(checked[0]!.receipt).toBeUndefined()
  expect(checked[1]!.dfySource).toContain("method set_(")
  expect(checked[1]!.members.some((m) => m.name.endsWith(".set_") && m.outcome === "Correct")).toBe(true)
  const interrupted = await verifyTsModuleWithBayleaf(source, { ...opts, signal: AbortSignal.abort() })
  expect(interrupted.status).not.toBe("verified")
  expect(interrupted.verifiedFunctions).toEqual([])
  expect(interrupted.receipt).toBeUndefined()
})
