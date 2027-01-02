import { expect, test } from "bun:test"
import * as ts from "../src/lang/ts"
import { resolveCrossModuleUnit, verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"

const code = String.raw`import {discount} from "@studio/shared/price"
  //@ ensures n >= 0 ==> \result <= n
  export function apply(n:number):number{ return discount(n,15) }`
const price = `
export function discount(n:number,p:number):number {
 if(!Number.isSafeInteger(n) || n<0 || n>90_071_992_547_409 || p<0 || p>100 || !Number.isFinite(p)) return n
 const m=Math.floor((n*(100-p))/100)
 return m<20 ? m : m-m%5
}`
const sources = (body = price) =>
  new Map([
    ["package.json", JSON.stringify({ workspaces: { packages: ["work/*"] } })],
    ["work/app/package.json", JSON.stringify({ name: "app" })],
    ["work/shared/package.json", JSON.stringify({ name: "@studio/shared", exports: { "./price": "./lib/price.ts" } })],
    ["work/shared/lib/price.ts", body],
    ["work/shared/lib/private.ts", body],
  ])
const entryPath = "work/app/main.ts"
const verify = async (body: string) => verifyTsModuleWithBayleaf(code, { ts, files: sources(body), filePath: entryPath, timeoutMs: 12000 })
test("checks a workspace export through its real arithmetic and replays a bad implementation", async () => {
  const proved = await verify(price)
  expect(proved.status, proved.reason).toBe("verified")
  expect(proved.verifiedFunctions).toEqual(["apply"])
  const mutant = await verify(price.replace("m<20 ? m", "m<20 ? m+1"))
  expect(mutant.status, mutant.reason).toBe("sat")
  expect(mutant.counterexamples.some((c) => c.replayed)).toBeTrue()
}, 30000)
test("respects exports, name identity, nearest package installs, and duplicate names", async () => {
  const files = sources()
  const paths = async (spec: string) =>
    (await resolveCrossModuleUnit({ ts, entryPath, entryCode: code.replace("@studio/shared/price", spec), files })).dependencies.map((s): string => s.fileName)
  expect(await paths("@studio/shared/price")).toEqual(["work/shared/lib/price.ts"])
  expect(await paths("@studio/shared/lib/private")).toEqual([])
  expect(await paths("@studio/other/price")).toEqual([])
  files.set("work/app/node_modules/@studio/shared/package.json", "{}")
  expect(await paths("@studio/shared/price")).toEqual([])
  files.delete("work/app/node_modules/@studio/shared/package.json")
  files.set("work/conflict/package.json", files.get("work/shared/package.json")!)
  expect(await paths("@studio/shared/price")).toEqual([])
})
test("a product that overflows the safe integral range cannot use the exact-product bound", async () => {
  const mutant = await verify(`export function discount(n:number,p:number){return n*100/100}`)
  expect(mutant.status, mutant.reason).toBe("sat")
  expect(mutant.counterexamples.some((c) => c.replayed)).toBeTrue()
}, 15000)
