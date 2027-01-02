import { expect, test } from "bun:test"
import { runAutoProofs } from "../src/verify/auto-proof"
import { runFormalVerifiers } from "../src/verify/formal-verifiers"
import { computeAnalysisCacheKey } from "../src/verify/analysis-cache"

const entry = "apps/server/start.ts",
  rule = "ts/unreachable-or-assertion-fail"
const site = entry + ":3"
const enabledRuleIds = new Set([rule]),
  onlyFiles = new Set([entry])
const source = `import {a} from "@/config";import {b} from "@test/lib/n"
export function check(x:number) {
 if (x===a && x===b) return true
 return false
}`
const script = (paths: string[]) => JSON.stringify({ compilerOptions: { paths: { "@/*": paths } } })
const metadata = () =>
  new Map([
    ["package.json", JSON.stringify({ workspaces: ["apps/*", "lib/*"] })],
    ["apps/server/package.json", JSON.stringify({ name: "app", dependencies: { "@test/lib": "^1.0.0" } })],
    ["apps/server/tsconfig.json", script(["./missing/*", "./one/*", "./two/*"])],
    [
      "lib/math/package.json",
      JSON.stringify({ name: "@test/lib", version: "1.1.2", exports: { "./*": { types: "./types/*.d.ts", import: "./src/*.ts", default: "./server.ts" } } }),
    ],
  ])
const fixture = () => {
  const config = metadata()
  const files = new Map([
    [entry, source],
    ["apps/server/one/config.ts", "export const a=1"],
    ["apps/server/two/config.ts", "export const a=2"],
    ["lib/math/src/n.ts", "export const b=2"],
    ["lib/math/server.ts", "export const b=1"],
    ["apps/server/@/config.ts", "export const a=3"],
  ])
  const readFile = (p: string) => config.get(p) ?? files.get(p)
  const project = () => ({ rootDir: "/virtual/server", files: [...files.keys()], readFile })
  const astCache = new Map<string, import("../src/lang/ts").SourceFile>()
  const check = async () =>
    runAutoProofs(
      [...files].map(([path, code]) => ({ path, code })),
      { project: project(), onlyFiles, enabledRuleIds, explainBranches: true, astCache }
    )
  const key = () =>
    computeAnalysisCacheKey({ ...project(), packageVersion: "0.0.0", config: {}, profile: "recommended", features: { frameworks: [], capabilities: {} }, machines: [] })
  return { config, files, check, project, key }
}

test("the project check links a server alias and an ESM workspace subpath before lowering the guard", async () => {
  const { project, check, config } = fixture()
  const receipt = await runFormalVerifiers({ project: project(), onlyFiles, enabledRuleIds })
  expect(receipt.findings).toEqual([expect.objectContaining({ code: rule, severity: "error", level: "smt-proved", location: site })])
  expect(receipt.trustBoundary).toContainEqual(expect.objectContaining({ surface: "auto-proof:workspace@" + entry, reason: expect.stringContaining("lib/math/src/n.ts") }))
  const wrong = await check()
  expect(wrong.branches?.map((b) => [b.location, b.arm, b.status])).toEqual([
    [site, "then", "unreachable"],
    [site, "else", "reachable"],
  ])
  config.set("apps/server/tsconfig.json", script(["./two/*", "./one/*"]))
  const safe = await check()
  expect(safe.findings).toEqual([])
  expect(safe.branches?.map((b) => [b.arm, b.status])).toEqual([
    ["then", "reachable"],
    ["else", "reachable"],
  ])
  expect(safe.branches?.[0]).toMatchObject({
    level: "smt-proved",
    witness: ["x = 2"],
    premises: expect.arrayContaining([expect.stringContaining("workspace export"), expect.stringContaining("TypeScript path aliases")]),
  })
  const execute = (n: number, a: number, b: number) => n === a && n === b
  expect(execute(2, 1, 2)).toBeFalse()
  expect(execute(2, 2, 2)).toBeTrue()
})
test("unresolved aliases, version mismatches, nearer packages and ambiguous workspaces stay open", async () => {
  for (const [i, edit] of [
    ({ config }: ReturnType<typeof fixture>) => config.set("apps/server/tsconfig.json", script(["./missing/*"])),
    ({ config }: ReturnType<typeof fixture>) => config.set("apps/server/package.json", JSON.stringify({ dependencies: { "@test/lib": "^2.0.0" } })),
    ({ config }: ReturnType<typeof fixture>) => config.set("lib/math/package.json", JSON.stringify({ name: "@test/lib", version: "1.1.0", exports: { "./n": null } })),
    ({ config, files }: ReturnType<typeof fixture>) => {
      config.set("lib/same/package.json", config.get("lib/math/package.json")!)
      files.set("lib/same/src/n.ts", "export const b=2")
    },
    ({ config, files }: ReturnType<typeof fixture>) => {
      config.set("apps/server/node_modules/@test/lib/package.json", "{}")
      files.set("apps/server/node_modules/@test/lib/n.ts", "export const b=2")
    },
  ].entries()) {
    const sample = fixture()
    edit(sample)
    const result = await sample.check()
    // If only the second read is missing, x!==a short-circuits before it.
    expect(result.branches?.map((b) => b.status)).toEqual(["inconclusive", i === 0 ? "inconclusive" : "reachable"])
    if (i !== 0) expect(result.branches?.[1]).toMatchObject({ arm: "else", level: "smt-proved" })
    expect(result.proved).toEqual([])
    expect(result.trustBoundary.some((b) => b.surface === "auto-proof:branch-import")).toBeTrue()
  }
})
test("the cache includes nearer package boundaries, missing metadata and workspace membership", () => {
  const { key, config } = fixture()
  const original = key()
  config.set("apps/server/package.json", "{}")
  expect(key()).not.toBe(original)
  config.delete("apps/server/package.json")
  const missing = key()
  expect(missing).not.toBe(original)
  config.set("apps/package.json", "{}")
  expect(key()).not.toBe(missing)
  config.delete("apps/package.json")
  config.set("pnpm-workspace.yaml", "packages:\n - 'apps/*'\n")
  expect(key()).not.toBe(missing)
  config.clear()
  for (const [k, v] of metadata()) config.set(k, v)
  expect(key()).toBe(original)
})
test("publish conditions select real implementations before conditional Vite input mapping", async () => {
  const { files, config, check } = fixture()
  config.delete("package.json")
  config.set("pnpm-workspace.yaml", 'packages:\n  - "apps/*"\n  - "lib/*"\n')
  config.set("apps/server/package.json", JSON.stringify({ dependencies: { "local-alias": "workspace:@test/lib@*" } }))
  files.set(entry, source.replace("@test/lib/n", "local-alias/n"))
  config.set("lib/math/package.json", JSON.stringify({ name: "@test/lib", exports: { "./n": { types: "./dist/n.d.ts", import: "./dist/n.js", default: "./server.ts" } } }))
  const vite = `import {defineConfig as define} from "vite"
 import {resolve as locate} from "node:path"
 export default define({build:{outDir:"dist",lib:{
   entry:{n:locate(__dirname,"src/n.ts")},formats:["es","cjs"],
   fileName:(format,key)=>\`\${key}.\${format==="es"?"js":"cjs"}\`
 }}})`
  files.set("lib/math/vite.config.ts", vite)
  const result = await check()
  expect(result.findings).toEqual([expect.objectContaining({ location: site, level: "smt-proved", severity: "error" })])
  expect(result.trustBoundary).toContainEqual(
    expect.objectContaining({ reason: expect.stringContaining("lib/math/vite.config.ts must preserve the behavior of lib/math/src/n.ts") })
  )
  const manifest = config.get("lib/math/package.json")!
  config.set("lib/math/package.json", JSON.stringify({ name: "@test/lib", exports: { "./n": { default: "./server.ts", import: "./dist/n.js" } } }))
  const ordered = await check()
  expect(ordered.branches?.map((b) => b.status)).toEqual(["reachable", "reachable"])
  expect(ordered.trustBoundary).toContainEqual(expect.objectContaining({ reason: expect.stringContaining("lib/math/server.ts") }))
  config.set("lib/math/package.json", manifest)
  files.set("lib/math/dist/n.js", "export const b=1")
  const installed = await check()
  expect(installed.branches?.map((b) => b.status)).toEqual(["reachable", "reachable"])
  expect(installed.trustBoundary.some((b) => b.reason.includes("vite.config"))).toBeFalse()
  files.delete("lib/math/dist/n.js")
  files.set("lib/math/vite.config.ts", vite.replace("src/n.ts", "../other.ts"))
  const missing = await check()
  expect(missing.branches?.map((b) => b.status)).toEqual(["inconclusive", "reachable"])
})

test("an explicit export uses the exact file even with a competing TS sibling and less specific patterns", async () => {
  const { files, config, check } = fixture()
  config.set("package.json", JSON.stringify({ workspaces: { packages: ["apps/*", "lib/*"] } }))
  config.set("apps/server/package.json", JSON.stringify({ dependencies: { alias: "workspace:@test/lib@^1.1.1" } }))
  files.set(entry, source.replace("@test/lib/n", "alias/front/finish/x.js"))
  const publish = (target: string | null) =>
    config.set(
      "lib/math/package.json",
      JSON.stringify({
        name: "@test/lib",
        version: "1.2.0",
        exports: {
          "./*": "./server.ts",
          "./front/*": "./server.ts",
          "./front/finish/*": "./server.ts",
          "./front/finish/*.js": { import: { types: "./ignored.d.ts", default: target }, default: "./server.ts" },
        },
      })
    )
  publish("./dist/*.js")
  files.set("lib/math/dist/x.ts", "export const b=1")
  files.set("lib/math/dist/x.js", "export const b=2")
  const wrong = await check()
  expect(wrong.findings).toEqual([expect.objectContaining({ severity: "error", location: site, level: "smt-proved" })])
  expect(wrong.branches?.[0]).toMatchObject({ status: "unreachable", premises: expect.arrayContaining([expect.stringContaining("lib/math/dist/x.js")]) })
  files.delete("lib/math/dist/x.js")
  const absent = await check()
  expect(absent.branches?.map((b) => b.status)).toEqual(["inconclusive", "reachable"])
  publish("./dist/*.ts")
  const resolved = await check()
  expect(resolved.branches?.map((b) => b.status)).toEqual(["reachable", "reachable"])
  for (const invalid of [null, "./dist/../server.ts", "./%2e%2e/other.ts", "./dist/x.d.ts"]) {
    publish(invalid)
    expect((await check()).branches?.map((b) => b.status)).toEqual(["inconclusive", "reachable"])
  }
  publish("./dist/*.ts")
  config.set("apps/server/package.json", JSON.stringify({ dependencies: { alias: "npm:@test/lib@^1.1.1" } }))
  expect((await check()).branches?.map((b) => b.status)).toEqual(["inconclusive", "reachable"])
})

test("a scenario reports the runtime loader assumptions of its called entry", async () => {
  const { files, project, config } = fixture()
  config.set("apps/server/tsconfig.json", script(["./two/*"]))
  const result = await runAutoProofs(
    [...files].map(([path, code]) => ({ path, code })),
    { project: project(), onlyFiles, enabledRuleIds, branchScenario: { label: "workspace", calls: [1, 2].map((x) => ({ file: entry, exportName: "check", args: [x] })) } }
  )
  expect(result.branchScenario?.proved).toEqual([expect.objectContaining({ subject: site, level: "static-ir-proved" })])
  expect(result.branchScenario?.trustBoundary).toContainEqual(
    expect.objectContaining({ surface: "auto-proof:workspace@" + entry, reason: expect.stringContaining("lib/math/src/n.ts") })
  )
  expect(result.branchScenario?.traces.map((t) => t.reached[0]?.arm)).toEqual(["else", "then"])
  for (const trace of result.branchScenario!.traces) expect(trace.reached[0]!.premises).toContainEqual(expect.stringContaining("workspace export"))
})
