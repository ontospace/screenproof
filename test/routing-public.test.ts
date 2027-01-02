import { describe, expect, test } from "bun:test"
import { parseRoute, verifyRouteTable } from "../src/check/routing"
import { extractFileSystemRoutes, extractRoutes } from "../src/extract/routes"
import { expoFrameworkPlugin } from "../src/frameworks/expo/plugin"
import { navigationRule } from "../src/frameworks/expo/proof"
import { runRules } from "../src/kernel/runner"
import { corePlugin } from "../src/plugins/core"
import { verifyEngineReceipt } from "../src/receipt"
import { routes as routing } from "../src/standard/extract"
import { createVcCache } from "../src/verify/cache"

const asProject = (files: Record<string, string>) => ({ rootDir: ".", files: Object.keys(files), readFile: (file: string) => files[file] })

describe("public routing proof scope", () => {
  test("source diagnostics carry a DFA refutation and physical locations through runRules", async () => {
    const run = async (second: string) =>
      runRules({
        target: "frontend",
        project: asProject({ "frontend/app/users/[name]/page.tsx": "export default () => null", [second]: "export default () => null" }),
        config: { rules: { "core/routing": "error" } },
        builtInPlugins: [routing],
      })
    const good = await run("other/app/users/[id]/page.tsx")
    expect(good.findings).toEqual([])
    expect(good.proved).toHaveLength(2)
    const bad = await run("frontend/app/(staff)/users/[id]/page.tsx")
    expect(bad.proved).toEqual([])
    expect(bad.findings).toHaveLength(1)
    const finding = bad.findings[0]!
    expect(finding).toMatchObject({ code: "core/routing", severity: "error", level: "static-ir-proved", counterexample: "/users/x" })
    expect(verifyEngineReceipt(finding.receipt, "core/routing", ["dfa"]).ok).toBe(true)
    expect(finding.receipt?.projection).toBe("violated")
  })

  test("declared model receipts bind the URL witness to the reachability analysis", async () => {
    const run = async (pattern: string) =>
      runRules({
        target: "model",
        project: asProject({
          "routes.json": JSON.stringify({
            routes: [
              { id: "catch", pattern },
              { id: "orders", pattern: "/orders" },
            ],
          }),
        }),
        config: { rules: { "core/routing": "error" } },
        builtInPlugins: [{ ...corePlugin, rules: corePlugin.rules.filter((rule) => rule.id === "core/routing") }],
      })
    const good = await run("/archive/*")
    expect(good.findings).toEqual([])
    expect(good.proved).toHaveLength(1)
    const bad = await run("/*")
    expect(bad.findings).toMatchObject([{ level: "static-ir-proved", location: "routes.json:orders", severity: "error", counterexample: "/orders" }])
    expect(bad.findings[0]?.receipt?.status).toBe("sat")
    expect(bad.proved).toEqual([])
  })

  test("a missing lazy table prevents a successful route report, including through the standalone API", async () => {
    const source = 'import { provideRouter } from "@angular/router"; provideRouter([{path:"store", loadChildren:()=>import("./missing").then(m=>m.routes)}])'
    const result = await extractRoutes({ files: [{ filePath: "app/config.ts", source }] })
    const report = verifyRouteTable(result.routeTable)
    expect(report.ok).toBe(false)
    expect(report.inconclusive).toBe(true)
    expect(report.findings).toMatchObject([{ code: "incomplete-router", severity: "inconclusive", routeId: "app/config.ts:1" }])
  })

  test("the file-system root survives route segments named app and pages", () => {
    const files = ["projects/app/src/app/page.tsx", "projects/app/src/app/app/page.tsx", "projects/app/src/app/pages/[id]/page.tsx"]
    const { routeTable } = extractFileSystemRoutes(files)
    expect(routeTable.routes.every((r) => r.owner?.root === "projects/app")).toBe(true)
    expect(parseRoute(routeTable, "/app")?.pattern).toBe("/app")
    expect(parseRoute(routeTable, "/pages/3")?.params).toEqual({ id: "3" })
    const required = extractFileSystemRoutes(["app/posts/page.tsx", "app/posts/[...slug]/page.tsx"])
    const optional = extractFileSystemRoutes(["app/posts/page.tsx", "app/posts/[[...slug]]/page.tsx"])
    expect(verifyRouteTable(required.routeTable).findings).toEqual([])
    expect(verifyRouteTable(optional.routeTable).findings).toMatchObject([{ severity: "error", witness: "/posts" }])
  })

  test("a navigation action sees only its Expo application, including src/app", async () => {
    const verify = async (file: string, url: string) => {
      const code = `import { router } from "expo-router"; export function open() {router.push("${url}")}`
      const routes = {
        "apps/one/src/app/index.tsx": "export default () => null",
        "apps/one/src/app/team.tsx": "export default () => null",
        "apps/two/app/index.tsx": "export default () => null",
        "apps/two/app/profile.tsx": "export default () => null",
        [file]: code,
      }
      const project = asProject(routes)
      const codeFiles = Object.entries(routes).map(([path, code]) => ({ path, code }))
      return expoFrameworkPlugin.verify({
        project,
        codeFiles,
        tsxFiles: codeFiles.filter((f) => f.path.endsWith(".tsx")),
        enabledRuleIds: new Set([navigationRule]),
        allProjectPaths: project.files,
        bayleafBackend: "native",
        cache: createVcCache(),
      })
    }
    const entry = "apps/one/ui/actions.ts"
    const safe = await verify(entry, "/team")
    expect(safe.findings).toEqual([])
    expect(safe.proved).toMatchObject([{ level: "smt-proved", subject: entry, ruleId: navigationRule }])
    const unsafe = await verify(entry, "/profile")
    expect(unsafe.proved).toEqual([])
    expect(unsafe.findings).toMatchObject([{ level: "smt-proved", severity: "error", code: navigationRule }])
    expect(JSON.parse(unsafe.findings[0]?.counterexample ?? "")).toMatchObject({ route: "/profile" })
    const outside = await verify("shared/actions.ts", "/team")
    expect(outside.proved).toEqual([])
    expect(outside.findings).toMatchObject([{ level: "unverified", severity: "inconclusive", code: navigationRule }])
  }, 45_000)
})
