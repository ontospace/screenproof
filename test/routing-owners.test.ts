import { describe, expect, test } from "bun:test"
import { parseRoute, verifyRouteTable } from "../src/check/routing"
import { extractFileSystemRoutes, extractRoutes } from "../src/extract/routes"
import { routes } from "../src/standard/extract"

const extract = async (files: Record<string, string>) =>
  extractRoutes({
    files: Object.entries(files).map(([filePath, source]) => ({ filePath, source })),
    filePaths: Object.keys(files),
  })

const run = async (files: Record<string, string>) =>
  routes.rules[0]!.analysis!.run({
    project: { rootDir: ".", files: Object.keys(files), readFile: (file) => files[file] },
    enabledRuleIds: new Set(["core/routing"]),
  })

describe("file-system routing", () => {
  test("Next.js trees share an application, not a monorepo or a parallel outlet", () => {
    const base = [
      "dashboard/app/(secure)/posts/[post]/page.tsx",
      "dashboard/app/(secure)/posts/new/page.tsx",
      "dashboard/app/(secure)/posts/[post]/layout.tsx",
      "dashboard/app/@preview/posts/[post]/page.tsx",
      "dashboard/app/_internal/posts/[post]/page.tsx",
      "dashboard/src/app/posts/[id]/page.tsx",
      "store/src/app/posts/[id]/page.tsx",
      "store/pages/_app.tsx",
      "portal/pages/posts/[id].tsx",
    ]
    const safe = extractFileSystemRoutes(base)
    expect(safe.entries).toHaveLength(5)
    expect(verifyRouteTable(safe.routeTable).findings).toEqual([])
    const moved = extractFileSystemRoutes([...base, "dashboard/src/pages/posts/[slug].tsx"])
    const collision = verifyRouteTable(moved.routeTable).findings
    expect(collision).toMatchObject([{ code: "duplicate-route", witness: "/posts/x" }])
    expect(moved.entries.find((entry) => entry.id === collision[0]!.routeId)?.owner).toEqual({ kind: "nextjs", root: "dashboard" })
  })

  test("a required catch-all is disjoint from the index on Expo and Next.js", () => {
    const files = ["native/app/_layout.tsx", "native/app/(tabs)/items/index.tsx", "native/app/items/[...path].tsx", "web/app/items/page.tsx", "web/app/items/[...path]/page.tsx"]
    const { routeTable } = extractFileSystemRoutes(files)
    expect(verifyRouteTable(routeTable).findings).toEqual([])
    for (const root of ["native/app", "web"]) {
      const owner = routeTable.routes.find((route) => route.owner?.root === root)!.owner!
      expect(parseRoute(routeTable, "/items", owner)?.pattern).toBe("/items")
      expect(parseRoute(routeTable, "/items/two/three", owner)?.params["*"]).toBe("two/three")
    }
  })

  test("Angular configs and plain component modules do not register Expo or Next routes", async () => {
    const data = {
      "shop/src/app/routes.ts": 'import type { Routes } from "@angular/router"; const paths: Routes = [{path:"shop"}]; export default paths;',
      "admin/src/app/routes.ts": 'export default [{path:"admin"}]',
      "book/src/pages/posts/show.tsx": "export const Show = () => null",
      "book/app/routes/_layout.tsx": 'import { Outlet } from "@remix-run/react"; export default () => <Outlet />',
      "book/app/root.tsx": "export default function Root(){return null}",
    }
    expect((await extract(data)).entries).toEqual([])
    expect((await run(data)).proved).toEqual([])
  })

  test("Expo and Next have separate owners with physical source locations", async () => {
    const app = {
      "first/app/_layout.tsx": 'import { Stack } from "expo-router"; export default () => <Stack />',
      "first/app/index.tsx": "export default () => null",
      "second/app/page.tsx": "export default () => null",
      "third/pages/index.tsx": "export default () => null",
    }
    const good = await run(app)
    expect(good.findings).toEqual([])
    expect(good.proved).toHaveLength(3)
    const bad = await run({ ...app, "second/app/(marketing)/page.tsx": "export default () => null" })
    expect(bad.findings).toHaveLength(1)
    expect(bad.findings[0]).toMatchObject({
      code: "core/routing",
      severity: "error",
      location: "second/app/(marketing)/page.tsx",
      level: "static-ir-proved",
      counterexample: "/",
      receipt: { engine: "dfa", projection: "violated" },
    })
    expect(bad.findings[0]?.message).toContain("second/app/page.tsx")
    expect(bad.proved).toHaveLength(2)
    expect(bad.proved.some((claim) => claim.subject.includes("second"))).toBe(false)
  })
})

describe("registered route trees", () => {
  test("same-file and cross-file router instances use different IDs, scopes and redirects", async () => {
    const start = 'import {createBrowserRouter as mount} from "react-router-dom";'
    const a = 'const first = mount([{path:"/"}, {path:"/orders/:id"}]);'
    const b = 'const second = mount([{path:"/"}, {path:"/orders/:slug"}]);'
    const safe = await extract({ "a.ts": start + a + b, "b.ts": start + a })
    expect(safe.entries).toHaveLength(6)
    expect(new Set(safe.entries.map((e) => e.id)).size).toBe(6)
    expect(verifyRouteTable(safe.routeTable).findings).toEqual([])
    const broken = await extract({ "a.ts": start + 'const list = [{path:"/orders/:id"},{path:"/orders/:slug"}] as const; mount(list)' })
    expect(verifyRouteTable(broken.routeTable).findings).toMatchObject([{ code: "duplicate-route", witness: "/orders/x" }])
  })

  test("React Router resolves aliases, nested layouts, a specific branch and duplicate catch-alls", async () => {
    const prefix = 'import * as RR from "react-router"; const Group=RR.Routes; const Screen=RR.Route;'
    const ui = (tail: string) =>
      prefix +
      `
      export const View=()=> <Group>
        <Screen element={<Shell />}><Screen path="/posts/:id"/><Screen path="*"/></Screen>
        <Screen path="/posts/new"/>
        ${tail}
      </Group>`
    const safe = await extract({ "app.tsx": ui("") })
    expect(safe.entries).toHaveLength(3)
    expect(verifyRouteTable(safe.routeTable).findings).toEqual([])
    expect(parseRoute(safe.routeTable, "/POSTS/NEW")?.pattern).toBe("/posts/new")
    const unsafe = await run({ "app.tsx": ui('<Screen element={<Other />}><Screen path="*"/></Screen>') })
    expect(unsafe.findings).toMatchObject([{ level: "static-ir-proved", location: "app.tsx:5", severity: "error", counterexample: "/" }])
    expect(unsafe.findings[0]?.message).toContain("app.tsx:3")
  })

  test("only actual registrations and actual imported components have router semantics", async () => {
    const unrelated =
      'const Routes=()=>null; const Route=()=>null; const createBrowserRouter=(x:unknown)=>x; createBrowserRouter([{path:"/"}]); export const UI=()=> <Routes><Route path="/"/></Routes>'
    const barrel = 'export {Route as Member, Routes as Registry} from "react-router"'
    const app = 'import {Registry,Member} from "./barrel"; const ignored=<Member path="/same"/>; export const Build=()=> <Registry><Member path="/same"/></Registry>'
    const result = await extract({ "app.tsx": app, "barrel.ts": barrel, "other.tsx": unrelated })
    expect(result.entries.map((entry) => [entry.file, entry.pattern])).toEqual([["app.tsx", "/same"]])
    expect(result.issues).toEqual([])
  })

  test("guards affect simultaneous registration, with exactly one witness when both hold", async () => {
    const items = `import {Routes,Route} from "react-router"; export function UI(flag:boolean) {
      return <Routes>{flag && <Route path="/only"/>}{!flag && <Route path="/only"/>}</Routes> }`
    const safe = await run({ "guard.tsx": items })
    expect(safe.findings).toEqual([])
    expect(safe.proved).toHaveLength(1)
    const both = await run({ "guard.tsx": items.replace("!flag", "flag") })
    expect(both.findings).toMatchObject([{ severity: "error", counterexample: "/only" }])
  })

  test("a redirect cannot escape its owner or resolve through another router", async () => {
    const left = `import {Routes,Route,Navigate as Jump} from "react-router";
      export const First = () => <Routes><Route path="/start" element={<Jump to="/end"/>}/></Routes>`
    const right = 'import { createHashRouter } from "react-router"; export const second=createHashRouter([{path:"/end"}]);'
    const broken = await run({ "one.tsx": left, "two.ts": right })
    expect(broken.findings).toMatchObject([{ location: "one.tsx:2", counterexample: "/end", severity: "error" }])
    const fixed = await run({ "one.tsx": left.replace("</Routes>", '<Route path="/end"/></Routes>'), "two.ts": right })
    expect(fixed.findings).toEqual([])
    expect(fixed.proved).toHaveLength(2)
    const cycle = await run({ "one.tsx": left.replace("</Routes>", '<Route path="/end" element={<Jump to="/start"/>}/></Routes>') })
    expect(cycle.findings).toHaveLength(2)
    expect(cycle.findings.every((f) => f.message.includes("Redirect cycle"))).toBe(true)
  })

  test("dynamic or mutated registrations remain inconclusive while the complete sibling can prove", async () => {
    const report = await run({
      "router.ts": `
      import { createMemoryRouter as register } from "react-router";
      const r = [{path:"/"}]; const alias=r; alias.push({path:"/"});
      register(r);
      register([{path:unknownPath()}]);
      register([{path:"/safe"}]);
    `,
    })
    expect(report.findings.map((f) => [f.severity, f.level, f.location])).toEqual([
      ["inconclusive", "unverified", "router.ts:4"],
      ["inconclusive", "unverified", "router.ts:5"],
    ])
    expect(report.proved).toMatchObject([{ file: "router.ts", line: 6, receipt: { engine: "dfa", projection: "holds" } }])
  })
})

describe("Angular registration", () => {
  test("a disabled Angular canMatch branch allows its fallback", async () => {
    const body = `import {provideRouter} from "@angular/router";
      provideRouter([{path:"work",canMatch:[()=>false],component:A},{path:"work",component:B}])`
    const fallback = await run({ "config.ts": body })
    expect(fallback.findings).toEqual([])
    expect(fallback.proved).toHaveLength(1)
    const duplicate = await run({ "config.ts": body.replace("false", "true") })
    expect(duplicate.findings).toMatchObject([{ severity: "error", counterexample: "/work" }])
    const unknown = await run({ "config.ts": body.replace("false", "currentState()") })
    expect(unknown.findings).toMatchObject([{ severity: "inconclusive", level: "unverified" }])
    expect(unknown.proved).toEqual([])
  })
  test("standalone providers resolve imported tables and do not compete across tutorial applications", async () => {
    const main = 'import { provideRouter as install } from "@angular/router"; import screens from "./app/routes"; bootstrapApplication(App,{providers:[install(screens)]})'
    const routes = 'const pages=[{path:"",component:Home},{path:"details/:id",component:Details},{path:"**",component:NotFound}]; export default pages;'
    const app = { "a/main.ts": main, "a/app/routes.ts": routes, "b/main.ts": main, "b/app/routes.ts": routes }
    const good = await run(app)
    expect(good.findings).toEqual([])
    expect(good.proved).toHaveLength(2)
    const bad = await run({ ...app, "a/app/routes.ts": routes.replace('path:"**"', 'path:"details/:item"') })
    expect(bad.findings).toMatchObject([{ code: "core/routing", severity: "error", location: "a/app/routes.ts:1", counterexample: "/details/x" }])
    expect(bad.proved).toHaveLength(1)
  })

  test("RouterModule first-match order, full redirects, lazy child tables and unreachable siblings", async () => {
    const main = `import { RouterModule as Module } from "@angular/router";
      const routes=[{path:"",pathMatch:"full",redirectTo:"home"}, {path:"home",component:Home},
        {path:"product",loadChildren:()=>import("./children").then(m=>m.ROUTES)}, {path:"**",component:NotFound}];
      @NgModule({imports:[Module.forRoot(routes)]}) class Root{}`
    const child = 'export const ROUTES=[{path:"new",component:Create},{path:":id",component:Details}]'
    const safe = await run({ "main.ts": main, "children.ts": child })
    expect(safe.findings).toEqual([])
    expect(safe.proved).toHaveLength(1)
    const bad = await run({ "main.ts": main, "children.ts": child.replace('path:"new"', 'path:":name"').replace('path:":id"', 'path:"new"') })
    expect(bad.findings).toMatchObject([{ severity: "error", location: "children.ts:1", counterexample: "/product/new" }])
    expect(bad.findings[0]?.message).toContain("completely shadowed")
    const dynamic = await run({ "main.ts": main })
    expect(dynamic.findings.some((f) => f.severity === "inconclusive")).toBe(true)
    expect(dynamic.proved).toEqual([])
  })
})
