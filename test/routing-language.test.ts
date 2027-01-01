import { describe, expect, test } from "bun:test"
import { formatRoute, parseRoute, verifyRouteRoundTrip, verifyRouteTable, type RouteTable } from "../src/check/routing"
import { both, negate, type RouteCondition } from "../src/check/routing/condition"
import { extractFileSystemRoutes } from "../src/extract/routes"

const table = (...patterns: string[]): RouteTable => ({ routes: patterns.map((pattern, i) => ({ pattern, id: String(i) })) })

describe("route language inclusion", () => {
  test("round trips require an owner for repeated IDs, independent of application order", () => {
    const first = { kind: "nextjs", root: "one" } as const
    const second = { kind: "nextjs", root: "two" } as const
    const user = { id: "open", pattern: "/user/:name", owner: first }
    const team = { id: "open", pattern: "/team/:id", owner: second }
    const asUser = { routeId: "open", owner: { ...first }, params: { name: "A/B" } }
    const asTeam = { routeId: "open", owner: second, params: { id: "Blue" } }
    const ambiguous = { routeId: "open", params: { id: "Blue" } }
    for (const routes of [
      [user, team],
      [team, user],
    ]) {
      const rejected = verifyRouteRoundTrip({ routes }, [ambiguous])
      expect(rejected).toEqual({
        ok: false,
        inconclusive: true,
        checkedCount: 0,
        findings: [
          {
            severity: "inconclusive",
            code: "ambiguous-route-owner",
            routeId: "open",
            message: 'Multiple routers declare "open". Specify the owner for this round trip.',
          },
        ],
      })
      expect(verifyRouteRoundTrip({ routes }, [asUser, asTeam])).toEqual({ ok: true, inconclusive: false, checkedCount: 2, findings: [] })
      expect(verifyRouteRoundTrip({ routes }, [asUser, ambiguous])).toMatchObject({ ok: false, inconclusive: true, checkedCount: 1 })
      expect(verifyRouteRoundTrip({ routes }, [{ ...asUser, owner: second }])).toMatchObject({
        ok: false,
        inconclusive: false,
        checkedCount: 1,
        findings: [{ severity: "error", code: "round-trip-mismatch", message: 'Missing required route param ":id" for pattern "/team/:id".' }],
      })
    }
  })

  test("round trips distinguish outlets, duplicate IDs and unavailable sibling owners", () => {
    const main = { kind: "nextjs", root: "app" } as const
    const side = { ...main, slot: "@detail" }
    const item = { id: "item", pattern: "/item", owner: main }
    const sideItem = { ...item, owner: side }
    const check = { routeId: "item", params: {} }
    const routes = [item, sideItem]
    expect(verifyRouteRoundTrip({ routes }, [check]).findings[0]?.code).toBe("ambiguous-route-owner")
    expect(verifyRouteRoundTrip({ routes }, [{ ...check, owner: side }]).ok).toBe(true)
    expect(verifyRouteRoundTrip({ routes }, [{ ...check, owner: { ...main, root: "other" } }]).findings[0]?.code).toBe("round-trip-mismatch")
    expect(verifyRouteRoundTrip({ routes: [item, { ...item, pattern: "/other" }] }, [check]).findings[0]?.code).toBe("duplicate-route")
    const partial = { routes, issues: [{ owner: side, file: "other.tsx", reason: "Missing child table." }] }
    expect(verifyRouteRoundTrip(partial, [{ ...check, owner: main }]).ok).toBe(true)
    expect(verifyRouteRoundTrip(partial, [{ ...check, owner: side }])).toMatchObject({ ok: false, inconclusive: true, checkedCount: 0, findings: [{ code: "incomplete-router" }] })
  })

  test("redirect IDs resolve only inside their originating owner", () => {
    const first = { kind: "declarative", root: "first" } as const
    const second = { kind: "declarative", root: "second" } as const
    const start = { id: "start", pattern: "/", owner: first, redirectTo: "login" }
    const login = { id: "login", pattern: "/login", owner: first }
    const foreign = { ...login, owner: second, redirectTo: "start" }
    const foreignStart = { id: "start", pattern: "/", owner: second }
    expect(verifyRouteTable({ routes: [start, login, foreign, foreignStart] }).findings).toEqual([])
    expect(verifyRouteTable({ routes: [start, foreign, foreignStart] }).findings).toMatchObject([
      { code: "dangling-redirect", routeId: "start", severity: "error", witness: "login" },
    ])
    const cycle = verifyRouteTable({ routes: [start, { ...login, redirectTo: "start" }, foreign, foreignStart] })
    expect(cycle.findings.map((f) => [f.routeId, f.code])).toEqual([
      ["start", "redirect-cycle"],
      ["login", "redirect-cycle"],
    ])
  })

  test("guarded dispatch and round trips use the same input on both sides", () => {
    const online: RouteCondition = { kind: "input", key: "online" }
    const app: RouteTable = {
      routes: [
        { id: "server", pattern: "/view", activeWhen: online },
        { id: "offline", pattern: "/view", activeWhen: negate(online) },
      ],
    }
    expect(verifyRouteTable(app).findings).toEqual([])
    expect(parseRoute(app, "/view")).toBeUndefined()
    expect(parseRoute(app, "/view", undefined, online)?.routeId).toBe("server")
    expect(parseRoute(app, "/view", undefined, negate(online))?.routeId).toBe("offline")
    expect(
      verifyRouteRoundTrip(
        app,
        app.routes.map((r) => ({ routeId: r.id, params: {} }))
      ).ok
    ).toBe(true)
  })

  test("case-insensitive classes include all spellings outside exact siblings", () => {
    const owner = { kind: "react-router", root: "/r" } as const
    const exact = (value: string) => ({ id: value, pattern: "/" + value, owner, segments: [{ kind: "static" as const, value, sensitive: true, optional: false }] })
    const app: RouteTable = { routes: [exact("Σ"), exact("σ"), { id: "rest", pattern: "/σ", owner }] }
    expect(parseRoute(app, "/%CF%82")?.routeId).toBe("rest")
    expect(verifyRouteTable(app).findings.some((f) => f.code === "route-shadowed")).toBe(false)
    expect(parseRoute({ routes: [{ id: "k", pattern: "/k", owner }] }, "/K")).toBeUndefined()
  })
  test("a shared prefix does not cover a longer required suffix or a different language", () => {
    const routes = table("/reports/:year?", "/reports/:year/print", "/receipts/*")
    expect(verifyRouteTable(routes).findings).toEqual([])
    expect(parseRoute(routes, "/reports?next=/receipts")?.routeId).toBe("0")
    expect(parseRoute(routes, "/reports/2026/print")?.routeId).toBe("1")
    expect(parseRoute(routes, "/reports/2026/other")).toBeUndefined()
    const overlap = verifyRouteTable(table("/reports/:year?", "/reports/archive"))
    expect(overlap.findings).toMatchObject([{ code: "route-shadowed", routeId: "1", witness: "/reports/archive" }])
  })

  test("the losing language is covered by the union of earlier branches", () => {
    const all = verifyRouteTable(table("/docs", "/docs/:page", "/docs/:name?"))
    expect(all.findings).toMatchObject([{ code: "route-shadowed", routeId: "2", witness: "/docs" }])
    expect(all.findings[0]?.message).toContain("/docs/:page")
    const some = verifyRouteTable(table("/docs", "/docs/:name?"))
    expect(some.findings).toMatchObject([{ code: "route-ambiguous", routeId: "1", witness: "/docs" }])
    expect(parseRoute(table("/docs", "/docs/:name?"), "/docs/one")?.routeId).toBe("1")
  })

  test("optional parameters can be absent before required segments", () => {
    const docs = table("/:lang?/docs/:section?")
    expect(parseRoute(docs, "/docs")?.params).toEqual({})
    expect(parseRoute(docs, "/it/docs/start#heading")?.params).toEqual({ lang: "it", section: "start" })
    expect(parseRoute(docs, "/docs/text")?.params).toEqual({ section: "text" })
    expect(parseRoute(docs, "/docs/%2F")?.params).toEqual({ section: "/" })
    expect(verifyRouteRoundTrip(docs, [{ routeId: "0", params: { section: "text" } }]).ok).toBe(true)
    const collision = verifyRouteTable(table("/:lang?/docs/:section?", "/docs/:id")).findings
    expect(collision).toMatchObject([{ code: "route-shadowed" }])
    const witness = collision[0]!.witness!
    expect(parseRoute(docs, witness)?.routeId).toBe("0")
    expect(parseRoute(table("/docs/:id"), witness)?.params.id).toBeTruthy()
  })

  test("required splats consume nonempty paths and keep their suffix", () => {
    expect(parseRoute(table("/p/*+"), "/p")).toBeUndefined()
    expect(parseRoute(table("/p/*"), "/p")?.params).toEqual({ "*": "" })
    expect(() => formatRoute("/p/*+", {})).toThrow("required catch-all")
    expect(verifyRouteTable(table("/p", "/p/*+")).findings).toEqual([])
    expect(verifyRouteTable(table("/p/*/end", "/p/*/start")).findings).toEqual([])
    const path = "/p/" + "deep/".repeat(1024) + "end"
    expect(parseRoute(table("/p/*+/end"), path)?.params["*"]?.split("/")).toHaveLength(1024)
    expect(verifyRouteTable(table("/p/*+", "/p/:id")).findings).toMatchObject([{ code: "route-shadowed", witness: "/p/x" }])
  })

  test("the solver checks simultaneous guards for inclusion and each step of redirects", () => {
    const signedIn: RouteCondition = { kind: "input", key: "signedIn" }
    const route = { id: "user", pattern: "/user", activeWhen: signedIn }
    const app: RouteTable = { routes: [{ id: "all", pattern: "/*", activeWhen: negate(signedIn) }, route] }
    expect(verifyRouteTable(app).findings).toEqual([])
    expect(verifyRouteTable({ routes: [{ ...app.routes[0]!, activeWhen: signedIn }, route] }).findings).toMatchObject([{ code: "route-shadowed" }])
    const chain = [
      { ...route, redirectTo: "/end" },
      { id: "landing", pattern: "/end", activeWhen: signedIn },
      { id: "return", pattern: "/end", activeWhen: negate(signedIn), redirectTo: "/user" },
    ]
    expect(verifyRouteTable({ routes: chain }).findings).toMatchObject([{ code: "dangling-redirect", routeId: "return", witness: "/user" }])
    const disabled = { ...route, id: "inactive", activeWhen: both(signedIn, negate(signedIn)) }
    expect(verifyRouteTable({ routes: [disabled, route] }).findings).toEqual([])
  })

  test("route IDs alone never select framework-specific precedence", () => {
    const routes: RouteTable = {
      routes: [
        { id: "nextjs-app:any", pattern: "/posts/:post" },
        { id: "nextjs-app:fixed", pattern: "/posts/new" },
      ],
    }
    expect(verifyRouteTable(routes).findings).toMatchObject([{ code: "route-shadowed", witness: "/posts/new" }])
    const actual = extractFileSystemRoutes(["web/app/posts/[id]/page.tsx", "web/app/posts/new/page.tsx"])
    expect(verifyRouteTable(actual.routeTable).findings).toEqual([])
    expect(parseRoute(actual.routeTable, "/posts/new")?.pattern).toBe("/posts/new")
  })

  test("owner scope also applies to redirect resolution, parsing and round trips", () => {
    const one = { root: "first", kind: "nextjs" } as const
    const two = { root: "second", kind: "nextjs" } as const
    const a = { owner: one, id: "a", pattern: "/", redirectTo: "/login" }
    const b = { owner: two, id: "b", pattern: "/" }
    const login = { owner: two, id: "login", pattern: "/login" }
    const project = { routes: [a, b, login] }
    expect(verifyRouteTable(project).findings).toMatchObject([{ code: "dangling-redirect", routeId: "a", witness: "/login" }])
    expect(verifyRouteTable({ routes: [a, b, { ...login, owner: one }] }).findings).toEqual([])
    expect(parseRoute(project, "/")).toBeUndefined()
    expect(parseRoute(project, "/", one)?.routeId).toBe("a")
    expect(verifyRouteRoundTrip(project, [{ routeId: "b", params: {} }]).ok).toBe(true)
  })
})
