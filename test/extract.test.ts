import { describe, expect, it } from "bun:test"
import * as ts from "typescript"
import { checkContrast } from "../src/check/color/contrast"
import { verifyFocusGraph } from "../src/check/focus/verify"
import { verifyI18nCatalogs } from "../src/check/i18n/verify"
import { checkFocusNotObscured } from "../src/check/layout/stacking"
import { analyzeMotionFlash } from "../src/check/motion/flash"
import { verifyRouteTable } from "../src/check/routing/verify"
import { verifyStatechart } from "../src/check/statechart/verify"
import { verifySseAbortFsm } from "../src/check/stream/index"
import { verifyTimedAutomaton } from "../src/check/timing/verify"
import {
  buildI18nVerifyInput,
  extractAstRoutes,
  extractCss,
  extractCssBundle,
  extractEffectUi,
  extractFileSystemRoutes,
  extractFocusGraphs,
  extractI18nCallSites,
  extractI18nCatalogs,
  extractReducers,
  extractRoutes,
  extractTiming,
  flattenLocaleObject,
} from "../src/extract/index"

describe("extract/reducers", () => {
  it("extracts useReducer switch reducer and catches unreachable state + unrecoverable error", async () => {
    const source = `
      import { useReducer } from "react"
      type State = { status: "idle" | "loading" | "ready" | "error" | "orphan" }
      type Action = { type: "FETCH" } | { type: "OK" } | { type: "FAIL" }
      function dataReducer(state: State, action: Action): State {
        switch (action.type) {
          case "FETCH":
            if (state.status === "idle") return { status: "loading" }
            return state
          case "OK":
            if (state.status === "loading") return { status: "ready" }
            return state
          case "FAIL":
            if (state.status === "loading") return { status: "error" }
            return state
          case "DEAD_TRIGGER":
            if (state.status === "orphan") return { status: "idle" }
            return state
          default:
            return state
        }
      }
      export function Panel() {
        const [state, dispatch] = useReducer(dataReducer, { status: "idle" })
        return state.status
      }
    `
    const extracted = await extractReducers({ filePath: "Panel.tsx", source })
    expect(extracted.length).toBe(1)
    expect(extracted[0]?.source).toBe("useReducer")
    expect(extracted[0]?.name).toBe("dataReducer")
    const report = verifyStatechart(extracted[0]!.chart)
    expect(report.ok).toBe(false)
    expect(report.unreachableNodes).toContain("orphan")
    expect(report.unrecoverableErrorStates).toContain("error")
  })

  it("extracts clean XState createMachine with recovery and passes verifyStatechart", async () => {
    const source = `
      import { createMachine } from "xstate"
      const fetchMachine = createMachine({
        id: "fetch",
        initial: "idle",
        states: {
          idle: { on: { START: "loading" } },
          loading: { on: { RESOLVE: "success", REJECT: "error" } },
          success: { type: "final" },
          error: { on: { RETRY: "loading" } },
        },
      })
    `
    const sf = ts.createSourceFile("machine.ts", source, ts.ScriptTarget.Latest, true, ts.ScriptKind.TS)
    const extracted = await extractReducers({ filePath: "machine.ts", sourceFile: sf, ts })
    expect(extracted.length).toBe(1)
    expect(extracted[0]?.source).toBe("xstate")
    const report = verifyStatechart(extracted[0]!.chart)
    expect(report.ok).toBe(true)
  })

  it("extracts pure init/update transitions", async () => {
    const source = `
      export const init = () => ({ status: "idle" })
      export function update(state: { status: string }, msg: { type: string }) {
        if (msg.type === "SUBMIT") return { status: "saving" }
        if (msg.type === "DONE") return { status: "done" }
        return state
      }
    `
    const extracted = await extractReducers({ filePath: "mvu.ts", source })
    expect(extracted.length).toBe(1)
    expect(extracted[0]?.source).toBe("update")
    expect(extracted[0]?.chart.nodes.map((n) => n.id)).toEqual(expect.arrayContaining(["idle", "saving", "done"]))
  })

  it("returns empty for non-stateful counter reducer and unrelated code", async () => {
    const source = `
      import { useReducer } from "react"
      const counter = (s: number, a: { type: string }) => a.type === "INC" ? s + 1 : s
      export const App = () => { const [n] = useReducer(counter, 0); return n }
    `
    const extracted = await extractReducers({ filePath: "Counter.tsx", source })
    expect(extracted).toEqual([])
  })
})

describe("extract/routes", () => {
  it("extracts React Router JSX routes and catches shadowed routes", async () => {
    const source = `
      export const AppRoutes = () => (
        <Routes>
          <Route path="/users/:id" element={<User />} />
          <Route path="/users/new" element={<NewUser />} />
          <Route path="*" element={<NotFound />} />
        </Routes>
      )
    `
    const res = await extractAstRoutes({ filePath: "routes.tsx", source })
    expect(res.entries.map((e) => e.pattern)).toEqual(["/users/:id", "/users/new", "/*"])
    const report = verifyRouteTable(res.routeTable)
    expect(report.ok).toBe(false)
    expect(report.findings.some((f) => f.code === "route-shadowed")).toBe(true)
  })

  it("extracts createBrowserRouter nested routes cleanly", async () => {
    const source = `
      import { createBrowserRouter } from "react-router-dom"
      export const router = createBrowserRouter([
        {
          path: "/dashboard",
          children: [
            { index: true, element: <Home /> },
            { path: "settings", element: <Settings /> },
          ],
        },
        { path: "/about", element: <About /> },
      ])
    `
    const res = await extractRoutes({ files: [{ filePath: "router.tsx", source }] })
    expect(res.routeTable.routes.map((r) => r.pattern)).toEqual(["/dashboard", "/dashboard/settings", "/about"])
    const report = verifyRouteTable(res.routeTable)
    expect(report.ok).toBe(true)
  })

  it("extracts Next.js App, Pages, and Expo Router file-system routes and catches duplicate route groups", () => {
    const nextApp = extractFileSystemRoutes(["src/app/page.tsx", "src/app/(marketing)/about/page.tsx", "src/app/(info)/about/page.tsx", "src/app/api/users/[id]/route.ts"])
    expect(nextApp.routeTable.routes.map((r) => r.pattern)).toContain("/api/users/:id")
    const dupReport = verifyRouteTable(nextApp.routeTable)
    expect(dupReport.ok).toBe(false)
    expect(dupReport.findings.some((f) => f.code === "duplicate-route")).toBe(true)

    const expo = extractFileSystemRoutes(["app/_layout.tsx", "app/+not-found.tsx", "app/+html.tsx", "app/index.tsx", "app/items/[id].tsx", "app/hello+api.ts"])
    expect(expo.routeTable.routes.map((r) => r.pattern)).toEqual(["/hello", "/items/:id", "/"])
    expect(verifyRouteTable(expo.routeTable).ok).toBe(true)
  })
})

describe("extract/css", () => {
  it("resolves custom properties across files and detects failing contrast", () => {
    const tokens = `
      :root {
        --fg-muted: #999999;
        --bg-surface: #ffffff;
        --fg-strong: #111111;
      }
    `
    const components = `
      .bad-label { color: var(--fg-muted); background-color: var(--bg-surface); }
      .good-label { color: var(--fg-strong); background: var(--bg-surface); }
      .unknown-label { color: var(--does-not-exist); background: #fff; }
    `
    const results = extractCssBundle([
      { filePath: "tokens.css", source: tokens },
      { filePath: "components.css", source: components },
    ])
    const checks = results[1]!.contrastChecks
    expect(checks.length).toBe(2)
    expect(checkContrast(checks[0]!).status).toBe("failed")
    expect(checkContrast(checks[1]!).status).toBe("proved")
  })

  it("extracts flashing @keyframes and reduced-motion rules for analyzeMotionFlash", () => {
    const css = `
      @keyframes strobe {
        0%, 25%, 50%, 75%, 100% { background-color: #000000; }
        12.5%, 37.5%, 62.5%, 87.5% { background-color: #ffffff; }
      }
      .alert-banner {
        animation: strobe 800ms linear infinite;
      }
      @media (prefers-reduced-motion: reduce) {
        .alert-banner { animation: none; }
      }
    `
    const res = extractCss(css, "motion.css")
    expect(res.motionChecks.length).toBe(1)
    const report = analyzeMotionFlash(res.motionChecks[0]!)
    expect(report.ok).toBe(false)
    expect(report.diagnostics.some((d) => d.ruleId === "screenproof/motion-flash-hz")).toBe(true)
  })

  it("detects fixed top header missing scroll-padding-top and min-width hints", () => {
    const css = `
      .topbar { position: fixed; top: 0; height: 64px; }
      .sidebar { min-width: 480px; }
    `
    const res = extractCss(css, "layout.css")
    expect(res.fixedHeaders.length).toBe(1)
    expect(res.fixedHeaders[0]?.hasScrollPaddingTop).toBe(false)
    expect(res.minWidthHints[0]?.minWidthPx).toBe(480)
    const obscured = checkFocusNotObscured(res.focusObscuredSpecs[0]!)
    expect(obscured.ok).toBe(false)
    expect(obscured.diagnostics.some((d) => d.ruleId === "screenproof/focus-obscured-top")).toBe(true)
  })
})

describe("extract/i18n", () => {
  it("flattens nested catalogs, preserves plurals, extracts t() calls, and catches missing keys", async () => {
    const flat = flattenLocaleObject({ nav: { home: "Home" }, items: { one: "1 item", other: "{count} items" } })
    expect(flat["nav.home"]).toBe("Home")
    expect(flat["items"]).toEqual({ one: "1 item", other: "{count} items" })

    const catalogs = extractI18nCatalogs([
      { filePath: "locales/en.json", content: JSON.stringify({ nav: { home: "Home", about: "About" } }) },
      { filePath: "locales/es.json", content: JSON.stringify({ nav: { home: "Inicio" } }) },
    ])
    const calls = await extractI18nCallSites({
      filePath: "Nav.tsx",
      source: `
        export const Nav = ({ t, i18n }: { t: (k: string) => string; i18n: { t: (k: string) => string } }) => (
          <>
            <a>{t("nav.home")}</a>
            <a>{i18n.t("nav.missing")}</a>
          </>
        )
      `,
    })
    expect(calls.map((c) => c.key)).toEqual(["nav.home", "nav.missing"])
    const report = verifyI18nCatalogs(buildI18nVerifyInput(catalogs, calls))
    expect(report.ok).toBe(false)
    expect(report.findings.some((f) => f.code === "missing-locale-key" && f.key === "nav.about")).toBe(true)
    expect(report.findings.some((f) => f.code === "missing-dynamic-key" && f.key === "nav.missing")).toBe(true)
  })
})

describe("extract/timing", () => {
  it("extracts leaking setInterval in useEffect and catches timer-leak via verifyTimedAutomaton", async () => {
    const source = `
      import { useEffect } from "react"
      export function Ticker() {
        useEffect(() => {
          setInterval(() => { console.warn("tick") }, 1000)
        }, [])
        return null
      }
    `
    const res = await extractTiming({ filePath: "Ticker.tsx", source })
    expect(res.automata.length).toBe(1)
    const report = verifyTimedAutomaton(res.automata[0]!.automaton, res.automata[0]!.properties)
    expect(report.ok).toBe(false)
    expect(report.findings.some((f) => f.code === "timer-leak")).toBe(true)
  })

  it("extracts SSE fetch with AbortController and catches missing epoch guard and passes when guarded", async () => {
    const leaky = `
      export async function streamBad(url: string) {
        const controller = new AbortController()
        const res = await fetch(url, { signal: controller.signal })
        const reader = res.body?.getReader()
        if (!reader) return
        controller.abort()
      }
    `
    const badRes = await extractTiming({ filePath: "sse-bad.ts", source: leaky })
    expect(badRes.sseFsms.length).toBe(1)
    const badReport = verifySseAbortFsm(badRes.sseFsms[0]!.spec)
    expect(badReport.ok).toBe(false)
    expect(badReport.findings.some((f) => f.code === "sse-stale-chunk-accepted")).toBe(true)

    const good = `
      export async function streamGood(url: string, epoch: number) {
        const controller = new AbortController()
        const res = await fetch(url, { signal: controller.signal })
        const reader = res.body?.getReader()
        if (!reader || epoch < 0) return
        controller.abort()
      }
    `
    const goodRes = await extractTiming({ filePath: "sse-good.ts", source: good })
    expect(goodRes.sseFsms.length).toBe(1)
    expect(verifySseAbortFsm(goodRes.sseFsms[0]!.spec).ok).toBe(true)
  })
})

describe("extract/focus", () => {
  it("detects focus trap and missing return target on modal without Escape/close handler", async () => {
    const bad = `
      export const BadModal = () => (
        <div role="dialog" aria-modal="true" aria-label="Confirm">
          <button>OK</button>
          <button>Later</button>
        </div>
      )
    `
    const graphs = await extractFocusGraphs({ filePath: "BadModal.tsx", source: bad })
    expect(graphs.length).toBe(1)
    const report = verifyFocusGraph(graphs[0]!.graph)
    expect(report.ok).toBe(false)
    expect(report.findings.some((f) => f.code === "focus-trap")).toBe(true)
    expect(report.findings.some((f) => f.code === "missing-return-target")).toBe(true)
  })

  it("passes native <dialog> with close button and Escape support", async () => {
    const good = `
      export const GoodDialog = ({ onClose }: { onClose: () => void }) => (
        <dialog aria-label="Settings" onCancel={onClose}>
          <input autoFocus />
          <button onClick={onClose}>Close</button>
        </dialog>
      )
    `
    const graphs = await extractFocusGraphs({ filePath: "GoodDialog.tsx", source: good })
    expect(graphs.length).toBe(1)
    const report = verifyFocusGraph(graphs[0]!.graph)
    expect(report.ok).toBe(true)
  })
})

describe("extract/effect-ui", () => {
  it("returns empty for files not importing effect", async () => {
    const res = await extractEffectUi({ filePath: "plain.ts", source: `export const add = (a: number, b: number) => a + b` })
    expect(res.importsEffect).toBe(false)
    expect(res.hazards).toEqual([])
  })

  it("checks Effect runtime dependencies and owned stream cleanup without inventing an EffectUiSpec", async () => {
    const source = `
      import { Context, Effect, Layer, Schema, Stream } from "effect"
      class AuthError extends Schema.TaggedErrorClass<AuthError>()("AuthError", { reason: Schema.String }) {}
      class SmallDb extends Context.Service<SmallDb, { id: string }>()("SmallDb") {}
      const listener = () => {}
      export const builtin = (target: EventTarget) => Stream.fromEventListener(target, "message").pipe(Stream.runDrain)
      export const guarded = (target: EventTarget) => Stream.callback(() =>
        Effect.acquireRelease(
          Effect.sync(() => target.addEventListener("message", listener)),
          () => Effect.sync(() => target.removeEventListener("message", listener))
        )).pipe(Stream.runDrain)
      export const unguarded = (target: EventTarget) => Stream.callback(() =>
        Effect.sync(() => target.addEventListener("message", listener))).pipe(Stream.runDrain)
      const program = Effect.gen(function* () { return yield* SmallDb })
      const missing = () => Effect.runPromise(program)
      const provided = () => Effect.runPromise(program.pipe(Effect.provide(Layer.succeed(SmallDb, { id: "ok" }))))
      const opaque = () => Effect.runPromise(Effect.gen(function* () { return yield* Unbound }))
    `
    const res = await extractEffectUi({ filePath: "app-effect.ts", source })
    expect(res.importsEffect).toBe(true)
    expect(res.hazards.map((h) => [h.code, h.name])).toEqual([
      ["unguarded-stream", "unguarded"],
      ["missing-layer-dependency", "SmallDb"],
    ])
    expect(res.incomplete?.some((reason) => reason.includes("Unbound"))).toBe(true)
    expect(res.spec).toBeUndefined()
  })

  it("extractTiming handles pre-parsed SourceFiles with setParentNodes=false without crashing", async () => {
    const ts = await import("typescript")
    const source = `
      export function poll(retryCount: number, controller: AbortController) {
        if (retryCount < 3) {
          setTimeout(() => controller.abort(), 500)
        }
        return fetch("/api", { signal: controller.signal })
      }
    `
    const sf = ts.createSourceFile("poll.ts", source, ts.ScriptTarget.ES2024, false, ts.ScriptKind.TS)
    const res = await extractTiming({ filePath: "poll.ts", source, ts, sourceFile: sf })
    expect(Array.isArray(res.automata)).toBe(true)
  })

  it("regression: skips .worktrees/android Gradle app and retains overlapping Expo Router groups", () => {
    const routes = extractFileSystemRoutes([
      "mobile/app/(tabs)/(home)/index.tsx",
      "mobile/app/(tabs)/(profile)/index.tsx",
      "mobile/app/(tabs)/(profile)/post/[id].tsx",
      "mobile/app/(detail)/post/[id].tsx",
      ".worktrees/feature/mobile/app/index.tsx",
      "mobile/android/app/src/main.ts",
    ])
    expect(verifyRouteTable(routes.routeTable).findings.filter((f) => f.code === "duplicate-route")).toHaveLength(2)
  })

  it("regression: recognizes module-level clearInterval on singleton ticker and ignores non-SSE request body option", async () => {
    const ticker = `
      let timer: ReturnType<typeof setInterval> | null = null
      export function start() { if (!timer) timer = setInterval(() => {}, 1000) }
      export function stop() { if (timer) { clearInterval(timer); timer = null } }
    `
    const tRes = await extractTiming({ filePath: "ticker.ts", source: ticker })
    expect(tRes.automata.some((a) => a.automaton.locations.some((l) => l.isCleanup && (l.activeTimers?.length ?? 0) > 0))).toBe(false)

    const rpc = `
      export async function send(url: string, init: any) {
        const { stream, ...rest } = init
        const ac = new AbortController()
        return fetch(url, { ...rest, signal: ac.signal, headers: rest.body ? { "content-type": "application/json" } : {} })
      }
    `
    const rRes = await extractTiming({ filePath: "rpc.ts", source: rpc })
    expect(rRes.sseFsms).toHaveLength(0)
  })

  it("regression: verifySignalSource ignores property-access names, object keys, cross-function scope, and local shadows", async () => {
    const { verifySignalSource } = await import("../src/verify/signals/index")
    const code = `
      function A(props: any, ctx: any) {
        const isDisabled = createMemo(() => props.disabled || ctx.isDisabled() || false)
        const dataset = createMemo(() => ({ ...ctx.dataset(), "data-disabled": isDisabled() ? "" : undefined }))
        const defaultValue = createMemo(() => {
          let defaultValue = props.defaultValue
          return defaultValue ?? ""
        })
        return { isDisabled, dataset, defaultValue }
      }
      function B(props: any) {
        const value = createMemo(() => props.value)
        const [color, setColor] = createSignal(0)
        const other = createMemo(() => { const colorSpace = color(); return colorSpace })
        const colorSpace = createMemo(() => other())
        return { value, setColor, colorSpace }
      }
    `
    const res = await verifySignalSource(code, { fileName: "solid-fp.tsx" })
    expect(res.report.findings).toHaveLength(0)
  })
})
