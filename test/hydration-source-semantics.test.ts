import { expect, test } from "bun:test"
import { verifyHydration } from "../src/verify/hydration/index"

const solver = process.env.SCREENPROOF_TEST_Z3

test("hydration composes imported child props and helper aliases before comparing actual text", async () => {
  const page = `import { Child as Banner } from "./child"
    export function Page({ enabled }: { enabled: boolean }) {
      return <main><Banner show={enabled} /></main>
    }`
  const child = `import { read as getValue } from "./counter"
    export const Child = ({ show }: { show: boolean }) => {
      const result = getValue()
      return <span>{show ? result : 0}</span>
    }`
  const counter = `const readClock = Date.now; export function read() { return readClock() }`
  const files = [
    { path: "src/page.tsx", code: page },
    { path: "src/child.tsx", code: child },
    { path: "src/counter.ts", code: counter },
  ]
  const bad = await verifyHydration(page, { fileName: files[0]!.path, projectFiles: files, z3Path: solver })
  expect(bad.ok).toBe(false)
  expect(bad.inconclusive).toEqual([])
  expect(bad.proved).toEqual([])
  expect(bad.findings).toEqual([
    expect.objectContaining({
      code: "hydration-clock-mismatch",
      file: "src/counter.ts",
      line: 1,
      level: "smt-proved",
      counterexample: expect.stringContaining("Page.props.enabled=true"),
    }),
  ])
  expect(bad.smtQuery).toContain("env_ssr.Date.now")
  expect(bad.smtQuery).toContain("env_csr.Date.now")
  expect(bad.smtQuery).toContain("(not (= ")
  expect(bad.receipts.every((receipt) => receipt.ruleId === "core/hydration-proof")).toBe(true)

  const stableChild = child.replace("show ? result : 0", "show ? result * 0 : 0")
  const safe = await verifyHydration(page, {
    fileName: files[0]!.path,
    projectFiles: [files[0]!, { ...files[1]!, code: stableChild }, files[2]!],
    z3Path: solver,
  })
  expect(safe.ok).toBe(true)
  expect(safe.findings).toEqual([])
  expect(safe.proved).toEqual([expect.objectContaining({ ruleId: "core/hydration-proof", subject: "src/page.tsx:Page", level: "static-ir-proved" })])

  const render = (enabled: boolean, time: number) => `<main><span>${enabled ? time : 0}</span></main>`
  expect(render(true, 0)).not.toBe(render(true, 1))
  expect(render(false, 0)).toBe(render(false, 1))
})

test("SSR browser conditions only report differing reachable output and compare host attributes", async () => {
  const safe = await verifyHydration(
    `
    export function Page() {
      const onClient = typeof window !== "undefined"
      if (onClient) return <main title="same">ok</main>
      return <main title="same">ok</main>
    }
  `,
    { z3Path: solver }
  )
  expect(safe.ok).toBe(true)
  expect(safe.findings).toEqual([])
  expect(safe.proved[0]?.level).toBe("static-ir-proved")
  const bad = await verifyHydration(
    `
    export function Page() {
      const onClient = typeof window !== "undefined"
      if (onClient) return <main title="client">ok</main>
      return <main title="server">ok</main>
    }
  `,
    { z3Path: solver }
  )
  expect(bad.findings).toEqual([
    expect.objectContaining({
      code: "hydration-env-branch",
      level: "static-ir-proved",
      counterexample: expect.stringContaining('SSR "server", CSR "client"'),
    }),
  ])
})

test("scope excludes effect bodies and suppression affects only immediate host text and attributes", async () => {
  const hidden = await verifyHydration(
    `
    import { useEffect as effect } from "react"
    export function Widget() {
      effect(() => { document.title = String(Date.now()) }, [])
      return <div suppressHydrationWarning title={String(Date.now())}>{Math.random()}<time>{Date.now()}</time></div>
    }
  `,
    { z3Path: solver }
  )
  expect(hidden.inconclusive).toEqual([])
  expect(hidden.findings.map((f) => f.code)).toEqual(["hydration-clock-mismatch"])
  expect(hidden.suppressedFindings.map((f) => f.code).sort()).toEqual(["hydration-clock-mismatch", "hydration-random-mismatch"])
  const falseSuppression = await verifyHydration(`export const Widget = () => <time suppressHydrationWarning={false}>{Date.now()}</time>`, { z3Path: solver })
  expect(falseSuppression.findings[0]?.code).toBe("hydration-clock-mismatch")
  expect(falseSuppression.suppressedFindings).toEqual([])
})

test("reports browser parser insertion through an imported child and ignores unreachable nesting", async () => {
  const page = `import { Row as R } from "./row"; export const Page = () => <table><R /></table>`
  const row = `export function Row() { return <tr><td>answer</td></tr> }`
  const opts = { fileName: "page.tsx", projectFiles: [{ path: "row.tsx", code: row }], z3Path: solver }
  const bad = await verifyHydration(page, opts)
  expect(bad.findings).toEqual([
    expect.objectContaining({
      code: "hydration-invalid-html-nesting",
      file: "row.tsx",
      level: "static-ir-proved",
      counterexample: expect.stringContaining("insert <tbody>"),
    }),
  ])
  const safe = await verifyHydration(page.replace("<R />", "<tbody><R /></tbody>"), opts)
  expect(safe.ok).toBe(true)
  const dead = await verifyHydration(`export function Page() { if (false) return <p><div /></p>; return <p>ok</p> }`, { z3Path: solver })
  expect(dead.ok).toBe(true)
})

test("unavailable engine and unresolved child cannot be hidden by a proved sibling", async () => {
  const source = `export const Safe = () => <div>ok</div>
    export const Unsafe = () => <div>{Date.now()}</div>
    export const Missing = () => <ExternalWidget />
  `
  const mixed = await verifyHydration(source, { z3Path: "/screenproof-test-missing-z3", flagUnknownExternalCalls: false })
  expect(mixed.ok).toBe(false)
  expect(mixed.proved.map((proof) => proof.subject)).toEqual(["component.tsx:Safe"])
  expect(mixed.findings).toEqual([])
  expect(mixed.inconclusive.map((item) => item.subject).sort()).toEqual(["component.tsx:Missing", "component.tsx:Unsafe"])
})

test("shared prop path conditions discharge aliases and impossible clock branches", async () => {
  const safe = await verifyHydration(
    `
    export function Page({ enabled }: { enabled: boolean }) {
      const getTime = Date.now
      if (enabled && getTime() < -8640000000000000) return <div>changed</div>
      return <div>same</div>
    }
  `,
    { z3Path: solver }
  )
  expect(safe.ok).toBe(true)
  expect(safe.proved[0]?.level).toBe("smt-proved")
  expect(safe.queries.some((query) => query.result === "unsat" && query.query.includes("8640000000000000"))).toBe(true)
})

test("module statements, namespace import aliases, and captured writes feed the render", async () => {
  const page = `import * as widgets from "./widget"; export const Page = () => <widgets.View />`
  const widget = `
    let output = "initial"
    function prepare() { if (typeof window === "object") output = "client" }
    const initialized = prepare()
    export const View = () => { return <div>{output}</div> }
  `
  const bad = await verifyHydration(page, { fileName: "page.tsx", projectFiles: [{ path: "widget.tsx", code: widget }], z3Path: solver })
  expect(bad.inconclusive).toEqual([])
  expect(bad.findings[0]).toEqual(
    expect.objectContaining({
      code: "hydration-env-branch",
      file: "widget.tsx",
      counterexample: expect.stringContaining('CSR "client"'),
    })
  )
})

test("portable hydration retains bounded replay without attaching an SMT receipt", async () => {
  const portable = await import("../src/verify/hydration/portable")
  const code = `export const Timer = () => <time>{Date.now()}</time>`
  const checked = await portable.verifyHydration(code)
  expect(checked.proofLevel).toBe("bounded-model-checked")
  expect(checked.findings).toEqual([expect.objectContaining({ code: "hydration-clock-mismatch", level: "bounded-model-checked" })])
  expect(checked.receipts).toEqual([])
  const forged = await portable.verifyHydration(code, {
    runZ3Smt2: async (query) => ({
      assertionCount: query.split("\n").filter((line) => line.startsWith("(assert")).length,
      durationMs: 1,
      solverVersionTag: "fake",
      status: "unsat",
    }),
  })
  expect(forged.ok).toBe(false)
  expect(forged.proved).toEqual([])
  expect(forged.inconclusive[0]?.reason).toContain("lacks evidence")
})

test("candidate discovery skips non-render exports and follows a local JSX-returning helper in the graph", async () => {
  const helpers = `export function MakeCalendar(): number { return Date.now() }
    export const HtmlShape = () => 1`
  const ignored = await verifyHydration(helpers, { fileName: "functions.ts", z3Path: solver })
  expect(ignored.proved).toEqual([])
  expect(ignored.inconclusive).toEqual([])
  const root = `import { construct } from "./child"; export function Page() { return construct() }`
  const result = await verifyHydration(root, {
    fileName: "page.ts",
    projectFiles: [{ path: "child.tsx", code: `export function construct() { return <time>{Date.now()}</time> }` }],
    z3Path: solver,
  })
  expect(result.findings[0]).toEqual(expect.objectContaining({ code: "hydration-clock-mismatch", subject: "page.ts:Page", file: "child.tsx" }))
})

test("replays the reported clock witness through the original TypeScript and JSX semantics", async () => {
  const ts = await import("typescript")
  const source = `export function Panel({ show }: { show: boolean }) {
    const read = Date.now
    const list = show ? [read()] : [0]
    return <section><time>{list[0]}</time></section>
  }`
  const analyzed = await verifyHydration(source, { z3Path: solver })
  expect(analyzed.findings[0]?.level).toBe("smt-proved")
  const example = analyzed.findings[0]?.counterexample ?? ""
  const displayed = /SSR "(-?\d+)", CSR "(-?\d+)"/.exec(example)
  expect(displayed).not.toBeNull()
  const compiled = ts.transpileModule(source, {
    compilerOptions: { module: ts.ModuleKind.CommonJS, jsx: ts.JsxEmit.React, jsxFactory: "host", target: ts.ScriptTarget.ES2022 },
    fileName: "panel.tsx",
  }).outputText
  const run = new Function("exports", "Date", "host", compiled)
  const replay = (time: number): string => {
    const api: { Panel?: (props: { show: boolean }) => string } = {}
    const host = (name: string, _props: unknown, ...children: unknown[]) => `<${name}>${children.join("")}</${name}>`
    run(api, { now: () => time }, host)
    return api.Panel!({ show: true })
  }
  expect(replay(Number(displayed![1]))).toBe(`<section><time>${displayed![1]}</time></section>`)
  expect(replay(Number(displayed![2]))).toBe(`<section><time>${displayed![2]}</time></section>`)
  expect(displayed![1]).not.toBe(displayed![2])
})
