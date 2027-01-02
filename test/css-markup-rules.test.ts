// Regression tests for the 5 CSS + markup rules through the public `runRules` entry point.
import { describe, expect, test } from "bun:test"
import { resolve } from "node:path"
import { defineConfig } from "../src/kernel/define"
import { runRules } from "../src/kernel/runner"
import { makeCssMarkupPlugin } from "../src/plugins/css-markup"
import { runZ3Smt2 } from "../src/verify/smt"

const rootDir = resolve(import.meta.dir, "..")

const check = async (rule: string, files: Readonly<Record<string, string>>, options?: { readonly solve?: typeof runZ3Smt2 | undefined; readonly severity?: "error" | "warn" }) =>
  await runRules({
    target: "css-markup fixture",
    project: { rootDir, files: Object.keys(files), mode: "app", readFile: (file) => files[file] },
    config: defineConfig({ extends: [], rules: { [rule]: options?.severity ?? "error" } }),
    builtInPlugins: [makeCssMarkupPlugin(options !== undefined && "solve" in options ? options.solve : runZ3Smt2)],
  })

describe("css/target-size", () => {
  test("fails when a button renders smaller than 24x24 CSS px", async () => {
    const res = await check("css/target-size", {
      "index.html": `<!doctype html><html><head><link rel="stylesheet" href="a.css"></head><body><button class="tiny">x</button></body></html>`,
      "a.css": `.tiny { width: 16px; height: 16px; }`,
    })
    expect(res.findings.some((f) => f.severity === "error" && f.level === "smt-proved")).toBe(true)
  })

  test("passes when a button meets 24x24 CSS px and is invariant under renaming", async () => {
    const r1 = await check("css/target-size", {
      "index.html": `<!doctype html><html><head><link rel="stylesheet" href="a.css"></head><body><button class="ok">Go</button></body></html>`,
      "a.css": `.ok { width: 44px; height: 32px; }`,
    })
    const r2 = await check("css/target-size", {
      "index.html": `<!doctype html><html><head><link rel="stylesheet" href="a.css"></head><body><button class="renamed-btn">Go</button></body></html>`,
      "a.css": `.renamed-btn { min-width: 2rem; min-height: 1.5rem; }`,
    })
    expect(r1.findings).toEqual([])
    expect(r1.proved.some((p) => p.ruleId === "css/target-size" && p.level === "smt-proved")).toBe(true)
    expect(r2.findings).toEqual([])
    expect(r2.proved.some((p) => p.ruleId === "css/target-size" && p.level === "smt-proved")).toBe(true)
  })

  test("exempts inline anchor links (WCAG 2.5.8)", async () => {
    const res = await check("css/target-size", {
      "index.html": `<!doctype html><html><head><link rel="stylesheet" href="a.css"></head><body><p>Read <a href="/docs">docs</a></p></body></html>`,
      "a.css": `a { font-size: 14px; }`,
    })
    expect(res.findings).toEqual([])
  })

  test("reports inconclusive when size uses percentages or Z3 is unavailable", async () => {
    const pct = await check("css/target-size", {
      "index.html": `<!doctype html><html><head><link rel="stylesheet" href="a.css"></head><body><button class="pct">x</button></body></html>`,
      "a.css": `.pct { width: 50%; height: 50%; }`,
    })
    expect(pct.findings.some((f) => f.severity === "inconclusive" && f.level === "unverified")).toBe(true)

    const noSolver = await check(
      "css/target-size",
      {
        "index.html": `<!doctype html><html><head><link rel="stylesheet" href="a.css"></head><body><button class="tiny">x</button></body></html>`,
        "a.css": `.tiny { width: 16px; height: 16px; }`,
      },
      { solve: undefined }
    )
    expect(noSolver.findings.some((f) => f.severity === "inconclusive" && f.level === "unverified")).toBe(true)
  })
})

describe("css/text-spacing-clip", () => {
  test("fails when fixed height with overflow hidden clips text under 1.4.12 / 1.4.4", async () => {
    const res = await check("css/text-spacing-clip", {
      "index.html": `<!doctype html><html><head><link rel="stylesheet" href="a.css"></head><body><div class="box">Hello world</div></body></html>`,
      "a.css": `.box { font-size: 16px; height: 18px; overflow: hidden; }`,
    })
    expect(res.findings.some((f) => f.severity === "error" && f.level === "smt-proved")).toBe(true)
  })

  test("passes when height accommodates 200% resize and 1.5x line-height, or overflow is visible", async () => {
    const safe = await check("css/text-spacing-clip", {
      "index.html": `<!doctype html><html><head><link rel="stylesheet" href="a.css"></head><body><div class="box">Hello world</div></body></html>`,
      "a.css": `.box { font-size: 16px; line-height: 1.2; height: 48px; overflow: hidden; }`,
    })
    expect(safe.findings).toEqual([])
    expect(safe.proved.some((p) => p.ruleId === "css/text-spacing-clip" && p.level === "smt-proved")).toBe(true)

    const visible = await check("css/text-spacing-clip", {
      "index.html": `<!doctype html><html><head><link rel="stylesheet" href="a.css"></head><body><div class="box">Hello world</div></body></html>`,
      "a.css": `.box { font-size: 16px; height: 18px; overflow: visible; }`,
    })
    expect(visible.findings).toEqual([])
  })

  test("reports inconclusive when clipping container height depends on percentage", async () => {
    const res = await check("css/text-spacing-clip", {
      "index.html": `<!doctype html><html><head><link rel="stylesheet" href="a.css"></head><body><div class="box">Hello</div></body></html>`,
      "a.css": `.box { font-size: 16px; height: 50%; overflow: clip; }`,
    })
    expect(res.findings.some((f) => f.severity === "inconclusive" && f.level === "unverified")).toBe(true)
  })
})

describe("css/orientation-lock", () => {
  test("fails when portrait media query hides main content or rotates viewport", async () => {
    const hidden = await check("css/orientation-lock", {
      "index.html": `<!doctype html><html><head><link rel="stylesheet" href="a.css"></head><body><main>App</main></body></html>`,
      "a.css": `@media (orientation: portrait) { main { display: none; } }`,
    })
    expect(hidden.findings.some((f) => f.severity === "error" && f.level === "smt-proved")).toBe(true)

    const rotated = await check("css/orientation-lock", {
      "index.html": `<!doctype html><html><head><link rel="stylesheet" href="a.css"></head><body><div id="app">App</div></body></html>`,
      "a.css": `@media (orientation: landscape) { #app { transform: rotate(90deg); } }`,
    })
    expect(rotated.findings.some((f) => f.severity === "error" && f.level === "smt-proved")).toBe(true)
  })

  test("passes when orientation media query does not hide or rotate main content", async () => {
    const res = await check("css/orientation-lock", {
      "index.html": `<!doctype html><html><head><link rel="stylesheet" href="a.css"></head><body><main>App</main><div class="hint">Rotate</div></body></html>`,
      "a.css": `@media (orientation: landscape) { main { display: grid; } .hint { display: none; } }`,
    })
    expect(res.findings).toEqual([])
  })

  test("reports inconclusive when a stylesheet fails to parse (Sass error)", async () => {
    const res = await check("css/orientation-lock", {
      "index.html": `<!doctype html><html><head><link rel="stylesheet" href="a.scss"></head><body><main>App</main></body></html>`,
      "a.scss": `@media (orientation: portrait) { main { color: $missing; } }`,
    })
    expect(res.findings.some((f) => f.severity === "inconclusive")).toBe(true)
  })
})

describe("css/container-no-ancestor", () => {
  test("fails when a @container rule matches an element with no container ancestor", async () => {
    const res = await check("css/container-no-ancestor", {
      "index.html": `<!doctype html><html><head><link rel="stylesheet" href="a.css"></head><body><div class="card">Hi</div></body></html>`,
      "a.css": `@container (min-width: 400px) { .card { color: red; } }`,
    })
    expect(res.findings.some((f) => f.severity === "error" && f.level === "static-ir-proved")).toBe(true)
  })

  test("passes when an ancestor declares matching container-type and container-name", async () => {
    const res = await check("css/container-no-ancestor", {
      "index.html": `<!doctype html><html><head><link rel="stylesheet" href="a.css"></head><body><section class="wrap"><div class="card">Hi</div></section></body></html>`,
      "a.css": `.wrap { container: sidebar / inline-size; } @container sidebar (min-width: 400px) { .card { color: red; } }`,
    })
    expect(res.findings).toEqual([])
    expect(res.proved.some((p) => p.ruleId === "css/container-no-ancestor")).toBe(true)
  })

  test("reports inconclusive when ancestry is open (detached component)", async () => {
    const res = await check("css/container-no-ancestor", {
      "Card.tsx": `export const Card = () => <div className="card">Hi</div>`,
      "a.css": `@container (min-width: 400px) { .card { color: red; } }`,
    })
    expect(res.findings.some((f) => f.severity === "inconclusive" && f.level === "unverified")).toBe(true)
    expect(res.findings.some((f) => f.severity === "error")).toBe(false)
  })
})

describe("css/sticky-clipped", () => {
  test("fails on overflow hidden/clip ancestor and warns on overflow auto/scroll ancestor", async () => {
    const hidden = await check("css/sticky-clipped", {
      "index.html": `<!doctype html><html><head><link rel="stylesheet" href="a.css"></head><body><div class="outer"><header class="bar">Top</header></div></body></html>`,
      "a.css": `.outer { overflow: hidden; } .bar { position: sticky; top: 0; }`,
    })
    expect(hidden.findings.some((f) => f.severity === "error" && f.level === "static-ir-proved")).toBe(true)

    const auto = await check(
      "css/sticky-clipped",
      {
        "index.html": `<!doctype html><html><head><link rel="stylesheet" href="a.css"></head><body><div class="outer"><header class="bar">Top</header></div></body></html>`,
        "a.css": `.outer { overflow-y: auto; } .bar { position: sticky; top: 0; }`,
      },
      { severity: "warn" }
    )
    expect(auto.findings.some((f) => f.severity === "warning" && f.level === "static-ir-proved")).toBe(true)
  })

  test("passes when no ancestor clips sticky element", async () => {
    const res = await check("css/sticky-clipped", {
      "index.html": `<!doctype html><html><head><link rel="stylesheet" href="a.css"></head><body><div class="outer"><header class="bar">Top</header></div></body></html>`,
      "a.css": `.outer { overflow: visible; } .bar { position: sticky; top: 0; }`,
    })
    expect(res.findings).toEqual([])
    expect(res.proved.some((p) => p.ruleId === "css/sticky-clipped")).toBe(true)
  })

  test("reports inconclusive when sticky element ancestry is open", async () => {
    const res = await check("css/sticky-clipped", {
      "Header.tsx": `export const Header = () => <header className="bar">Top</header>`,
      "a.css": `.bar { position: sticky; top: 0; }`,
    })
    expect(res.findings.some((f) => f.severity === "inconclusive" && f.level === "unverified")).toBe(true)
    expect(res.findings.some((f) => f.severity === "error")).toBe(false)
  })
})
