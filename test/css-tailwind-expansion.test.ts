// Paired regressions for Tailwind candidate expansion, arbitrary/inline var() reads, and built-dist tsrs/ast guards.
import { afterAll, describe, expect, test } from "bun:test"
import { spawnSync } from "node:child_process"
import { mkdtempSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join, resolve } from "node:path"
import { defineConfig } from "../src/kernel/define"
import { runRules } from "../src/kernel/runner"
import { hasTailwindPackage } from "../src/lang/tailwind/compile"
import { makeCssMarkupPlugin } from "../src/plugins/css-markup"
import { runZ3Smt2 } from "../src/verify/smt"

const tempDirs: string[] = []
afterAll(() => {
  for (const dir of tempDirs) rmSync(dir, { recursive: true, force: true })
})

const makeTempDir = (prefix: string): string => {
  const dir = mkdtempSync(join(tmpdir(), prefix))
  tempDirs.push(dir)
  return dir
}

const check = async (rule: string, files: Readonly<Record<string, string>>, rootDir = makeTempDir("sp-tw-exp-"), severity: "error" | "warn" = "error") =>
  await runRules({
    target: "tailwind-expansion fixture",
    project: { rootDir, files: Object.keys(files), mode: "app", readFile: (file) => files[file] },
    config: defineConfig({ extends: [], rules: { [rule]: severity } }),
    builtInPlugins: [makeCssMarkupPlugin(runZ3Smt2)],
  })

describe("Tailwind candidate expansion for css/undefined-class", () => {
  test("expands standard utilities on Tailwind v4 with @plugin and no local node_modules", async () => {
    const res = await check("css/undefined-class", {
      "globals.css": `@import "tailwindcss";\n@plugin "tailwindcss-animate";`,
      "App.tsx": `export const App = () => <div className="my-3 flex flex-shrink items-center h-full custom-plugin-only">Hi</div>`,
    })
    const msgs = res.findings.map((f) => f.message)
    for (const util of ["my-3", "flex", "flex-shrink", "items-center", "h-full"]) {
      expect(msgs.some((m) => m.includes(`'${util}'`))).toBe(false)
    }
    expect(res.findings.some((f) => f.severity === "error" || f.severity === "warning")).toBe(false)
    expect(res.findings).toContainEqual(
      expect.objectContaining({
        code: "css/undefined-class",
        severity: "inconclusive",
        level: "unverified",
        message: expect.stringContaining("'custom-plugin-only'"),
      })
    )
  })

  test("expands standard utilities on Tailwind v3 with no local node_modules", async () => {
    const res = await check("css/undefined-class", {
      "package.json": JSON.stringify({ devDependencies: { tailwindcss: "^3.4.4" } }),
      "styles/globals.css": `@tailwind base;\n@tailwind components;\n@tailwind utilities;`,
      "App.tsx": `export const App = () => <div className="my-3 flex flex-shrink items-center h-full dub-v3-custom">Hi</div>`,
    })
    const msgs = res.findings.map((f) => f.message)
    for (const util of ["my-3", "flex", "flex-shrink", "items-center", "h-full"]) {
      expect(msgs.some((m) => m.includes(`'${util}'`))).toBe(false)
    }
    expect(res.findings.some((f) => f.severity === "error" || f.severity === "warning")).toBe(false)
    expect(res.findings).toContainEqual(
      expect.objectContaining({
        code: "css/undefined-class",
        severity: "inconclusive",
        level: "unverified",
        message: expect.stringContaining("'dub-v3-custom'"),
      })
    )
  })

  test("expands standard utilities when globals.css is absent but package.json declares tailwindcss", async () => {
    const res = await check("css/undefined-class", {
      "package.json": JSON.stringify({ dependencies: { tailwindcss: "^4.1.0" } }),
      "App.tsx": `export const App = () => <div className="my-3 flex items-center h-full">Hi</div>`,
    })
    expect(res.findings).toEqual([])
    expect(res.trustBoundary.some((t) => t.surface === "tailwindcss")).toBe(true)
  })

  test("expands standard utilities when Tailwind v4 entry fails due to a missing @import (immich-web pattern)", async () => {
    const res = await check("css/undefined-class", {
      "app.css": `@import "tailwindcss";\n@import "@missing-pkg/theme.css";`,
      "Card.svelte": `<div class="flex w-full items-center text-start missing-theme-class">Hi</div>`,
    })
    const msgs = res.findings.map((f) => f.message)
    for (const util of ["flex", "w-full", "items-center", "text-start"]) {
      expect(msgs.some((m) => m.includes(`'${util}'`))).toBe(false)
    }
    expect(res.findings).toContainEqual(
      expect.objectContaining({
        code: "css/undefined-class",
        severity: "inconclusive",
        level: "unverified",
        message: expect.stringContaining("'missing-theme-class'"),
      })
    )
  })

  test("preserves error verdict for bogus classes in non-Tailwind projects and invariance under renaming", async () => {
    const bad = await check("css/undefined-class", {
      "a.css": `.card { color: black; }`,
      "App.tsx": `export const App = () => <div className="card totally-bogus-class">Hi</div>`,
    })
    expect(bad.findings).toContainEqual(
      expect.objectContaining({
        code: "css/undefined-class",
        severity: "error",
        level: "static-ir-proved",
        message: expect.stringContaining("totally-bogus-class"),
      })
    )

    const good1 = await check("css/undefined-class", {
      "a.css": `.card { color: black; }`,
      "App.tsx": `export const App = () => <div className="card">Hi</div>`,
    })
    const good2 = await check("css/undefined-class", {
      "a.css": `.panel-v2 { color: black; }`,
      "App.tsx": `export const App = () => <div className="panel-v2">Hi</div>`,
    })
    expect(good1.findings).toEqual([])
    expect(good2.findings).toEqual([])
    expect(good1.proved.some((p) => p.ruleId === "css/undefined-class")).toBe(true)
  })
})

describe("css/custom-property-mismatch with Tailwind arbitrary classes and inline styles", () => {
  test("recognizes custom properties read via Tailwind arbitrary class and inline style template literals", async () => {
    const res = await check(
      "css/custom-property-mismatch",
      {
        "globals.css": `@import "tailwindcss";\n@plugin "tailwindcss-animate";`,
        "Stats.tsx": [
          `export const Stats = ({ n, x, extra }: { n: number; x: number; extra: string }) => (`,
          `  <div`,
          `    className="grid grid-cols-[repeat(var(--cols),minmax(0,1fr))] translate-y-[var(--y)]"`,
          `    style={{ "--cols": n, "--y": "4px" } as any}`,
          `  >`,
          `    <div`,
          `      onClick={(e) => { e.currentTarget.style.setProperty("--mx", String(x)); e.currentTarget.style.setProperty("--dy", String(x)) }}`,
          `      style={{ transform: \`rotateY(clamp(-20deg, calc(var(--mx, 0.5) * 4deg), 20deg)) translateY(calc(var(--dy, 0px) + \${extra}))\` }}`,
          `    />`,
          `  </div>`,
          `)`,
        ].join("\n"),
      },
      undefined,
      "warn"
    )
    expect(res.findings.some((f) => f.severity === "error" || f.severity === "warning")).toBe(false)
    for (const prop of ["--cols", "--y", "--mx", "--dy"]) {
      expect(res.findings.some((f) => f.message.includes(prop))).toBe(false)
    }
    expect(res.findings).toEqual([
      expect.objectContaining({
        code: "css/custom-property-mismatch",
        severity: "inconclusive",
        level: "unverified",
        location: "globals.css:1",
      }),
    ])
  })

  test("reports inconclusive for unread custom property on incomplete Tailwind project, warning on closed non-Tailwind project", async () => {
    const tw = await check(
      "css/custom-property-mismatch",
      {
        "globals.css": `@import "tailwindcss";\n@plugin "tailwindcss-animate";`,
        "Box.tsx": `export const Box = () => <div style={{ "--external-offset": "10px" } as any} />`,
      },
      undefined,
      "warn"
    )
    expect(tw.findings).toContainEqual(
      expect.objectContaining({
        code: "css/custom-property-mismatch",
        severity: "inconclusive",
        level: "unverified",
        message: expect.stringContaining("'--external-offset'"),
      })
    )
    expect(tw.findings.some((f) => f.severity === "warning" || f.severity === "error")).toBe(false)

    const plain = await check(
      "css/custom-property-mismatch",
      {
        "a.css": `.box { color: black; }`,
        "Box.tsx": `export const Box = () => <div className="box" style={{ "--truly-unread": "10px" } as any} />`,
      },
      undefined,
      "warn"
    )
    expect(plain.findings).toContainEqual(
      expect.objectContaining({
        code: "css/custom-property-mismatch",
        severity: "warning",
        level: "static-ir-proved",
        message: expect.stringContaining("'--truly-unread'"),
      })
    )
  })
})

describe("hasTailwindPackage helper", () => {
  test("detects tailwindcss in dependencies or devDependencies and rejects invalid or non-Tailwind manifests", () => {
    expect(hasTailwindPackage((p) => (p === "package.json" ? '{"dependencies":{"tailwindcss":"4.0.0"}}' : undefined), ["package.json"])).toBe(true)
    expect(hasTailwindPackage((p) => (p === "apps/web/package.json" ? '{"devDependencies":{"tailwindcss":"^3.4.4"}}' : undefined), ["apps/web/package.json"])).toBe(true)
    expect(hasTailwindPackage((p) => (p === "package.json" ? '{"dependencies":{"react":"19.0.0"}}' : undefined), ["package.json"])).toBe(false)
    expect(hasTailwindPackage((p) => (p === "package.json" ? "{bad json" : undefined), ["package.json"])).toBe(false)
    expect(hasTailwindPackage(() => undefined, ["index.html"])).toBe(false)
  })
})

describe("built dist/ tsrs/ast facade-bug regression", () => {
  test("built CLI handles Tailwind candidates with JSX text and template literals without crashing", () => {
    const dir = makeTempDir("sp-dist-tw-")
    writeFileSync(join(dir, "globals.css"), `@import "tailwindcss";\n@plugin "missing-plugin";\n`)
    writeFileSync(
      join(dir, "App.tsx"),
      [`export const App = ({ id }: { id: string }) => {`, `  const cls = \`flex items-center \${id} gap-2\``, `  return <div className={cls}>hello world</div>`, `}`].join("\n")
    )
    const cli = resolve(import.meta.dir, "../dist/bin/screenproof.mjs")
    const res = spawnSync("bun", [cli, "check", dir, "--profile", "all", "--rule", "css/undefined-class", "--no-deep", "--no-fuzz", "--no-cache", "--format", "json"], {
      encoding: "utf8",
      timeout: 60_000,
    })
    expect(res.status).toBe(0)
    const parsed = JSON.parse(res.stdout) as { readonly findings: readonly { readonly message: string; readonly severity: string }[] }
    expect(parsed.findings.some((f) => f.message.includes("isJsxText") || f.message.includes("isTemplateHead") || f.message.includes("isTemplateTail"))).toBe(false)
    expect(parsed.findings.some((f) => f.severity === "error" || f.severity === "warning")).toBe(false)
  })
})
