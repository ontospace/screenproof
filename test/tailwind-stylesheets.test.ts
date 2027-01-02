import { afterAll, describe, expect, test } from "bun:test"
import { cpSync, mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join } from "node:path"
import { defineConfig } from "../src/kernel/define"
import { runRules } from "../src/kernel/runner"
import { a11yStrictPlugin } from "../src/plugins/a11y-strict"

const contrast = "a11y/contrast"
const reflow = "a11y/reflow"
const folders: string[] = []
afterAll(() => folders.forEach((folder) => rmSync(folder, { recursive: true, force: true })))

const project = (install: "v4" | "v3" | "none"): string => {
  const root = mkdtempSync(join(tmpdir(), "screenproof-tailwind-"))
  folders.push(root)
  const target = join(root, "node_modules/tailwindcss")
  if (install === "v4") cpSync(join(import.meta.dir, "../node_modules/tailwindcss"), target, { recursive: true, dereference: true })
  if (install === "v3") {
    mkdirSync(target, { recursive: true })
    writeFileSync(join(target, "package.json"), '{"name":"tailwindcss","version":"3.4.17"}')
  }
  return root
}

const check = async (files: Readonly<Record<string, string>>, rule: string, rootDir: string) =>
  runRules({
    target: "tailwind fixture",
    project: { rootDir, files: Object.keys(files), readFile: (path) => files[path] },
    config: defineConfig({ rules: { [rule]: "error" } }),
    builtInPlugins: [a11yStrictPlugin],
  })

const page = (body: string) => `<!doctype html><html><head><link rel="stylesheet" href="app.css"></head><body>${body}</body></html>`
/** Without preflight, the page has only the theme and the utilities. */
const sheet = (rest = "") => `@layer theme, utilities;\n@import "tailwindcss/theme.css" layer(theme);\n@import "tailwindcss/utilities.css" layer(utilities);\n${rest}
html { font: 16px/20px monospace; }
body { margin: 0; }
`

describe("Tailwind stylesheets", () => {
  const root = project("v4")
  const decides = async (unsafe: Readonly<Record<string, string>>, safe: Readonly<Record<string, string>>) => {
    const bad = await check(unsafe, reflow, root)
    expect(bad.findings.map(({ severity, level, message }) => ({ severity, level, message }))).toContainEqual(
      expect.objectContaining({ severity: "error", level: "interval-proved" })
    )
    const good = await check(safe, reflow, root)
    expect(good.findings).toEqual([])
    expect(good.proved.length).toBeGreaterThan(0)
    expect(good.trustBoundary).toContainEqual(expect.objectContaining({ surface: "tailwindcss" }))
  }

  test("decides an arbitrary value", () =>
    decides({ "app.css": sheet(), "index.html": page('<main class="w-[500px]"></main>') }, { "app.css": sheet(), "index.html": page('<main class="w-[300px]"></main>') }))

  test("decides a page with the default import, preflight included", () => {
    const css = '@import "tailwindcss";'
    return decides(
      { "app.css": css, "index.html": page('<main class="w-[500px]"></main>') },
      { "app.css": css, "index.html": page('<main class="w-[300px] md:w-[500px]"></main>') }
    )
  })

  test("uses the theme of the project", () => {
    const html = page('<main class="w-panel"></main>')
    return decides({ "app.css": sheet("@theme { --spacing-panel: 500px; }"), "index.html": html }, { "app.css": sheet("@theme { --spacing-panel: 300px; }"), "index.html": html })
  })

  test("applies a variant at its breakpoint", () =>
    decides(
      { "app.css": sheet("@theme { --breakpoint-md: 100px; }"), "index.html": page('<main class="w-[300px] md:w-[500px]"></main>') },
      { "app.css": sheet(), "index.html": page('<main class="w-[300px] md:w-[500px]"></main>') }
    ))

  test("reports @apply at the authored line", async () => {
    const css = (ink: string) => `@import "tailwindcss/theme.css";\n@theme {\n  --color-ink: ${ink};\n}\n.card {\n  @apply text-ink bg-white;\n}\n`
    const unsafe = await check({ "app.css": css("#aaa") }, contrast, root)
    expect(unsafe.findings).toEqual([expect.objectContaining({ severity: "error", level: "interval-proved", location: "app.css:5 (.card)" })])
    const safe = await check({ "app.css": css("#111") }, contrast, root)
    expect(safe.findings).toEqual([])
    expect(safe.proved).toHaveLength(1)
  })

  test("names configuration and versions that it does not run", async () => {
    const cases = [
      [root, '@import "tailwindcss";\n@config "./tailwind.config.js";', "app.css:2", "configuration './tailwind.config.js' is JavaScript"],
      [root, '@import "tailwindcss";\n@plugin "./plugin.js";', "app.css:2", "plugin './plugin.js' is JavaScript"],
      [project("v3"), "@tailwind utilities;", "app.css:1", "Tailwind CSS 3.4.17"],
      [project("none"), '@import "tailwindcss";', "app.css:1", "'tailwindcss' is not installed"],
    ] as const
    for (const [rootDir, css, location, message] of cases) {
      const result = await check({ "app.css": css }, contrast, rootDir)
      expect(result.proved).toEqual([])
      expect(result.findings).toEqual([expect.objectContaining({ severity: "inconclusive", level: "unverified", location, message: expect.stringContaining(message) })])
    }
  })
})
