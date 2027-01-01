import { describe, expect, test } from "bun:test"
import { defineConfig } from "../src/kernel/define"
import { runRules } from "../src/kernel/runner"
import { a11yStrictPlugin } from "../src/plugins/a11y-strict"

const check = async (css: string, body: string) => {
  const files: Readonly<Record<string, string>> = {
    "index.html": `<!doctype html><html><head><style>html { font: 16px/20px monospace; }\nbody { margin: 0; }\n${css}</style></head><body>${body}</body></html>`,
  }
  return runRules({
    target: "pseudo-element fixture",
    project: { rootDir: "/pseudo-element-fixture", files: Object.keys(files), readFile: (path) => files[path] },
    config: defineConfig({ rules: { "a11y/reflow": "error" } }),
    builtInPlugins: [a11yStrictPlugin],
  })
}

describe("pseudo-element rules in a document", () => {
  const main = '<main id="check"></main>'
  const safe = async (css: string, body = main) => {
    const result = await check(css, body)
    expect(result.findings).toEqual([])
    expect(result.proved.length).toBeGreaterThan(0)
  }
  const gap = async (css: string, body = main) => {
    const result = await check(css, body)
    expect(result.proved).toEqual([])
    expect(result.findings).toContainEqual(expect.objectContaining({ severity: "inconclusive", level: "unverified", message: expect.stringContaining("::") }))
  }

  test("a generated box stays a gap, and a pseudo-element without content has no box", async () => {
    await safe("*, ::before, ::after { padding: 0; border: 0 solid; }")
    await gap('::before { content: "x"; padding: 0 400px; }')
  })

  test("a control part applies only to its control", async () => {
    await safe("::placeholder { padding: 0 400px; }")
    await gap("::placeholder { padding: 0 400px; }", '<textarea placeholder="Name"></textarea>')
  })

  test("an unknown pseudo-element stays a gap", () => gap("::-webkit-scrollbar { width: 400px; }"))

  test("compares HTML type values without case, and hidden values exactly", async () => {
    const wide = (selector: string) => `#check { width: 200px; }\n${selector} { width: 500px !important; }`
    const unsafe = await check(wide('[dir="LTR"]'), '<main id="check" dir="ltr"></main>')
    expect(unsafe.findings).toContainEqual(expect.objectContaining({ severity: "error", level: "interval-proved" }))
    await safe(wide('[hidden="until-found"]'))
  })
})
