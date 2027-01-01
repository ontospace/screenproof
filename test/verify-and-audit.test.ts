import { describe, expect, test } from "bun:test"
import { mkdtempSync, mkdirSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join } from "node:path"
import { formatReceiptMarkdown } from "../src"
import { auditBundleSecurity, auditJsxDirectory, checkInvariantStrength, checkLemmaScriptSubset, isTautologicalInvariantSource, verifyProject } from "../src/verify"

describe("static audit, invariant strength, and receipt generation", () => {
  test("auditJsxDirectory catches clickable div, dangerous HTML, forbidden import, and dead component", async () => {
    const dir = mkdtempSync(join(tmpdir(), "screenproof-jsx-"))
    try {
      mkdirSync(join(dir, "src"), { recursive: true })
      writeFileSync(join(dir, "src/main.tsx"), `import { Used } from "./Used"\nexport const app = () => <Used />\n`)
      writeFileSync(join(dir, "src/Used.tsx"), `import "forbidden-pkg/internal"\nexport const Used = () => <div onClick={() => {}} dangerouslySetInnerHTML={{ __html: "x" }} />\n`)
      writeFileSync(join(dir, "src/Dead.tsx"), `export const Dead = () => <button>Unused</button>\n`)

      const report = await auditJsxDirectory(dir, { forbiddenImports: ["forbidden-pkg"] })
      expect(report.ok).toBe(false)
      expect(report.deadFiles).toEqual(["src/Dead.tsx"])
      expect(report.issues.some((i) => i.code === "non-control-click")).toBe(true)
      expect(report.issues.some((i) => i.code === "dangerous-html")).toBe(true)
      expect(report.issues.some((i) => i.code === "forbidden-import")).toBe(true)
    } finally {
      rmSync(dir, { recursive: true, force: true })
    }
  })

  test("auditJsxDirectory ignores dangerous-html and javascript-url mentions in comments and validator strings", async () => {
    const dir = mkdtempSync(join(tmpdir(), "screenproof-jsx-clean-"))
    try {
      mkdirSync(join(dir, "src"), { recursive: true })
      writeFileSync(
        join(dir, "src/main.tsx"),
        [
          `// never use dangerouslySetInnerHTML or href="javascript:alert(1)"`,
          `export const BLOCKED = ["javascript:", "dangerouslySetInnerHTML"]`,
          `export const App = () => <a href="https://example.com">Safe</a>`,
        ].join("\n")
      )
      const report = await auditJsxDirectory(dir)
      expect(report.issues.some((i) => i.code === "dangerous-html")).toBe(false)
      expect(report.issues.some((i) => i.code === "javascript-url")).toBe(false)
    } finally {
      rmSync(dir, { recursive: true, force: true })
    }
  })

  test("auditBundleSecurity flags leaked secret, javascript: URL, inline script, and missing CSP", async () => {
    const report = await auditBundleSecurity([
      { path: "index.html", content: `<html><body><script>alert(1)</script><a href="javascript:void(0)">x</a></body></html>` },
      { path: "app.js", content: `const k = "AKIA1234567890ABCDEF"` },
    ])
    expect(report.ok).toBe(false)
    expect(report.issues.some((i) => i.code === "leaked-secret")).toBe(true)
    expect(report.issues.some((i) => i.code === "javascript-url")).toBe(true)
    expect(report.issues.some((i) => i.code === "inline-script")).toBe(true)
    expect(report.issues.some((i) => i.code === "missing-csp")).toBe(true)
  })

  test("subset check and invariant mutation strength detect unsupported constructs and tautologies", () => {
    const sub = checkLemmaScriptSubset(`export const update = () => { const m = new Map(); return m }`)
    expect(sub.compatible).toBe(false)
    expect(sub.unsupported[0]?.construct).toBe("Map")

    expect(isTautologicalInvariantSource(`export const invariant = (s: { n: number }): boolean => true`)).toBe(true)
    const tautology = checkInvariantStrength(
      { init: () => ({ n: 0 }), update: (s) => ({ state: { n: s.n + 1 } }), invariant: () => true },
      [() => null],
      [{ init: () => ({ n: 0 }), update: () => ({ state: { n: -99 } }) }],
      `export const invariant = () => true`
    )
    expect(tautology.strong).toBe(false)
    expect(tautology.isTautology).toBe(true)

    const strong = checkInvariantStrength(
      { init: () => ({ n: 0 }), update: (s) => ({ state: { n: Math.max(0, s.n + 1) } }), invariant: (s) => s.n >= 0 },
      [() => null],
      [{ init: () => ({ n: 0 }), update: () => ({ state: { n: -1 } }) }]
    )
    expect(strong.strong).toBe(true)
    expect(strong.mutantsKilled).toBe(1)
  })

  test("verifyProject produces receipt with explicit trust boundary", async () => {
    const dir = mkdtempSync(join(tmpdir(), "screenproof-proj-"))
    try {
      mkdirSync(join(dir, "src"), { recursive: true })
      writeFileSync(join(dir, "src/main.tsx"), `export const App = () => <button>Save</button>\n`)
      writeFileSync(
        join(dir, "src/counter.ts"),
        `export const init = () => ({ n: 0 })\nexport const update = (s: { n: number }) => ({ state: { n: s.n + 1 } })\nexport const invariant = (s: { n: number }) => s.n >= 0\n`
      )
      const { receipt } = await verifyProject({
        dir,
        machines: ["src/counter.ts"],
        skipSmt: true,
      })
      expect(receipt.passed).toBe(true)
      const md = formatReceiptMarkdown(receipt)
      expect(md).toContain("## Proved claims")
      expect(md).toContain("## Trust boundary")
    } finally {
      rmSync(dir, { recursive: true, force: true })
    }
  })
})
