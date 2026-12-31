// lemmascript-exempt(test-harness): Regression tests for jsx-audit branch-budget opt-in default.
import { describe, expect, test } from "bun:test"
import { mkdtempSync, mkdirSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join } from "node:path"
import { auditJsxDirectory } from "../src/verify/jsx-audit"

describe("auditJsxDirectory branch-budget opt-in", () => {
  test("disables branch-budget by default and enforces it when maxTsxBranches is explicitly configured", async () => {
    const dir = mkdtempSync(join(tmpdir(), "screenproof-jsx-branch-"))
    try {
      mkdirSync(join(dir, "src"), { recursive: true })
      const branches = Array.from({ length: 45 }, (_, i) => `if (n === ${i}) out += "${i}"`).join("\n  ")
      writeFileSync(join(dir, "src/main.tsx"), `export const View = ({ n }: { n: number }) => {\n  let out = ""\n  ${branches}\n  return <div>{out}</div>\n}\n`)

      const defaultReport = await auditJsxDirectory(dir)
      expect(defaultReport.issues.some((i) => i.code === "branch-budget")).toBe(false)

      const strictReport = await auditJsxDirectory(dir, { maxTsxBranches: 40 })
      expect(strictReport.issues.some((i) => i.code === "branch-budget")).toBe(true)
    } finally {
      rmSync(dir, { recursive: true, force: true })
    }
  })

  test("ignores non-app e2e/playground files for dead-component and allows dialog/keyboard-paired clicks", async () => {
    const dir = mkdtempSync(join(tmpdir(), "screenproof-jsx-fp-"))
    try {
      mkdirSync(join(dir, "src"), { recursive: true })
      mkdirSync(join(dir, "e2e/demo"), { recursive: true })
      mkdirSync(join(dir, "playground"), { recursive: true })
      writeFileSync(
        join(dir, "src/index.tsx"),
        `export const App = () => (
          <>
            <dialog onClick={(e) => e.target === e.currentTarget && e.currentTarget.close()} />
            <nav onClick={() => {}} onKeyDown={() => {}}><a href="#a">A</a></nav>
            <div onClick={() => {}}>bad</div>
          </>
        )\n`
      )
      writeFileSync(join(dir, "e2e/demo/main.tsx"), `export const E2e = () => <div>e2e</div>\n`)
      writeFileSync(join(dir, "playground/Demo.tsx"), `export const Demo = () => <div>demo</div>\n`)

      const report = await auditJsxDirectory(dir, { entry: "src/index.tsx" })
      expect(report.issues.filter((i) => i.code === "dead-component")).toHaveLength(0)
      const clicks = report.issues.filter((i) => i.code === "non-control-click")
      expect(clicks).toHaveLength(1)
      expect(clicks[0]?.message).toContain("<div>")
    } finally {
      rmSync(dir, { recursive: true, force: true })
    }
  })
})
