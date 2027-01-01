import { afterEach, describe, expect, test } from "bun:test"
import { chmodSync, linkSync, mkdirSync, mkdtempSync, readFileSync, readdirSync, rmSync, statSync, symlinkSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join } from "node:path"
import type { ReceiptFinding } from "../src/receipt"
import { applyAutofixes, formatUnifiedAutofixDiff, isAutofixableRule, type AutofixDiff } from "../src/verify/autofix"
import { composeEdits, previewEdits } from "../src/verify/autofix-edits"

const dirs: string[] = []
const fixture = (source: string, file = "view.tsx") => {
  const root = mkdtempSync(join(tmpdir(), "screenproof-autofix-"))
  dirs.push(root)
  const path = join(root, file)
  writeFileSync(path, source)
  return { root, path, file, read: () => readFileSync(path, "utf8") }
}

const finding = (code: string, location: string, column?: number): ReceiptFinding => ({
  severity: "error",
  code,
  location,
  message: "Test finding.",
  ...(column !== undefined ? { column } : {}),
})

afterEach(() => {
  for (const dir of dirs.splice(0)) rmSync(dir, { recursive: true, force: true })
})

describe("autofix file and finding boundaries", () => {
  test("only proposes an edit at the reported site and preserves UTF-8, CRLF, permissions, and neighbors", async () => {
    const original = '\ufeffexport const View = () => <>\r\n  <a target="_blank" rel={/* attribution */ "external"}>Café</a>\r\n  <a target="_blank">Other link</a>\r\n</>\r\n'
    const f = fixture(original)
    chmodSync(f.path, 0o740)
    const findings = [finding("security/noopener", `${f.file}:2`)]
    const checked = new Map([[f.file, original]])
    const preview = await applyAutofixes(findings, { baseDir: f.root, sources: checked, dryRun: true })
    const diff: AutofixDiff = preview.diffs[0]!
    expect(preview.appliedCount).toBe(1)
    expect(diff.before).toContain('rel={/* attribution */ "external"}')
    expect(diff.after).toContain('rel={/* attribution */ "external noopener"}')
    expect(f.read()).toBe(original)
    const applied = await applyAutofixes(findings, { baseDir: f.root, sources: checked })
    expect(applied).toEqual(preview)
    expect(f.read()).toBe(original.replace('"external"', '"external noopener"'))
    expect(statSync(f.path).mode & 0o777).toBe(0o740)
    expect((await applyAutofixes(findings, { baseDir: f.root })).appliedCount).toBe(0)
  })

  test("requires an unambiguous line or a matching 1-based column", async () => {
    const src = 'export const View = () => <><a target="_blank">A</a><a target="_blank">B</a></>'
    const f = fixture(src)
    const column = src.lastIndexOf("<a") + 1
    const opts = { baseDir: f.root }
    expect((await applyAutofixes([finding("security/noopener", `${f.file}:1`)], opts)).appliedCount).toBe(0)
    expect((await applyAutofixes([finding("security/noopener", `${f.file}:1:${column + 1}`, column)], opts)).appliedCount).toBe(0)
    expect((await applyAutofixes([finding("security/noopener", `${f.file}:1`, column)], opts)).appliedCount).toBe(1)
    expect(f.read()).toBe(src.replace(">B</a>", ' rel="noopener">B</a>'))
  })

  test("deduplicates aliases of the same path and merges same-line edits into a single patch hunk", async () => {
    const src = 'const View = () => <><a target="_blank">A</a><a target="_blank">B</a></>'
    const f = fixture(src)
    const left = src.indexOf("<a") + 1
    const right = src.lastIndexOf("<a") + 1
    const result = await applyAutofixes(
      [finding("security/noopener", `./${f.file}:1:${left}`), finding("jsx-audit/target-blank", `${f.path}:1:${left}`), finding("security/noopener", `${f.file}:1:${right}`)],
      { baseDir: f.root }
    )
    expect(result.appliedCount).toBe(2)
    expect(result.fixedFiles).toEqual([f.file])
    expect(result.diffs).toHaveLength(1)
    const actual = formatUnifiedAutofixDiff(result.diffs)
    expect(actual).toBe(`--- a/view.tsx\n+++ b/view.tsx\n@@ -1,1 +1,1 @@ [security/noopener]\n-${src}\n\\ No newline at end of file\n+${f.read()}\n\\ No newline at end of file\n`)
  })

  test("declines invalid syntax, invalid locations, and inconclusive findings", async () => {
    const broken = fixture('const broken = (\nexport const View = () => <a target="_blank" />\n')
    const safe = fixture('const View = () => <a target="_blank" />\n')
    expect((await applyAutofixes([finding("security/noopener", `${broken.file}:2`)], { baseDir: broken.root })).appliedCount).toBe(0)
    const loc = finding("security/noopener", `${safe.file}:1`)
    expect(
      (
        await applyAutofixes(
          [
            { ...loc, severity: "inconclusive" },
            { ...loc, location: `${safe.file}:99999999999999999999` },
            { ...loc, location: `https://fixture.example.test/${safe.file}:1` },
            { ...loc, location: `${safe.file}:1:0` },
          ],
          { baseDir: safe.root }
        )
      ).appliedCount
    ).toBe(0)
  })

  test("declines workspace escapes, symlinks, and hardlinks even when contents match", async () => {
    const src = 'const View = () => <a target="_blank">Open</a>'
    const local = fixture(src)
    const outside = fixture(src)
    mkdirSync(join(local.root, "nested"))
    symlinkSync(outside.path, join(local.root, "external.tsx"))
    symlinkSync(outside.root, join(local.root, "external"), "dir")
    symlinkSync(local.path, join(local.root, "alias.tsx"))
    linkSync(outside.path, join(local.root, "hardlink.tsx"))
    const locations = [outside.path, "../view.tsx", "nested/../view.tsx", "external.tsx", "external/view.tsx", "alias.tsx", "hardlink.tsx"]
    expect(
      (
        await applyAutofixes(
          locations.map((name) => finding("security/noopener", `${name}:1`)),
          { baseDir: local.root }
        )
      ).appliedCount
    ).toBe(0)
    expect(local.read()).toBe(src)
    expect(outside.read()).toBe(src)
  })

  test("checks that the source matches the analyzed snapshot and rechecks before rename", async () => {
    const old = 'const View = () => <a target="_blank">Open</a>'
    const updated = old.replace("Open", "Updated by editor")
    const f = fixture(old)
    const items = [finding("security/noopener", `${f.file}:1`)]
    expect((await applyAutofixes(items, { baseDir: f.root, sources: new Map() })).appliedCount).toBe(0)
    expect((await applyAutofixes(items, { baseDir: f.root, sources: new Map([[f.file, updated]]) })).appliedCount).toBe(0)
    const editorDuringFix = {
      baseDir: f.root,
      sources: new Map([[f.file, old]]),
      get allowedOrigins(): readonly string[] {
        writeFileSync(f.path, updated)
        return []
      },
    }
    expect((await applyAutofixes(items, editorDuringFix)).appliedCount).toBe(0)
    expect(f.read()).toBe(updated)
    expect(readdirSync(f.root)).toEqual([f.file])
  })

  test("handles a literal leading-dot filename within the workspace", async () => {
    const f = fixture('const View = () => <a target="_blank">Open</a>', "..entry.tsx")
    expect((await applyAutofixes([finding("security/noopener", `${f.file}:1`)], { baseDir: f.root })).fixedFiles).toEqual(["..entry.tsx"])
  })
})

describe("autofix plan composition", () => {
  test("a conflict rejects both full repairs while independent edits and exact duplicates compose", () => {
    const replace = (start: number, end: number, replacement: string) => ({ start, end, replacement })
    const anchor = replace(3, 5, "X")
    const duplicate = replace(9, 10, "Z")
    const { edits, keys } = composeEdits("0123456789ab", [
      { code: "first", key: "1", edits: [replace(0, 1, "A"), anchor] },
      { code: "second", key: "2", edits: [replace(4, 6, "Y"), replace(10, 11, "B")] },
      { code: "independent", key: "3", edits: [duplicate] },
      { code: "another report", key: "4", edits: [duplicate] },
    ])
    expect(edits).toEqual([{ ...duplicate, code: "independent" }])
    expect(keys).toEqual(["3", "4"])
  })

  test("updates downstream diff line numbers after an inserted line", () => {
    const source = "first\nsecond\nthird\nlast\n"
    const diffs = previewEdits("source.ts", source, [
      { code: "first", start: 5, end: 5, replacement: "\ninserted" },
      { code: "second", start: source.indexOf("last"), end: source.indexOf("last") + 4, replacement: "changed" },
    ])
    expect(diffs).toHaveLength(2)
    expect(diffs[1]!.afterLine).toBe(5)
    const diff = formatUnifiedAutofixDiff(diffs)
    expect(diff).toContain("@@ -1,1 +1,2 @@")
    expect(diff).toContain("@@ -4,1 +5,1 @@")
  })
})

describe("legacy JSX finding codes", () => {
  test("preserves submit semantics for a known native button parent", async () => {
    const f = fixture("export const View = () => <form>\n  <button>Send</button>\n  <button {...props}>Cancel</button>\n</form>\n")
    const items = [finding("a11y/missing-button-type", `${f.file}:2`), finding("a11y/missing-button-type", `${f.file}:3`)]
    expect((await applyAutofixes(items, { baseDir: f.root })).appliedCount).toBe(1)
    expect(f.read()).toContain('<button type="submit">Send</button>')
    expect(f.read()).toContain("<button {...props}>Cancel</button>")
    expect((await applyAutofixes(items, { baseDir: f.root })).appliedCount).toBe(0)
  })

  test("does not claim a financial fix when a pricing policy is required", async () => {
    const f = fixture("export const pricingTotal = (price: number, discount: number) => price - discount\n", "pricing.ts")
    expect(isAutofixableRule("deep/systems/financial-negative-total")).toBe(false)
    expect((await applyAutofixes([finding("deep/systems/financial-negative-total", `${f.file}:1`)], { baseDir: f.root })).appliedCount).toBe(0)
  })
})
