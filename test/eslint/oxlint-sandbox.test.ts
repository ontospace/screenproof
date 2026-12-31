// lemmascript-exempt(test-harness): Empirical end-to-end Oxlint sandbox test loading src/eslint/index.ts via jsPlugins.
import { describe, expect, test } from "bun:test"
import { spawnSync } from "node:child_process"
import { mkdtempSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join, resolve } from "node:path"
import { oxlint, withScreenproof } from "../../src/eslint/index"

const OXLINT_BIN = resolve(import.meta.dir, "../../node_modules/.bin/oxlint")
const PLUGIN_ENTRY = resolve(import.meta.dir, "../../src/eslint/index.ts")

interface OxlintDiagnostic {
  readonly code?: string
  readonly message: string
  readonly severity: string
  readonly filename: string
}

interface OxlintJsonOutput {
  readonly diagnostics: readonly OxlintDiagnostic[]
}

const runOxlintInSandbox = (files: Readonly<Record<string, string>>, config: Record<string, unknown>): OxlintJsonOutput => {
  const dir = mkdtempSync(join(tmpdir(), "screenproof-oxlint-"))
  try {
    const configPath = join(dir, ".oxlintrc.json")
    writeFileSync(configPath, JSON.stringify(config, null, 2), "utf8")
    const targets: string[] = []
    for (const [name, content] of Object.entries(files)) {
      const full = join(dir, name)
      writeFileSync(full, content, "utf8")
      targets.push(full)
    }
    const res = spawnSync(OXLINT_BIN, ["--disable-nested-config", "-c", configPath, "--format", "json", ...targets], {
      cwd: dir,
      encoding: "utf8",
    })
    const raw = res.stdout.trim()
    if (!raw.startsWith("{")) {
      throw new Error(`Unexpected oxlint output (exit ${res.status}):\nSTDOUT: ${res.stdout}\nSTDERR: ${res.stderr}`)
    }
    return JSON.parse(raw) as OxlintJsonOutput
  } finally {
    rmSync(dir, { recursive: true, force: true })
  }
}

const sandboxConfig = (extra: Record<string, unknown> = {}) =>
  withScreenproof(
    {
      plugins: ["typescript", "import"],
      jsPlugins: [{ name: "screenproof", specifier: PLUGIN_ENTRY }],
      ...extra,
    },
    oxlint.recommended
  )

describe("oxlint jsPlugins empirical sandbox", () => {
  test("catches violations across all 3 custom screenproof rules", () => {
    const result = runOxlintInSandbox(
      {
        "bad-iframe.tsx": [
          `const BASE = "allow-scripts"`,
          `export const A = () => <iframe title="a" sandbox="allow-scripts allow-same-origin" />`,
          `export const B = () => <iframe title="b" sandbox={"allow-scripts " + "allow-same-origin"} />`,
          `export const C = () => <iframe title="c" sandbox={\`\${BASE} allow-same-origin\`} />`,
          `export const D = () => <iframe title="d" sandbox={["allow-scripts", "allow-same-origin"].join(" ")} />`,
          "",
        ].join("\n"),
        "bad-eval.ts": [
          `export const a = new Function("return 1")`,
          `export const b = (0, eval)("1 + 1")`,
          `export const c = (html: string) => { document.write(html) }`,
          `export const d = (html: string) => document.createRange().createContextualFragment(html)`,
          "",
        ].join("\n"),
        "bad-deps.tsx": [
          `import { useEffect } from "react"`,
          `export const Bad = ({ id, load }: { id: string; load: (v: string) => void }) => {`,
          `  useEffect(() => {`,
          `    load(id)`,
          `    // eslint-disable-next-line react-hooks/exhaustive-deps`,
          `  }, [id])`,
          `  useEffect(() => {`,
          `    load(id)`,
          `    // oxlint-disable-next-line react/exhaustive-deps -- legacy`,
          `  }, [id])`,
          `  return null`,
          `}`,
          "",
        ].join("\n"),
      },
      sandboxConfig() as unknown as Record<string, unknown>
    )

    const byCode = (code: string) => result.diagnostics.filter((d) => d.code === code)
    expect(byCode("screenproof(no-unsafe-iframe-sandbox)").length).toBe(4)
    expect(byCode("screenproof(no-dynamic-eval-escape)").length).toBe(4)
    expect(byCode("screenproof(require-deps-intent)").length).toBe(2)
  })

  test("passes clean code with zero warnings and zero errors", () => {
    const result = runOxlintInSandbox(
      {
        "clean.tsx": [
          `import { useEffect } from "react"`,
          `export const SafeFrame = ({ cond }: { cond: boolean }) => (`,
          `  <>`,
          `    <iframe title="one" sandbox="allow-scripts" />`,
          `    <iframe title="two" sandbox="allow-same-origin" />`,
          `    <iframe title="three" sandbox={cond ? "allow-scripts" : "allow-same-origin"} />`,
          `  </>`,
          `)`,
          `export const CleanEffect = ({ id, load }: { id: string; load: (v: string) => void }) => {`,
          `  useEffect(() => {`,
          `    load(id)`,
          `  }, [id, load])`,
          `  return null`,
          `}`,
          `export const AnnotatedEffect = ({ id, load }: { id: string; load: (v: string) => void }) => {`,
          `  useEffect(() => {`,
          `    load(id)`,
          `    // eslint-disable-next-line react-hooks/exhaustive-deps -- screenproof deps-intent(run when id changes)`,
          `  }, [id])`,
          `  useEffect(() => {`,
          `    load(id)`,
          `    // screenproof deps-intent(run when id changes)`,
          `    // oxlint-disable-next-line react/exhaustive-deps`,
          `  }, [id])`,
          `  return null`,
          `}`,
          `export const boundedWrite = (html: string): void => {`,
          `  // screenproof verified-boundary(legacy print popup)`,
          `  document.write(html)`,
          `}`,
          "",
        ].join("\n"),
      },
      sandboxConfig() as unknown as Record<string, unknown>
    )

    expect(result.diagnostics).toEqual([])
  })

  test("does not crash when merged with user typescript/import plugins via withScreenproof", () => {
    const config = withScreenproof(
      {
        plugins: ["typescript", "import"],
        jsPlugins: [{ name: "screenproof", specifier: PLUGIN_ENTRY }],
        rules: { "import/no-duplicates": "error" },
      },
      oxlint.recommended
    )
    const result = runOxlintInSandbox(
      {
        "mod.ts": `export const value: number = 42\n`,
      },
      config as unknown as Record<string, unknown>
    )
    expect(result.diagnostics).toEqual([])
  })

  test("a11yStrict and securityStrict presets execute cleanly in oxlint", () => {
    for (const preset of [oxlint.a11yStrict, oxlint.securityStrict]) {
      const config = withScreenproof(
        {
          plugins: ["typescript"],
          jsPlugins: [{ name: "screenproof", specifier: PLUGIN_ENTRY }],
        },
        preset
      )
      const result = runOxlintInSandbox(
        {
          "ok.tsx": `export const Ok = () => <iframe title="safe" sandbox="allow-scripts" />\n`,
        },
        config as unknown as Record<string, unknown>
      )
      expect(result.diagnostics).toEqual([])
    }
  }, 20_000)
})
