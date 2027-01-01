import { afterEach, describe, expect, test } from "bun:test"
import { spawnSync } from "node:child_process"
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join, resolve } from "node:path"
import { formatAgentReceiptOutput } from "../src/bin/agent-output"
import { suppressLibraryFindings } from "../src/bin/check-config"
import { EXIT_CANCELLED } from "../src/bin/cli-args"
import { formatPrettyReceipt } from "../src/bin/format"
import { detectProjectFeatures, listDetectedFrameworks } from "../src/bin/fs-scan"
import { runWatchLoop } from "../src/bin/watch-cmd"
import type { ProjectSnapshot } from "../src/kernel/types"
import { reactPlugin } from "../src/plugins/react"
import { createReceipt, type ReceiptFinding } from "../src/receipt"
import { formatUnifiedAutofixDiff } from "../src/verify/autofix"

const ROOT = resolve(import.meta.dir, "..")
const CLI_PATH = join(ROOT, "src/bin/screenproof.ts")

const runCli = (args: readonly string[], cwd: string = ROOT) => {
  const res = spawnSync(process.execPath, [CLI_PATH, ...args], { cwd, encoding: "utf8", timeout: 20_000 })
  return { status: res.status ?? -1, stdout: res.stdout ?? "", stderr: res.stderr ?? "" }
}

const tempDirs: string[] = []
const makeTempDir = (): string => {
  const dir = mkdtempSync(join(tmpdir(), "screenproof-dx-test-"))
  tempDirs.push(dir)
  return dir
}

afterEach(() => {
  while (tempDirs.length > 0) {
    const dir = tempDirs.pop()
    if (dir !== undefined) rmSync(dir, { recursive: true, force: true })
  }
})

describe("framework detection and SSR scope", () => {
  test("detects frontend/backend frameworks, library mode, and excludes static Astro + backend from capabilities.ssr", () => {
    const astroStatic = makeTempDir()
    writeFileSync(join(astroStatic, "package.json"), JSON.stringify({ dependencies: { astro: "^5.0.0" } }), "utf8")
    writeFileSync(join(astroStatic, "astro.config.mjs"), 'export default { output: "static" }\n', "utf8")
    const astroFeat = detectProjectFeatures(astroStatic, ["src/index.astro"])
    expect(astroFeat.capabilities.ssr).toBe(false)

    const backend = makeTempDir()
    writeFileSync(join(backend, "package.json"), JSON.stringify({ dependencies: { express: "^4.0.0", pg: "^8.0.0" } }), "utf8")
    const backendFeat = detectProjectFeatures(backend, ["src/server.ts"])
    expect(backendFeat.frameworks).toEqual(["http", "db"])
    expect(backendFeat.capabilities.ssr).toBe(false)
    expect(listDetectedFrameworks(backendFeat)).toEqual(["http", "db"])

    const solidLib = makeTempDir()
    writeFileSync(
      join(solidLib, "package.json"),
      JSON.stringify({ name: "solid-kit", exports: { ".": "./dist/index.js" }, dependencies: { "solid-js": "^1.9.0", effect: "^3.0.0" } }),
      "utf8"
    )
    writeFileSync(join(solidLib, "src.tsx"), 'import { createSignal } from "solid-js"\nexport const C = () => <div />\n', "utf8")
    const solidFeat = detectProjectFeatures(solidLib, ["src.tsx"])
    expect(solidFeat.frameworks).toContain("solid")
    expect(solidFeat.frameworks).toContain("effect")
    expect(solidFeat.frameworks).not.toContain("react")
    expect(solidFeat.isLibrary).toBe(true)

    const nextApp = makeTempDir()
    writeFileSync(join(nextApp, "package.json"), JSON.stringify({ dependencies: { next: "^15.0.0", react: "^19.0.0" }, exports: { ".": "./x" } }), "utf8")
    const nextFeat = detectProjectFeatures(nextApp, ["app/page.tsx"])
    expect(nextFeat.frameworks).toContain("nextjs")
    expect(nextFeat.frameworks).toContain("react")
    expect(nextFeat.capabilities.ssr).toBe(true)
    expect(nextFeat.isLibrary).toBe(false)

    const vueDir = makeTempDir()
    writeFileSync(join(vueDir, "package.json"), JSON.stringify({ dependencies: { vue: "^3.5.0" } }), "utf8")
    expect(detectProjectFeatures(vueDir, ["App.vue"]).frameworks).toContain("vue")

    const svelteDir = makeTempDir()
    writeFileSync(join(svelteDir, "package.json"), JSON.stringify({ dependencies: { svelte: "^5.0.0" } }), "utf8")
    expect(detectProjectFeatures(svelteDir, ["App.svelte"]).frameworks).toContain("svelte")

    const angularDir = makeTempDir()
    writeFileSync(join(angularDir, "package.json"), JSON.stringify({ dependencies: { "@angular/core": "^19.0.0" } }), "utf8")
    expect(detectProjectFeatures(angularDir, ["app.component.ts"]).frameworks).toContain("angular")
  })

  test("reactPlugin gates appliesTo on frameworks or React imports when undefined", () => {
    const solidSnap: ProjectSnapshot = {
      rootDir: "/tmp/solid",
      files: ["Comp.tsx"],
      frameworks: ["solid"],
      readFile: () => 'import { createSignal } from "solid-js"\nexport const Comp = () => <div />\n',
    }
    expect(reactPlugin.rules.every((r) => !r.appliesTo(solidSnap))).toBe(true)

    const unknownSolid: ProjectSnapshot = {
      rootDir: "/tmp/solid2",
      files: ["Comp.tsx"],
      readFile: () => 'import { createSignal } from "solid-js"\nexport const Comp = () => <div />\n',
    }
    expect(reactPlugin.rules.every((r) => !r.appliesTo(unknownSolid))).toBe(true)

    const unknownReact: ProjectSnapshot = {
      rootDir: "/tmp/react2",
      files: ["Comp.tsx"],
      readFile: () => 'import { useState } from "react"\nexport const Comp = () => <div />\n',
    }
    expect(reactPlugin.rules.every((r) => r.appliesTo(unknownReact))).toBe(true)
  })
})

describe("library mode suppression", () => {
  test("suppresses dead-component on exported components and app-root route checks in library mode", () => {
    const dir = makeTempDir()
    writeFileSync(join(dir, "Exported.tsx"), "export const Exported = () => <div />\n", "utf8")
    writeFileSync(join(dir, "Internal.tsx"), "const Internal = () => <div />\n", "utf8")
    const findings: ReceiptFinding[] = [
      { severity: "warning", code: "dead-component", location: "Exported.tsx", message: "unreachable" },
      { severity: "warning", code: "dead-component", location: "Internal.tsx", message: "unreachable" },
      { severity: "error", code: "app-root-route", location: "routes", message: "missing app root" },
      { severity: "error", code: "react/lost-updates", location: "Exported.tsx:1", message: "lost update" },
    ]
    const res = suppressLibraryFindings(findings, "library", dir)
    expect(res.suppressed).toBe(2)
    expect(res.kept.map((f) => `${f.code}:${f.location}`)).toEqual(["dead-component:Internal.tsx", "react/lost-updates:Exported.tsx:1"])
  })
})

describe("upgraded --agent JSON and pretty header", () => {
  test("emits truncatedCount, summaryByRule over all findings, remediation, fixable, codeFrame, and nextCommands", async () => {
    const dir = makeTempDir()
    writeFileSync(join(dir, "Btn.tsx"), "const a = 1\nexport const Btn = () => <button>Go</button>\nconst b = 2\n", "utf8")
    const findings: ReceiptFinding[] = Array.from({ length: 25 }, (_, i) => ({
      severity: "error" as const,
      code: i < 22 ? "react/lost-updates" : "core/postmessage-sandbox",
      location: "Btn.tsx:2",
      message: `Issue ${i}`,
    }))
    const receipt = createReceipt({ target: dir, proved: [], trustBoundary: [], findings })
    const out = JSON.parse(await formatAgentReceiptOutput(receipt, 1, { baseDir: dir, mode: "library", detectedFrameworks: ["react"] })) as {
      truncatedCount: number
      findingCount: number
      summaryByRule: Record<string, number>
      detectedFrameworks: string[]
      mode: string
      findings: Array<{ fixable: boolean; remediation?: string; codeFrame?: string }>
      nextCommands: string[]
    }
    expect(out.findingCount).toBe(25)
    expect(out.truncatedCount).toBe(5)
    expect(out.findings).toHaveLength(20)
    expect(out.summaryByRule["react/lost-updates"]).toBe(22)
    expect(out.summaryByRule["core/postmessage-sandbox"]).toBe(3)
    expect(out.detectedFrameworks).toEqual(["react"])
    expect(out.mode).toBe("library")
    // A rule with an edit handler does not make this unrelated button editable.
    expect(out.findings[0]?.fixable).toBe(false)
    expect(out.findings[0]?.remediation).toBeTruthy()
    expect(out.findings[0]?.codeFrame).toContain("> 2 | export const Btn")
    expect(out.nextCommands.some((c) => c.includes("--fix"))).toBe(false)
    expect(out.nextCommands.some((c) => c.includes("Btn.tsx --agent"))).toBe(true)

    const pretty = await formatPrettyReceipt(receipt, findings.slice(0, 1), { baseDir: dir, color: false, detectedFrameworks: ["react"], mode: "library" })
    expect(pretty).toContain("frameworks: react")
    expect(pretty).toContain("mode: library")
    expect(pretty).not.toContain("Run with --fix")
  })
})

describe("smart init, --fix --diff, and --watch", () => {
  test("init detects library mode and supports --agents and --ci (plus --dry-run)", () => {
    const dir = makeTempDir()
    writeFileSync(join(dir, "package.json"), JSON.stringify({ name: "my-lib", exports: { ".": "./dist/index.js" }, dependencies: { react: "^19.0.0" } }), "utf8")

    const dry = runCli(["init", dir, "--agents", "--ci", "--dry-run", "--json"])
    expect(dry.status).toBe(0)
    expect(existsSync(join(dir, "screenproof.config.json"))).toBe(false)
    expect(existsSync(join(dir, "AGENTS.md"))).toBe(false)
    expect(existsSync(join(dir, ".github/workflows/screenproof.yml"))).toBe(false)

    const run = runCli(["init", dir, "--agents", "--ci", "--json"])
    expect(run.status).toBe(0)
    const cfg = JSON.parse(readFileSync(join(dir, "screenproof.config.json"), "utf8")) as { mode?: string }
    expect(cfg.mode).toBe("library")
    const agents = readFileSync(join(dir, "AGENTS.md"), "utf8")
    expect(agents).toContain("screenproof check --changed --agent --library")
    expect(agents).toContain("screenproof skill react")
    const ci = readFileSync(join(dir, ".github/workflows/screenproof.yml"), "utf8")
    expect(ci).toContain("actions/cache@v4")
    expect(ci).toContain("screenproof check . --cache-dir .screenproof-cache --format github --library")
  })

  test("--fix --dry-run --diff prints unified diff without modifying source file", () => {
    const dir = makeTempDir()
    mkdirSync(join(dir, "src"), { recursive: true })
    const file = join(dir, "src/Btn.tsx")
    const orig =
      'import { useState } from "react"\nexport function Counter() {\n  const [count, setCount] = useState(0)\n  return <button type="button" onClick={() => { setCount(count + 1); setCount(count + 1) }}>{count}</button>\n}\n'
    writeFileSync(file, orig, "utf8")

    const res = runCli(["check", "src/", "--no-config", "--fix", "--dry-run", "--diff"], dir)
    expect(res.stdout).toContain("--- a/")
    expect(res.stdout).toContain("+++ b/")
    expect(res.stdout).toContain("@@ -")
    expect(res.stdout).toContain("Run with --fix")
    expect(readFileSync(file, "utf8")).toBe(orig)

    const unit = formatUnifiedAutofixDiff([{ file: "a.tsx", line: 3, code: "security/noopener", before: "old", after: "new" }])
    expect(unit).toContain("--- a/a.tsx\n+++ b/a.tsx\n@@ -3,1 +3,1 @@ [security/noopener]\n-old\n+new\n")
  })

  test("runWatchLoop runs initial check, debounces changes, and exits 130 on abort", async () => {
    const dir = makeTempDir()
    const file = join(dir, "App.tsx")
    writeFileSync(file, "export const a = 1\n", "utf8")
    const controller = new AbortController()
    let runs = 0
    const loop = runWatchLoop({
      rootDir: dir,
      signal: controller.signal,
      debounceMs: 40,
      onRun: async () => {
        runs += 1
        if (runs >= 2) controller.abort()
        return 0
      },
    })
    const trigger = setTimeout(() => {
      if (!controller.signal.aborted && existsSync(dir)) writeFileSync(file, "export const a = 2\n", "utf8")
    }, 60)
    const fallback = setTimeout(() => controller.abort(), 3000)
    try {
      const code = await loop
      expect(code).toBe(EXIT_CANCELLED)
      expect(runs).toBeGreaterThanOrEqual(1)
    } finally {
      clearTimeout(trigger)
      clearTimeout(fallback)
    }
  })
})
