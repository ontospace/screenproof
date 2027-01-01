import { expect, test } from "bun:test"
import { execFileSync, spawnSync } from "node:child_process"
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { dirname, join } from "node:path"
import { buildProjectSnapshot, scanProjectFiles } from "../src/bin/fs-scan"
import { scanCoverage, scanFailures } from "../src/bin/scan-coverage"

const fixture = (fn: (root: string, put: (path: string, body?: string) => void, git: (...args: string[]) => void) => void) => {
  const root = mkdtempSync(join(tmpdir(), "sp-source-roots-"))
  const put = (path: string, body = "export const n=1\n") => {
    mkdirSync(dirname(join(root, path)), { recursive: true })
    writeFileSync(join(root, path), body)
  }
  const git = (...args: string[]) => {
    execFileSync("git", ["-C", root, ...args], { stdio: "pipe" })
  }
  try {
    fn(root, put, git)
  } finally {
    rmSync(root, { recursive: true, force: true })
  }
}

test("source named build, dist, vendor or out is visible in an archive without Git metadata", () => {
  fixture((root, put) => {
    const inputs = ["packages/tool/src/build/index.ts", "src/coverage/locations.ts", "src/dist/order.ts", "src/out/index.ts", "src/storybook-static/render.ts", "vendor/feature.ts"]
    for (const name of inputs) put(name)
    put("node_modules/a.ts")
    put("test/fixture.ts")
    put("src/sample.test.ts")
    put("a.d.ts")
    const scan = scanProjectFiles(root)
    expect(scan.files).toEqual(inputs)
    const coverage = scanCoverage(scan.files, scan.exclusions)
    expect(coverage.skippedDirectories).toEqual(
      expect.arrayContaining([
        { path: "node_modules", reason: "internal" },
        { path: "test", reason: "test" },
      ])
    )
    expect(coverage.skippedFiles).toMatchObject({ test: 1, generated: 1 })
  })
})
test("tracked source inside ignored folders is visible from either root, untracked build output stays out", () => {
  fixture((root, put, git) => {
    git("init", "-q")
    put(".gitignore", "build/\n*.generated.ts\n")
    put("pkg/.gitignore", "out/\n")
    const tracked = ["pkg/build/a b.ts", "pkg/src/build/f.ts", "pkg/src/out/n.ts", "pkg/src/typed.generated.ts"]
    for (const name of tracked) put(name)
    git("add", "-f", "--", ...tracked)
    for (const name of ["pkg/build/a.ts", "pkg/build/other/a.ts", "pkg/src/build/ignore.ts", "pkg/src/out/extra.ts", "pkg/src/other.generated.ts"]) put(name)
    const scan = scanProjectFiles(root)
    expect(scan.files).toEqual(tracked)
    expect(scanProjectFiles(join(root, "pkg")).files).toEqual(tracked.map((file) => file.slice(4)))
    expect(scan.exclusions.files.gitignore).toBe(4)
    expect(scan.exclusions.directories).toContainEqual({ path: "pkg/build/other", reason: "gitignore" })
    expect(scanProjectFiles(join(root, "pkg/build/a.ts")).files).toEqual(["a.ts"])
  })
})
test("nested ignores keep negation and path anchors local and directories distinct from files", () => {
  fixture((root, put) => {
    put("pkg/.gitignore", "*.ts\n!kept.ts\n/root.js\nother.js/\n")
    for (const name of ["pkg/a.ts", "pkg/b/c.ts", "pkg/b/kept.ts", "pkg/root.js", "pkg/other.js", "pkg/b/root.js", "sibling/b.ts"]) put(name)
    expect(scanProjectFiles(root).files).toEqual(["pkg/b/kept.ts", "pkg/b/root.js", "pkg/other.js", "sibling/b.ts"])
  })
})
test("config exclusions are applied before the file cap and selection counts keep project context separate", () => {
  fixture((root, put) => {
    for (const file of ["a.ts", "b.ts", "c.ts"]) put(file)
    const scan = scanProjectFiles(root, { maxFiles: 2, ignore: (f) => f === "a.ts" })
    expect(scan.files).toEqual(["b.ts", "c.ts"])
    expect(scan.capHit).toBeUndefined()
    expect(scanCoverage(scan.files, scan.exclusions, new Set(["b.ts", "deleted.ts"]))).toMatchObject({
      discoveredFiles: 3,
      selectedFiles: 1,
      outsideScopeFiles: 1,
      configExcludedFiles: 1,
    })
    const capped = scanProjectFiles(root, { maxFiles: 1, ignore: (f) => f === "a.ts" })
    expect(capped.capHit).toBe("max-files")
    expect(capped.files).toEqual(["b.ts"])
  })
})
test("file read limits produce an explicit inconclusive and show the byte limit", () => {
  fixture((root, put) => {
    put("file.ts")
    const scan = scanProjectFiles(root)
    const snapshot = buildProjectSnapshot(scan, { frameworks: [], isLibrary: false, capabilities: {} }, { maxFileBytes: 3 })
    expect(snapshot.readFile("file.ts")).toBeUndefined()
    expect(scanFailures(scan.exclusions)).toEqual([expect.objectContaining({ severity: "inconclusive", location: "file.ts", message: expect.stringContaining("3 bytes") })])
  })
})
test("CLI JSON counts only staged subjects and shows excluded inputs", () => {
  fixture((root, put, git) => {
    git("init", "-q")
    put("src/build/run.ts")
    put("src/context.ts")
    put("generated.ts")
    git("add", "src/build/run.ts")
    put("screenproof.config.json", JSON.stringify({ schemaVersion: 1, extends: ["recommended"], ignore: ["generated.ts"] }))
    const cli = spawnSync(process.execPath, [join(import.meta.dir, "../src/bin/screenproof.ts"), "check", root, "--no-cache", "--staged", "--format", "json"], {
      cwd: root,
      encoding: "utf8",
      timeout: 60_000,
    })
    if (!cli.stdout) throw new Error(cli.stderr || String(cli.error))
    expect(JSON.parse(cli.stdout)).toMatchObject({ scannedFiles: 1, scan: { discoveredFiles: 3, selectedFiles: 1, outsideScopeFiles: 1, configExcludedFiles: 1 } })
  })
}, 70_000)
