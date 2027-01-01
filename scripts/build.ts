// Bundle all 14 exported code subpaths plus shard-worker and CLI bin with code splitting, nodenext .d.ts imports, use-client banners, and zero Bun globals.
import { spawnSync } from "node:child_process"
import { chmodSync, existsSync, readdirSync, readFileSync, rmSync, writeFileSync } from "node:fs"
import { dirname, join, relative, resolve } from "node:path"

const ROOT = resolve(import.meta.dir, "..")
const SRC = join(ROOT, "src")
const DIST = join(ROOT, "dist")
const PKG = JSON.parse(readFileSync(join(ROOT, "package.json"), "utf8")) as { version: string }

interface BuildItem {
  readonly entry: string
  readonly out: string
  readonly target: "browser" | "node"
  readonly useClient?: boolean
  readonly isBin?: boolean
}

const ENTRIES: readonly BuildItem[] = [
  { entry: "src/index.ts", out: "index.mjs", target: "browser" },
  { entry: "src/check/index.ts", out: "check/index.mjs", target: "browser" },
  { entry: "src/testing/index.ts", out: "testing/index.mjs", target: "browser" },
  { entry: "src/plugins/index.ts", out: "plugins/index.mjs", target: "browser" },
  { entry: "src/react/index.ts", out: "react/index.mjs", target: "browser", useClient: true },
  { entry: "src/expo/index.ts", out: "expo/index.mjs", target: "browser", useClient: true },
  { entry: "src/effect/index.ts", out: "effect/index.mjs", target: "browser" },
  { entry: "src/exact/index.ts", out: "exact/index.mjs", target: "browser" },
  { entry: "src/verify/index.ts", out: "verify/index.mjs", target: "node" },
  { entry: "src/verify/shard-worker.ts", out: "verify/shard-worker.mjs", target: "node" },
  { entry: "src/browser/index.ts", out: "browser/index.mjs", target: "node" },
  { entry: "src/eslint/index.ts", out: "eslint/index.mjs", target: "node" },
  { entry: "src/bundler/index.ts", out: "bundler/index.mjs", target: "node" },
  { entry: "src/frameworks/sdk.ts", out: "frameworks/sdk.mjs", target: "node" },
  { entry: "src/contracts/index.ts", out: "contracts/index.mjs", target: "browser" },
  { entry: "src/bin/screenproof.ts", out: "bin/screenproof.mjs", target: "node", isBin: true },
]

const EXTERNAL_SPECS = [
  "@ontoapp/bayleaf",
  "@ontoapp/bayleaf/*",
  "@ontoapp/screenproof",
  "@ontoapp/screenproof/*",
  "typescript",
  "tsrs",
  "tsrs/*",
  "@anomaly/tear",
  "react",
  "react/jsx-runtime",
  "react-native",
  "effect",
  "effect/*",
  "eslint",
]

const NODE_IMPORT_RE = /(?:from|import)\s+["']node:|import\s*\(\s*["']node:|require\s*\(\s*["']node:/

const verifyOutputSafety = (relPath: string, code: string, target: "browser" | "node"): void => {
  if (/\bBun\.[A-Za-z_]/.test(code)) throw new Error(`Built bundle ${relPath} leaked a Bun.* global`)
  if (target === "browser" && NODE_IMPORT_RE.test(code)) throw new Error(`Browser bundle ${relPath} leaked a node:* import`)
}

const buildTargetGroup = async (target: "browser" | "node", items: readonly BuildItem[]): Promise<number> => {
  const present = items.filter((item) => existsSync(join(ROOT, item.entry)))
  if (present.length === 0) return 0
  const result = await Bun.build({
    entrypoints: present.map((item) => join(ROOT, item.entry)),
    root: SRC,
    outdir: DIST,
    target,
    format: "esm",
    splitting: true,
    minify: true,
    naming: {
      entry: "[dir]/[name].mjs",
      chunk: `chunks/${target}-[name]-[hash].mjs`,
    },
    external: EXTERNAL_SPECS,
    define: { __SCREENPROOF_VERSION__: JSON.stringify(PKG.version) },
  })
  if (!result.success) throw new Error(`Build failed for ${target} target: ${result.logs.map(String).join("\n")}`)

  for (const output of result.outputs) {
    const relOut = relative(DIST, output.path).replaceAll("\\", "/")
    const code = readFileSync(output.path, "utf8")
    verifyOutputSafety(relOut, code, target)
  }

  for (const item of present) {
    const outPath = join(DIST, item.out)
    if (!existsSync(outPath)) throw new Error(`Expected output missing for ${item.entry} at ${item.out}`)
    let code = readFileSync(outPath, "utf8")
    if (item.useClient && !code.startsWith('"use client"')) code = `"use client";\n${code}`
    if (item.isBin && !code.startsWith("#!")) code = `#!/usr/bin/env node\n${code}`
    writeFileSync(outPath, code, "utf8")
    if (item.isBin) chmodSync(outPath, 0o755)
  }
  return present.length
}

const rewriteDeclImports = (dir: string): void => {
  if (!existsSync(dir)) return
  for (const entry of readdirSync(dir, { withFileTypes: true })) {
    const full = join(dir, entry.name)
    if (entry.isDirectory()) {
      rewriteDeclImports(full)
      continue
    }
    if (!entry.name.endsWith(".d.ts")) continue
    const raw = readFileSync(full, "utf8")
    const next = raw.replace(/(from\s+["'])(\.\.?\/[^"']+)(["'])/g, (_m, p1: string, spec: string, p3: string) => {
      if (/\.(js|mjs|cjs|json|css|svg)$/.test(spec)) return `${p1}${spec}${p3}`
      const target = join(dirname(full), spec)
      if (existsSync(join(target, "index.d.ts"))) return `${p1}${spec}/index.js${p3}`
      return `${p1}${spec}.js${p3}`
    })
    if (next !== raw) writeFileSync(full, next, "utf8")
  }
}

const emitDecl = (configFile: string): void => {
  const res = spawnSync("bun", ["run", "--bun", "tsrs", "-p", configFile], { cwd: ROOT, stdio: "inherit" })
  if (res.status !== 0) throw new Error(`Declaration emit failed for ${configFile}`)
}

const run = async (): Promise<void> => {
  if (existsSync(DIST)) rmSync(DIST, { recursive: true, force: true })
  const browserCount = await buildTargetGroup(
    "browser",
    ENTRIES.filter((e) => e.target === "browser")
  )
  const nodeCount = await buildTargetGroup(
    "node",
    ENTRIES.filter((e) => e.target === "node")
  )
  emitDecl("tsconfig.build-browser.json")
  emitDecl("tsconfig.build-node.json")
  rewriteDeclImports(DIST)
  console.log(`build: emitted ${browserCount + nodeCount} split bundle(s) and nodenext declarations into dist/`)
}

run().catch((err: unknown) => {
  console.error(err instanceof Error ? err.message : String(err))
  process.exit(1)
})
