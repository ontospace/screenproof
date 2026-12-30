// lemmascript-exempt(build-script): Bundle all 12 code subpaths plus CLI bin with nodenext .d.ts imports, use-client banners, and zero Bun globals.
import { spawnSync } from "node:child_process"
import { existsSync, mkdirSync, readdirSync, readFileSync, rmSync, writeFileSync } from "node:fs"
import { dirname, join, resolve } from "node:path"

const ROOT = resolve(import.meta.dir, "..")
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
  { entry: "src/browser/index.ts", out: "browser/index.mjs", target: "node" },
  { entry: "src/eslint/index.ts", out: "eslint/index.mjs", target: "node" },
  { entry: "src/bundler/index.ts", out: "bundler/index.mjs", target: "node" },
  { entry: "src/bin/screenproof.ts", out: "bin/screenproof.mjs", target: "node", isBin: true },
]

const EXTERNAL_SPECS = [
  "@ontoapp/bayleaf",
  "@ontoapp/screenproof",
  "@ontoapp/screenproof/*",
  "typescript",
  "@anomaly/tear",
  "react",
  "react/jsx-runtime",
  "react-native",
  "effect",
  "effect/*",
  "eslint",
]

const buildOne = async (item: BuildItem): Promise<void> => {
  const abs = join(ROOT, item.entry)
  if (!existsSync(abs)) return
  const result = await Bun.build({
    entrypoints: [abs],
    target: item.target,
    format: "esm",
    splitting: false,
    minify: false,
    external: EXTERNAL_SPECS,
    define: { __SCREENPROOF_VERSION__: JSON.stringify(PKG.version) },
  })
  if (!result.success) throw new Error(`Build failed for ${item.entry}: ${result.logs.map(String).join("\n")}`)
  const output = result.outputs[0]
  if (!output) throw new Error(`No output emitted for ${item.entry}`)
  let code = await output.text()
  if (item.useClient && !code.startsWith('"use client"')) code = `"use client";\n${code}`
  if (item.isBin && !code.startsWith("#!")) code = `#!/usr/bin/env node\n${code}`
  const outPath = join(DIST, item.out)
  mkdirSync(dirname(outPath), { recursive: true })
  writeFileSync(outPath, code, { encoding: "utf8", mode: item.isBin ? 0o755 : 0o644 })
  if (/\bBun\.[A-Za-z_]/.test(code)) throw new Error(`Built bundle ${item.out} leaked a Bun.* global`)
  if (item.target === "browser" && /from\s+["']node:/.test(code)) throw new Error(`Browser bundle ${item.out} leaked a node:* import`)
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
  let count = 0
  for (const item of ENTRIES) {
    if (existsSync(join(ROOT, item.entry))) {
      await buildOne(item)
      count += 1
    }
  }
  emitDecl("tsconfig.build-browser.json")
  emitDecl("tsconfig.build-node.json")
  rewriteDeclImports(DIST)
  console.log(`build: emitted ${count} bundle(s) and nodenext declarations into dist/`)
}

run().catch((err: unknown) => {
  console.error(err instanceof Error ? err.message : String(err))
  process.exit(1)
})
