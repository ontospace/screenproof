import { describe, expect, test } from "bun:test"
import { existsSync, mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join } from "node:path"
import { detectProjectFeatures, scanProjectFiles } from "../src/bin/fs-scan"
import { nextjsFrameworkPlugin } from "../src/frameworks/nextjs/plugin"
import { attachFrameworkImports } from "../src/frameworks/registry"
import { runRules } from "../src/kernel/runner"
import { asAnalysisPlugin } from "../src/standard/frameworks"
import { createAstCache, loadTypeScript, type AstCache } from "../src/verify/ast-utils"
import { collectImportedProjectFiles } from "../src/verify/auth-guard-imports"
import { projectPaths } from "../src/verify/ts-dataflow/resolver"

const withTempDir = (fn: (dir: string) => void): void => {
  const dir = mkdtempSync(join(tmpdir(), "sp-perf-detect-"))
  try {
    fn(dir)
  } finally {
    rmSync(dir, { recursive: true, force: true })
  }
}

const makeMapReader = (entries: Record<string, string>) => (path: string) => entries[path]

describe("in-memory tsconfig.json paths resolution", () => {
  test("enforces exact > longest prefix > declaration order, ignores multi-wildcard, resolves baseUrl/.js/index, and blocks escapes", async () => {
    const ts = (await loadTypeScript())!
    const files = [
      {
        path: "apps/web/src/entry.ts",
        code: [
          `import { a } from "@app/exact"`,
          `import { b } from "@app/sub/item"`,
          `import { c } from "@app/other"`,
          `import { d } from "@app/jsmod.js"`,
          `import { e } from "@app/dir"`,
          `import { f } from "@app/escape"`,
          `import { g } from "@app/nm"`,
          `import { h } from "@app/dts"`,
          `import { i } from "a/b/c"`,
          `import { j } from "lodash"`,
          `export { a, b, c, d, e, f, g, h, i, j }`,
        ].join("\n"),
      },
      { path: "apps/web/src/exact-win.ts", code: `export const a = 1\n` },
      { path: "apps/web/src/sub-win/item.ts", code: `export const b = 2\n` },
      { path: "apps/web/src/gen/other.ts", code: `export const c = 3\n` },
      { path: "apps/web/src/gen/jsmod.ts", code: `export const d = 4\n` },
      { path: "apps/web/src/gen/dir/index.ts", code: `export const e = 5\n` },
      { path: "apps/web/src/gen/dts.d.ts", code: `export declare const h: number\n` },
      { path: "apps/web/src/gen/dts.ts", code: `export const h = 8\n` },
      { path: "apps/web/src/lodash.ts", code: `export const j = 10\n` },
      { path: "apps/web/src/multi.ts", code: `export const i = 9\n` },
      { path: "../outside.ts", code: `export const f = 6\n` },
      { path: "apps/web/node_modules/x/index.ts", code: `export const g = 7\n` },
    ]
    const meta = {
      "apps/web/tsconfig.json": JSON.stringify({
        compilerOptions: {
          baseUrl: "./src",
          paths: {
            "@app/exact": ["./exact-win.ts"],
            "@app/sub/*": ["./sub-win/*"],
            "@app/*": ["./gen/*"],
            "@app/escape": ["../../../../outside.ts"],
            "@app/nm": ["../node_modules/x/index.ts"],
            "@app/dts": ["./gen/dts"],
            "*/*/*": ["./multi.ts"],
          },
        },
      }),
    }
    const resolved = await projectPaths(ts, files, makeMapReader(meta))
    const imps = resolved[0]!.imports!
    expect(imps.get("@app/exact")).toBe("apps/web/src/exact-win.ts")
    expect(imps.get("@app/sub/item")).toBe("apps/web/src/sub-win/item.ts")
    expect(imps.get("@app/other")).toBe("apps/web/src/gen/other.ts")
    expect(imps.get("@app/jsmod.js")).toBe("apps/web/src/gen/jsmod.ts")
    expect(imps.get("@app/dir")).toBe("apps/web/src/gen/dir/index.ts")
    expect(imps.get("@app/dts")).toBe("apps/web/src/gen/dts.ts")
    expect(imps.get("@app/escape")).toBeUndefined()
    expect(imps.get("@app/nm")).toBeUndefined()
    expect(imps.get("a/b/c")).toBeUndefined()
    expect(imps.get("lodash")).toBeUndefined()
  })

  test("preserves target resolution when renaming alias prefix and prioritizes target array order", async () => {
    const ts = (await loadTypeScript())!
    const mk = (alias: string) => [
      { path: "src/entry.ts", code: `import { v } from "${alias}/mod"\nexport { v }\n` },
      { path: "src/first/mod.ts", code: `export const v = 1\n` },
      { path: "src/second/mod.ts", code: `export const v = 2\n` },
    ]
    const rA = await projectPaths(
      ts,
      mk("@alpha"),
      makeMapReader({ "tsconfig.json": JSON.stringify({ compilerOptions: { paths: { "@alpha/*": ["./src/first/*", "./src/second/*"] } } }) })
    )
    const rB = await projectPaths(
      ts,
      mk("@renamed"),
      makeMapReader({ "tsconfig.json": JSON.stringify({ compilerOptions: { paths: { "@renamed/*": ["./src/first/*", "./src/second/*"] } } }) })
    )
    expect(rA[0]!.imports!.get("@alpha/mod")).toBe("src/first/mod.ts")
    expect(rB[0]!.imports!.get("@renamed/mod")).toBe("src/first/mod.ts")
  })

  test("batches parseSources for AstCache objects instead of falling back to per-file get()", async () => {
    const ts = (await loadTypeScript())!
    let parseSourcesCalls = 0
    let getCalls = 0
    const fakeTs = {
      ...ts,
      parseSources: async (items: readonly { readonly path: string; readonly code: string }[]) => {
        parseSourcesCalls++
        return await ts.parseSources(items)
      },
    }
    const cache: AstCache = {
      get: async (p, c) => {
        getCalls++
        return await ts.parseSource(p, c)
      },
      has: () => false,
      clear: () => {},
      size: () => 0,
    }
    const files = [
      { path: "src/a.ts", code: `import { b } from "@/b"\nexport { b }\n` },
      { path: "src/b.ts", code: `export const b = 1\n` },
      { path: "src/c.ts", code: `import { b } from "@/b"\nexport const c = b + 1\n` },
    ]
    const out = await projectPaths(fakeTs, files, makeMapReader({ "tsconfig.json": JSON.stringify({ compilerOptions: { paths: { "@/*": ["./src/*"] } } }) }), cache)
    expect(parseSourcesCalls).toBe(1)
    expect(getCalls).toBe(0)
    expect(out[0]!.imports!.get("@/b")).toBe("src/b.ts")
    expect(out[2]!.imports!.get("@/b")).toBe("src/b.ts")
  })

  test("attachFrameworkImports preserves sourceFile and reuses astCache with non-empty monorepo prefix", async () => {
    const ts = (await loadTypeScript())!
    const repo = mkdtempSync(join(tmpdir(), "sp-prefix-cache-"))
    try {
      const appDir = join(repo, "apps/web")
      mkdirSync(join(repo, ".git"), { recursive: true })
      mkdirSync(join(appDir, "src"), { recursive: true })
      writeFileSync(join(appDir, "tsconfig.json"), JSON.stringify({ compilerOptions: { paths: { "@/*": ["./src/*"] } } }))
      const aCode = `import { b } from "@/b"\nexport { b }\n`
      const bCode = `export const b = 42\n`
      writeFileSync(join(appDir, "src/a.ts"), aCode)
      writeFileSync(join(appDir, "src/b.ts"), bCode)
      const astCache = createAstCache(ts)
      const sfA = await astCache.get("src/a.ts", aCode)
      const sfB = await astCache.get("src/b.ts", bCode)
      let parseSourcesCalls = 0
      const spyTs = {
        ...ts,
        parseSources: async (items: readonly { readonly path: string; readonly code: string }[]) => {
          parseSourcesCalls++
          return await ts.parseSources(items)
        },
      }
      const linked = await attachFrameworkImports(
        {
          project: {
            rootDir: appDir,
            files: ["src/a.ts", "src/b.ts"],
            readFile: (p) => (p === "tsconfig.json" ? JSON.stringify({ compilerOptions: { paths: { "@/*": ["./src/*"] } } }) : undefined),
          },
          codeFiles: [
            { path: "src/a.ts", code: aCode, sourceFile: sfA },
            { path: "src/b.ts", code: bCode, sourceFile: sfB },
          ],
          tsxFiles: [],
          astCache,
          allProjectPaths: ["src/a.ts", "src/b.ts"],
        },
        spyTs
      )
      expect(parseSourcesCalls).toBe(0)
      expect(linked.ctx.codeFiles[0]!.imports?.get("@/b")).toBe("src/b.ts")
    } finally {
      rmSync(repo, { recursive: true, force: true })
    }
  })
})

describe("collectImportedProjectFiles cache reuse and Next.js shared DataflowProgram", () => {
  test("collectImportedProjectFiles reuses astCache and honors maxHops", async () => {
    const ts = (await loadTypeScript())!
    const astCache = createAstCache(ts)
    const files = [
      { path: "src/a.ts", code: `import { b } from "./b"\nexport { b }\n` },
      { path: "src/b.ts", code: `import { c } from "./c"\nexport { c }\n` },
      { path: "src/c.ts", code: `export const c = 1\n` },
    ]
    await Promise.all(files.map((f) => astCache.get(f.path, f.code)))
    let cacheGetCalls = 0
    const spyCache: AstCache = {
      get: async (p, c) => {
        cacheGetCalls++
        return await astCache.get(p, c)
      },
      has: (p, c) => astCache.has(p, c),
      clear: () => astCache.clear(),
      size: () => astCache.size(),
    }
    const all = await collectImportedProjectFiles(ts, "src/a.ts", files[0]!.code, files, 4, spyCache)
    expect(all.map((f) => f.path)).toEqual(["src/a.ts", "src/b.ts", "src/c.ts"])
    expect(cacheGetCalls).toBe(3)
    const oneHop = await collectImportedProjectFiles(ts, "src/a.ts", files[0]!.code, files, 1, spyCache)
    expect(oneHop.map((f) => f.path)).toEqual(["src/a.ts", "src/b.ts"])
  })

  test("nextjsFrameworkPlugin detects unauthenticated vs authenticated Server Actions across relative imports", async () => {
    const files = [
      {
        path: "src/lib/auth.ts",
        code: [
          `/** @screenproof-identity */ declare function getSession(): Promise<{ id: string } | null>`,
          `export async function requireUser() {`,
          `  const s = await getSession()`,
          `  if (!s) throw new Error("401 unauthorized")`,
          `  return s`,
          `}`,
        ].join("\n"),
      },
      {
        path: "src/lib/db.ts",
        code: `/** @screenproof-persistence */ export declare const db: { user: { delete: (args: { where: { id: string } }) => Promise<void> } }\n`,
      },
      {
        path: "src/actions/safe.ts",
        code: `"use server"\nimport { requireUser } from "../lib/auth"\nimport { db } from "../lib/db"\nexport async function safeDelete(id: string) {\n  await requireUser()\n  await db.user.delete({ where: { id } })\n}\n`,
      },
      {
        path: "src/actions/bad.ts",
        code: `"use server"\nimport { db } from "../lib/db"\nexport async function badDelete(id: string) {\n  await db.user.delete({ where: { id } })\n}\n`,
      },
    ]
    const out = await nextjsFrameworkPlugin.verify({
      project: { rootDir: ".", files: files.map((f) => f.path), readFile: (p) => files.find((f) => f.path === p)?.code },
      codeFiles: files,
      tsxFiles: [],
      allProjectPaths: files.map((f) => f.path),
      enabledRuleIds: new Set(["nextjs/server-action-auth"]),
    })
    expect(out.findings.some((f) => f.code === "nextjs/server-action-auth" && f.severity === "error" && f.location.startsWith("src/actions/bad.ts"))).toBe(true)
    expect(out.findings.some((f) => f.code === "nextjs/server-action-auth" && f.severity === "error" && f.location.startsWith("src/actions/safe.ts"))).toBe(false)
    expect(out.proved.some((p) => p.ruleId === "nextjs/server-action-auth" && p.subject === "safeDelete")).toBe(true)
  }, 30_000)

  test("asAnalysisPlugin checks cue before calling attachFrameworkImports", async () => {
    let readCalls = 0
    const res = await runRules({
      target: ".",
      project: {
        rootDir: ".",
        files: ["src/plain.ts"],
        readFile: (p: string) => {
          if (p !== "src/plain.ts") {
            readCalls++
            return undefined
          }
          return `export const x = 1\n`
        },
      },
      config: { rules: { "nextjs/server-action-auth": "error" } },
      builtInPlugins: [asAnalysisPlugin(nextjsFrameworkPlugin)],
    })
    expect(readCalls).toBe(0)
    expect(res.trustBoundary.filter((b) => b.surface.startsWith("module-resolver:"))).toEqual([])
  })
})

describe("monorepo ancestor framework detection in fs-scan", () => {
  test("subproject with package.json inherits only imported ancestor deps (exact + subpath) and detects peerDependencies", () => {
    withTempDir((repo) => {
      const app = join(repo, "apps/angular-app")
      const lib = join(repo, "packages/lib")
      const bare = join(repo, "apps/no-pkg")
      mkdirSync(join(repo, ".git"), { recursive: true })
      mkdirSync(join(app, "src"), { recursive: true })
      mkdirSync(join(lib, "src"), { recursive: true })
      mkdirSync(join(bare, "src"), { recursive: true })
      writeFileSync(
        join(repo, "package.json"),
        JSON.stringify({
          private: true,
          dependencies: { "@angular/core": "18.0.0", react: "18.0.0", "react-dom": "18.0.0" },
          devDependencies: { astro: "4.0.0", effect: "3.0.0", express: "4.0.0" },
        })
      )
      // Subproject with package.json importing @angular/core/testing (subpath) and mentioning react only in a comment
      writeFileSync(join(app, "package.json"), JSON.stringify({ name: "app", private: true }))
      writeFileSync(join(app, "src/main.ts"), `// from "react"\nimport { TestBed } from "@angular/core/testing"\nexport { TestBed }\n`)
      expect(detectProjectFeatures(app, ["src/main.ts"]).frameworks).toEqual(["angular"])

      // Subproject with peerDependencies declaring @angular/core
      writeFileSync(join(lib, "package.json"), JSON.stringify({ name: "lib", peerDependencies: { "@angular/core": "^18.0.0" } }))
      writeFileSync(join(lib, "src/index.ts"), `export const x = 1\n`)
      expect(detectProjectFeatures(lib, ["src/index.ts"]).frameworks).toEqual(["angular"])

      // Subproject WITHOUT package.json inherits ancestor deps as fallback
      writeFileSync(join(bare, "src/index.ts"), `export const x = 1\n`)
      expect(detectProjectFeatures(bare, ["src/index.ts"]).frameworks).toContain("angular")
    })
  })

  test("real OSS monorepo detection matches actual project frameworks", () => {
    const cases: readonly (readonly [string, readonly string[]])[] = [
      ["/Users/contra/Projects/screenproof-oss-audit/framework-sweep/repos/analog/apps/analog-app", ["angular"]],
      ["/Users/contra/Projects/screenproof-oss-audit/framework-sweep/repos/analog/packages/router", ["angular"]],
      ["/Users/contra/Projects/screenproof-oss-audit/framework-sweep/repos/ngrx-platform/modules/signals", ["angular"]],
      ["/Users/contra/Projects/screenproof-oss-audit/framework-sweep/repos/ngrx-platform/modules/effects", ["angular"]],
      ["/Users/contra/Projects/screenproof-oss-audit/repos/documenso/packages/prisma", ["db", "prisma"]],
      ["/Users/contra/Projects/screenproof-oss-audit/framework-sweep/repos/angular-spotify/apps/angular-spotify", ["angular"]],
      ["/Users/contra/Projects/screenproof-oss-audit/wide/repos/bluesky", ["react", "expo"]],
    ]
    for (const [dir, expected] of cases) {
      if (!existsSync(dir)) continue
      const scan = scanProjectFiles(dir, { maxFiles: 300 })
      expect(detectProjectFeatures(scan.rootDir, scan.files).frameworks).toEqual(expected)
    }
  })
})
