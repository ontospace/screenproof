import { describe, expect, test } from "bun:test"
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join } from "node:path"
import { createWorkspaceContextReader, detectProjectFeatures } from "../src/bin/fs-scan"
import { getFrameworkPlugin, registerFrameworkPlugin, runFrameworkPlugins, unregisterFrameworkPlugin } from "../src/frameworks/index"
import { reactFrameworkPlugin } from "../src/frameworks/react/plugin"
import type { FrameworkSourceFile } from "../src/frameworks/types"
import { loadTypeScript } from "../src/verify/ast-utils"
import { runAutoExtractAudit } from "../src/verify/auto-extract-audit"
import { runAutoProofs } from "../src/verify/auto-proof"
import { collectImportedProjectFiles } from "../src/verify/auth-guard-imports"
import { projectInputs, projectPaths, resolveProjectModules, runtimeImport } from "../src/verify/ts-dataflow/resolver"

const makeMapReader = (entries: Record<string, string>) => (path: string) => entries[path]

const withTempDir = (fn: (dir: string) => void): void => {
  const dir = mkdtempSync(join(tmpdir(), "sp-unified-res-"))
  try {
    fn(dir)
  } finally {
    rmSync(dir, { recursive: true, force: true })
  }
}

describe("package.json #imports resolution", () => {
  test("matches exact keys, longest prefix, import/default conditions, and rejects unsafe targets", () => {
    const pkg = {
      imports: {
        "#util/title": "./src/util/title/index.ts",
        "#util/*": "./src/util/*.ts",
        "#app/services/*": "./src/app/services/*.ts",
        "#app/*": "./src/app/*.js",
        "#cond": { production: "./src/prod.ts", import: "./src/esm.ts", default: "./src/cjs.ts" },
        "#types-only": { types: "./src/types.d.ts" },
        "#blocked": null,
        "#internal/*": null,
        "#ext": "some-external-pkg/sub",
        "#escape": "../outside.ts",
        "#nm": "./node_modules/evil/index.js",
      },
    }
    expect(runtimeImport(pkg, "#util/title")).toBe("src/util/title/index.ts")
    expect(runtimeImport(pkg, "#util/ssrf")).toBe("src/util/ssrf.ts")
    expect(runtimeImport(pkg, "#app/services/auth")).toBe("src/app/services/auth.ts")
    expect(runtimeImport(pkg, "#app/entry")).toBe("src/app/entry.js")
    expect(runtimeImport(pkg, "#cond")).toBe("src/esm.ts")
    expect(runtimeImport(pkg, "#types-only")).toBeUndefined()
    expect(runtimeImport(pkg, "#blocked")).toBeNull()
    expect(runtimeImport(pkg, "#internal/secret")).toBeNull()
    expect(runtimeImport(pkg, "#ext")).toBeNull()
    expect(runtimeImport(pkg, "#escape")).toBeNull()
    expect(runtimeImport(pkg, "#nm")).toBeNull()
    expect(runtimeImport(pkg, "#")).toBeNull()
    expect(runtimeImport(pkg, "#/abs")).toBeNull()
    expect(runtimeImport(pkg, "#../up")).toBeNull()
    expect(runtimeImport(pkg, "#util/node_modules/x")).toBeNull()
  })

  test("exact JS target wins when both .js and .ts exist; substitutes .ts with premise only when .js is absent", async () => {
    const ts = (await loadTypeScript())!
    const files = [
      { path: "src/app.ts", code: `import { a } from "#dual"\nimport { b } from "#title"\nimport { c } from "#missing"\nexport const sum = a + b + c\n` },
      { path: "src/dual.js", code: `export const a = 1\n` },
      { path: "src/dual.ts", code: `export const a = 2\n` },
      { path: "src/title/index.ts", code: `export const b = 3\n` },
    ]
    const meta = {
      "package.json": JSON.stringify({
        imports: {
          "#dual": "./src/dual.js",
          "#title": "./src/title/index.js",
          "#missing": "./src/missing.js",
          "#*": "./src/*.ts",
        },
      }),
    }
    const linked = await resolveProjectModules(ts, files, makeMapReader(meta))
    const appImports = linked.files[0]!.imports!
    expect(appImports.get("#dual")).toBe("src/dual.js")
    expect(appImports.get("#title")).toBe("src/title/index.ts")
    expect(appImports.get("#missing")).toBeUndefined()

    const boundaries = linked.linkedBoundaries()
    expect(boundaries.some((b) => b.surface === "module-resolver:imports:src/dual.js")).toBe(true)
    const subBoundary = boundaries.find((b) => b.surface === "module-resolver:imports:src/title/index.ts")
    expect(subBoundary?.reason).toContain("substitutes the TypeScript source src/title/index.ts")

    // Bare projectPaths (no premise channel) must NOT substitute .js -> .ts
    const direct = await projectPaths(ts, files, makeMapReader(meta))
    expect(direct[0]!.imports!.get("#dual")).toBe("src/dual.js")
    expect(direct[0]!.imports!.get("#title")).toBeUndefined()
  })

  test("nearest package.json shadows parent package.json for #imports", async () => {
    const ts = (await loadTypeScript())!
    const files = [
      { path: "packages/sub/src/index.ts", code: `import { x } from "#root-only"\nimport { y } from "#local"\nexport const out = x + y\n` },
      { path: "packages/sub/src/local.ts", code: `export const y = 1\n` },
      { path: "src/root-only.ts", code: `export const x = 2\n` },
    ]
    const meta = {
      "package.json": JSON.stringify({ imports: { "#root-only": "./src/root-only.ts" } }),
      "packages/sub/package.json": JSON.stringify({ name: "sub", imports: { "#local": "./src/local.ts" } }),
    }
    const linked = await resolveProjectModules(ts, files, makeMapReader(meta))
    expect(linked.files[0]!.imports!.get("#local")).toBe("packages/sub/src/local.ts")
    expect(linked.files[0]!.imports!.get("#root-only")).toBeUndefined()
  })
})

describe("tsconfig paths, baseUrl, and workspace resolution", () => {
  test("resolves explicit paths with baseUrl without capturing unrelated bare packages", async () => {
    const ts = (await loadTypeScript())!
    const files = [
      { path: "apps/api/src/router.ts", code: `import { init } from "@api/trpc/init"\nimport { map } from "lodash"\nexport { init, map }\n` },
      { path: "apps/api/src/trpc/init.ts", code: `export const init = () => 1\n` },
      { path: "apps/api/src/lodash.ts", code: `export const map = () => 2\n` },
    ]
    const meta = {
      "apps/api/tsconfig.json": JSON.stringify({
        compilerOptions: { baseUrl: ".", paths: { "@api/*": ["./src/*"] } },
      }),
    }
    const linked = await projectInputs(ts, files, makeMapReader(meta))
    expect(linked.files[0]!.imports!.get("@api/trpc/init")).toBe("apps/api/src/trpc/init.ts")
    expect(linked.files[0]!.imports!.get("lodash")).toBeUndefined()
    const premises = linked.premises([{ fileName: "apps/api/src/router.ts" } as never], "apps/api/src/router.ts")
    expect(premises.some((p) => p.surface === "auto-proof:paths@apps/api/src/router.ts")).toBe(true)
  })

  test("links declared pnpm workspace packages, enforces null exports, version ranges, and node_modules overrides", async () => {
    const ts = (await loadTypeScript())!
    const files = [
      {
        path: "packages/platform/node-shared/src/mod.ts",
        code: `import { E } from "effect/crypto/CryptoError"\nimport { S } from "effect/internal/secret"\nimport { U } from "undeclared/x"\nexport { E, S, U }\n`,
      },
      { path: "packages/effect/src/crypto/CryptoError.ts", code: `export const E = 1\n` },
      { path: "packages/effect/src/internal/secret.ts", code: `export const S = 2\n` },
      { path: "packages/undeclared/src/x.ts", code: `export const U = 3\n` },
    ]
    const baseMeta: Record<string, string> = {
      "pnpm-workspace.yaml": "packages:\n  - packages/*\n  - packages/platform/*\n",
      "package.json": JSON.stringify({ name: "mono", private: true }),
      "packages/platform/node-shared/package.json": JSON.stringify({
        name: "@effect/platform-node-shared",
        version: "4.0.0",
        devDependencies: { effect: "workspace:^" },
      }),
      "packages/effect/package.json": JSON.stringify({
        name: "effect",
        version: "4.2.3",
        exports: { "./*": "./src/*.ts", "./internal/*": null },
      }),
      "packages/undeclared/package.json": JSON.stringify({ name: "undeclared", version: "1.0.0", exports: { "./*": "./src/*.ts" } }),
    }
    const ok = await resolveProjectModules(ts, files, makeMapReader(baseMeta))
    expect(ok.files[0]!.imports!.get("effect/crypto/CryptoError")).toBe("packages/effect/src/crypto/CryptoError.ts")
    expect(ok.files[0]!.imports!.get("effect/internal/secret")).toBeUndefined()
    expect(ok.files[0]!.imports!.get("undeclared/x")).toBeUndefined()

    // Local node_modules override must block workspace link
    const overridden = await resolveProjectModules(
      ts,
      files,
      makeMapReader({ ...baseMeta, "packages/platform/node-shared/node_modules/effect/package.json": JSON.stringify({ name: "effect", version: "4.2.3" }) })
    )
    expect(overridden.files[0]!.imports!.get("effect/crypto/CryptoError")).toBeUndefined()

    // Incompatible version constraint must block workspace link
    const badVer = await resolveProjectModules(
      ts,
      files,
      makeMapReader({
        ...baseMeta,
        "packages/platform/node-shared/package.json": JSON.stringify({
          name: "@effect/platform-node-shared",
          devDependencies: { effect: "workspace:^5.0.0" },
        }),
      })
    )
    expect(badVer.files[0]!.imports!.get("effect/crypto/CryptoError")).toBeUndefined()
  })

  test("stays pure without readExternalWorkspaceSource and loads sibling only when explicitly opted in", async () => {
    const ts = (await loadTypeScript())!
    const files = [{ path: "packages/app/src/index.ts", code: `import { E } from "effect/crypto/CryptoError"\nexport { E }\n` }]
    const meta = {
      "pnpm-workspace.yaml": "packages:\n  - packages/*\n",
      "package.json": JSON.stringify({ name: "mono", private: true }),
      "packages/app/package.json": JSON.stringify({ name: "app", dependencies: { effect: "workspace:^" } }),
    }
    const extra = new Map([["packages/effect/package.json", JSON.stringify({ name: "effect", version: "4.2.3", exports: { "./*": "./src/*.ts" } })]])

    const pure = await resolveProjectModules(ts, files, makeMapReader(meta), { extraPackageManifests: extra })
    expect(pure.files[0]!.imports!.get("effect/crypto/CryptoError")).toBeUndefined()
    expect(pure.externalSources.size).toBe(0)

    const optedIn = await resolveProjectModules(ts, files, makeMapReader(meta), {
      extraPackageManifests: extra,
      readExternalWorkspaceSource: (p) => (p === "packages/effect/src/crypto/CryptoError.ts" ? "export const E = 1\n" : undefined),
    })
    expect(optedIn.files[0]!.imports!.get("effect/crypto/CryptoError")).toBe("packages/effect/src/crypto/CryptoError.ts")
    expect(optedIn.externalSources.has("packages/effect/src/crypto/CryptoError.ts")).toBe(true)
    expect(optedIn.linkedBoundaries().some((b) => b.reason.includes("sibling workspace package"))).toBe(true)
  })
})

describe("collectImportedProjectFiles and runFrameworkPlugins integration", () => {
  test("collectImportedProjectFiles follows file.imports transitively and falls back to relative imports", async () => {
    const ts = (await loadTypeScript())!
    const projectFiles = [
      { path: "src/route.ts", code: `import { check } from "#util/auth"\nexport const r = check\n`, imports: new Map([["#util/auth", "src/util/auth.ts"]]) },
      { path: "src/util/auth.ts", code: `import { verify } from "@api/verify"\nexport const check = verify\n`, imports: new Map([["@api/verify", "src/verify.ts"]]) },
      { path: "src/verify.ts", code: `import { leaf } from "./leaf"\nexport const verify = leaf\n` },
      { path: "src/leaf.ts", code: `export const leaf = true\n` },
    ]
    const all = await collectImportedProjectFiles(ts, "src/route.ts", projectFiles[0]!.code, projectFiles, 4)
    expect(all.map((f) => f.path)).toEqual(["src/route.ts", "src/util/auth.ts", "src/verify.ts", "src/leaf.ts"])

    const bounded = await collectImportedProjectFiles(ts, "src/route.ts", projectFiles[0]!.code, projectFiles, 1)
    expect(bounded.map((f) => f.path)).toEqual(["src/route.ts", "src/util/auth.ts"])
  })

  test("runFrameworkPlugins populates FrameworkSourceFile.imports once and preserves caller imports", async () => {
    const id = "__test-unified-resolver-plugin__"
    let observed: readonly FrameworkSourceFile[] = []
    registerFrameworkPlugin({
      apiVersion: 1,
      id,
      displayName: "Test Unified Resolver",
      phase: "extract",
      packages: [],
      kernels: [],
      rules: [],
      cue: () => true,
      verify: async (ctx) => {
        observed = ctx.codeFiles
        return { findings: [], proved: [], coveredRuleIds: new Set(), trustBoundary: [] }
      },
    })
    try {
      const preset = new Map([["#pre", "src/other.ts"]])
      const files = [
        { path: "src/entry.ts", code: `import { v } from "#util/v"\nexport { v }\n` },
        { path: "src/util/v.ts", code: `export const v = 1\n` },
        { path: "src/pre.ts", code: `import { o } from "#pre"\nexport { o }\n`, imports: preset },
      ]
      const meta: Record<string, string> = {
        "package.json": JSON.stringify({ imports: { "#util/*": "./src/util/*.ts" } }),
        ...Object.fromEntries(files.map((f) => [f.path, f.code])),
      }
      const out = await runFrameworkPlugins({
        project: { rootDir: ".", files: files.map((f) => f.path), readFile: makeMapReader(meta) },
        codeFiles: files,
        tsxFiles: [],
        allProjectPaths: files.map((f) => f.path),
      })
      expect(getFrameworkPlugin(id)).toBeDefined()
      expect(observed.find((f) => f.path === "src/entry.ts")?.imports?.get("#util/v")).toBe("src/util/v.ts")
      expect(observed.find((f) => f.path === "src/pre.ts")?.imports).toBe(preset)
      expect(out.trustBoundary.some((b) => b.surface === "module-resolver:imports:src/util/v.ts")).toBe(true)
    } finally {
      unregisterFrameworkPlugin(id)
    }
  })
})

describe("ancestor metadata and Expo fallback in fs-scan", () => {
  test("detectProjectFeatures inherits ancestor deps inside .git, stops at .git, and detects expo imports", () => {
    withTempDir((outer) => {
      writeFileSync(join(outer, "package.json"), JSON.stringify({ dependencies: { vue: "^3.0.0" } }))
      const repo = join(outer, "repo")
      const app = join(repo, "apps/web")
      mkdirSync(join(repo, ".git"), { recursive: true })
      mkdirSync(join(app, "src"), { recursive: true })
      writeFileSync(join(repo, "package.json"), JSON.stringify({ exports: "./index.js", dependencies: { "@angular/core": "17.0.0" } }))
      writeFileSync(join(app, "src/main.ts"), `export const x = 1\n`)

      const features = detectProjectFeatures(app, ["src/main.ts"])
      expect(features.frameworks).toContain("angular")
      expect(features.frameworks).not.toContain("vue")
      expect(features.isLibrary).toBe(false)

      const expoDir = join(repo, "apps/mobile")
      mkdirSync(join(expoDir, "src"), { recursive: true })
      writeFileSync(join(expoDir, "src/app.tsx"), `import { Stack } from "expo-router"\nexport const App = () => Stack\n`)
      expect(detectProjectFeatures(expoDir, ["src/app.tsx"]).frameworks).toContain("expo")
    })
  })

  test("createWorkspaceContextReader blocks traversal, node_modules, non-metadata, and escaping symlinks", () => {
    withTempDir((outer) => {
      writeFileSync(join(outer, "secret.ts"), `export const secret = 1\n`)
      const repo = join(outer, "repo")
      const pkg = join(repo, "packages/a")
      mkdirSync(join(repo, ".git"), { recursive: true })
      mkdirSync(pkg, { recursive: true })
      mkdirSync(join(repo, "node_modules/foo"), { recursive: true })
      writeFileSync(join(repo, "package.json"), JSON.stringify({ private: true, workspaces: ["packages/*"] }))
      writeFileSync(join(repo, "node_modules/foo/package.json"), JSON.stringify({ name: "foo" }))
      symlinkSync(join(outer, "secret.ts"), join(repo, "packages/a/escape.ts"))

      const reader = createWorkspaceContextReader(pkg)!
      expect(reader).toBeDefined()
      expect(reader.readMetadata("../package.json")).toBeUndefined()
      expect(reader.readMetadata("node_modules/foo/package.json")).toBeUndefined()
      expect(reader.readMetadata("packages/a/escape.ts")).toBeUndefined()
      expect(reader.readWorkspaceSource("packages/a/escape.ts")).toBeUndefined()
      expect(reader.readMetadata("package.json")).toContain("packages/*")
    })
  })
})

describe("real OSS target verification", () => {
  const actualDir = "/Users/contra/Projects/screenproof-oss-audit/repos/actual/packages/sync-server"
  const middayDir = "/Users/contra/Projects/screenproof-oss-audit/repos/midday/apps/api"
  const effectDir = "/Users/contra/Projects/screenproof-oss-audit/framework-sweep/repos/effect/packages/platform/node-shared"
  const angularDir = "/Users/contra/Projects/screenproof-oss-audit/framework-sweep/repos/angular-spotify/apps/angular-spotify"

  test("actual/packages/sync-server resolves #imports including exact .js and absent-.js -> .ts substitution", async () => {
    if (!existsSync(actualDir)) return
    const ts = (await loadTypeScript())!
    const paths = ["src/app-simplefin/app-simplefin.ts", "src/util/ssrf.ts", "src/account-db.js", "src/util/title/index.ts", "src/util/validate-user.ts", "src/load-config.ts"]
    const probe = {
      path: "src/probe.ts",
      code: `import "#util/ssrf"\nimport "#account-db"\nimport "#load-config"\nimport "#util/title"\n`,
    }
    const files = [probe, ...paths.map((p) => ({ path: p, code: readFileSync(join(actualDir, p), "utf8") }))]
    const linked = await resolveProjectModules(ts, files, (p) => {
      const full = join(actualDir, p)
      return existsSync(full) ? readFileSync(full, "utf8") : undefined
    })
    const imports = linked.files[0]!.imports!
    expect(imports.get("#util/ssrf")).toBe("src/util/ssrf.ts")
    expect(imports.get("#account-db")).toBe("src/account-db.js")
    expect(imports.get("#load-config")).toBe("src/load-config.ts")
    expect(imports.get("#util/title")).toBe("src/util/title/index.ts")
    expect(linked.linkedBoundaries().some((b) => b.reason.includes("substitutes the TypeScript source src/util/title/index.ts"))).toBe(true)
  })

  test("midday/apps/api resolves @api/* tsconfig paths", async () => {
    if (!existsSync(middayDir)) return
    const ts = (await loadTypeScript())!
    const paths = ["src/rest/routers/tags.ts", "src/rest/types.ts", "src/schemas/tags.ts", "src/utils/validate-response.ts"]
    const files = paths.map((p) => ({ path: p, code: readFileSync(join(middayDir, p), "utf8") }))
    const linked = await resolveProjectModules(ts, files, (p) => {
      const full = join(middayDir, p)
      return existsSync(full) ? readFileSync(full, "utf8") : undefined
    })
    const tagsImports = linked.files[0]!.imports!
    expect(tagsImports.get("@api/rest/types")).toBe("src/rest/types.ts")
    expect(tagsImports.get("@api/schemas/tags")).toBe("src/schemas/tags.ts")
    expect(tagsImports.get("@api/utils/validate-response")).toBe("src/utils/validate-response.ts")
  })

  test("effect/packages/platform/node-shared resolves sibling effect workspace exports via runFrameworkPlugins", async () => {
    if (!existsSync(effectDir)) return
    const id = "__test-effect-oss-resolver__"
    let observed: readonly FrameworkSourceFile[] = []
    registerFrameworkPlugin({
      apiVersion: 1,
      id,
      displayName: "Effect OSS Probe",
      phase: "extract",
      packages: [],
      kernels: [],
      rules: [],
      cue: () => true,
      verify: async (ctx) => {
        observed = ctx.codeFiles
        return { findings: [], proved: [], coveredRuleIds: new Set(), trustBoundary: [] }
      },
    })
    try {
      const probePath = "src/NodeClusterSocket.ts"
      const files = [{ path: probePath, code: readFileSync(join(effectDir, probePath), "utf8") }]
      const out = await runFrameworkPlugins({
        project: {
          rootDir: effectDir,
          files: [probePath],
          readFile: (p) => (existsSync(join(effectDir, p)) ? readFileSync(join(effectDir, p), "utf8") : undefined),
        },
        codeFiles: files,
        tsxFiles: [],
        allProjectPaths: [probePath],
      })
      const imports = observed[0]?.imports
      expect(imports?.get("effect/Effect")).toBe("packages/effect/src/Effect.ts")
      expect(imports?.get("effect/cluster/Runners")).toBe("packages/effect/src/cluster/Runners.ts")
      expect(out.trustBoundary.some((b) => b.surface === "module-resolver:workspace:ancestor-metadata")).toBe(true)
      expect(out.trustBoundary.some((b) => b.reason.includes("sibling workspace package"))).toBe(true)
    } finally {
      unregisterFrameworkPlugin(id)
    }
  })

  test("angular-spotify/apps/angular-spotify detects angular from monorepo root package.json", () => {
    if (!existsSync(angularDir)) return
    const features = detectProjectFeatures(angularDir, ["src/main.ts"])
    expect(features.frameworks).toContain("angular")
    expect(features.isLibrary).toBe(false)
  })
})

describe("end-to-end plugin integration with externalWorkspaceFiles and #imports", () => {
  test("effectFrameworkPlugin resolves Data.TaggedError from sibling workspace package via externalWorkspaceFiles", async () => {
    let seenExternal: readonly FrameworkSourceFile[] = []
    const probeId = "__test-external-ws-probe__"
    registerFrameworkPlugin({
      apiVersion: 1,
      id: probeId,
      displayName: "External Workspace Probe",
      phase: "extract",
      packages: [],
      kernels: [],
      rules: [],
      cue: () => true,
      verify: async (ctx) => {
        seenExternal = ctx.externalWorkspaceFiles ?? []
        return { findings: [], proved: [], coveredRuleIds: new Set(), trustBoundary: [] }
      },
    })
    const repo = mkdtempSync(join(tmpdir(), "sp-unified-ws-"))
    try {
      const appDir = join(repo, "packages/app")
      const errDir = join(repo, "packages/errors")
      mkdirSync(join(repo, ".git"), { recursive: true })
      mkdirSync(join(appDir, "src"), { recursive: true })
      mkdirSync(join(errDir, "src"), { recursive: true })
      writeFileSync(join(repo, "pnpm-workspace.yaml"), "packages:\n  - packages/*\n")
      writeFileSync(join(repo, "package.json"), JSON.stringify({ name: "mono", private: true }))
      writeFileSync(join(errDir, "package.json"), JSON.stringify({ name: "@acme/errors", version: "1.0.0", exports: { "./*": "./src/*.ts" } }))
      writeFileSync(join(errDir, "src/ApiError.ts"), `import { Data } from "effect"\nexport class ApiError extends Data.TaggedError("ApiError")<{ readonly status: number }> {}\n`)
      writeFileSync(join(appDir, "package.json"), JSON.stringify({ name: "@acme/app", version: "1.0.0", dependencies: { "@acme/errors": "workspace:^", effect: "^4.0.0" } }))
      const entryCode = [
        `import { Effect } from "effect"`,
        `import { ApiError } from "@acme/errors/ApiError"`,
        `export const apiFail = (status: number) => Effect.fail(new ApiError({ status }))`,
        `export const apiRun = Effect.runPromise(Effect.fail(new ApiError({ status: 500 })))`,
        `export const badFail = (msg: string) => Effect.fail(new Error(msg))`,
      ].join("\n")
      writeFileSync(join(appDir, "src/run.ts"), entryCode)
      const out = await runFrameworkPlugins({
        project: {
          rootDir: appDir,
          files: ["src/run.ts"],
          frameworks: ["effect"],
          readFile: (p) => (existsSync(join(appDir, p)) ? readFileSync(join(appDir, p), "utf8") : undefined),
        },
        codeFiles: [{ path: "src/run.ts", code: entryCode }],
        tsxFiles: [],
        allProjectPaths: ["src/run.ts"],
        onlyFiles: new Set(["src/run.ts"]),
      })
      expect(seenExternal.some((f) => f.path === "packages/errors/src/ApiError.ts")).toBe(true)
      expect(out.findings.some((f) => f.meta?.subject === "apiFail")).toBe(false)
      expect(out.findings.some((f) => f.meta?.subject === "apiRun" && f.message === "Typed failure ApiError escapes the Effect.")).toBe(true)
      expect(out.findings.some((f) => f.meta?.subject === "badFail" && f.message === "Typed failure (untagged failure) escapes the Effect.")).toBe(true)
      expect(out.findings.some((f) => f.location.includes("packages/errors"))).toBe(false)
    } finally {
      rmSync(repo, { recursive: true, force: true })
      unregisterFrameworkPlugin(probeId)
    }
  })

  test("httpFrameworkPlugin follows #imports into guard helpers (safe proved, weak refuted)", async () => {
    const files = [
      {
        path: "src/util/strong-guard.ts",
        code: `export function enforceOrigin(u: string) {\n  const parsed = new URL(u)\n  if (parsed.origin !== "https://trusted.example") throw new Error("blocked")\n}\n`,
      },
      {
        path: "src/util/weak-guard.ts",
        code: `export function weakOrigin(u: string) {\n  if (!u.startsWith("https://trusted.example")) throw new Error("blocked")\n}\n`,
      },
      {
        path: "src/routes.ts",
        code: [
          `import express from "express"`,
          `import { enforceOrigin } from "#util/strong-guard"`,
          `import { weakOrigin } from "#util/weak-guard"`,
          `const app = express()`,
          `app.get("/safe", async (req, res) => {`,
          `  const target = String(req.query.url)`,
          `  enforceOrigin(target)`,
          `  res.send(await (await fetch(target)).text())`,
          `})`,
          `app.get("/weak", async (req, res) => {`,
          `  const target = String(req.query.url)`,
          `  weakOrigin(target)`,
          `  res.send(await (await fetch(target)).text())`,
          `})`,
        ].join("\n"),
      },
    ]
    const meta: Record<string, string> = {
      "package.json": JSON.stringify({ imports: { "#util/*": "./src/util/*.ts" } }),
      ...Object.fromEntries(files.map((f) => [f.path, f.code])),
    }
    const out = await runFrameworkPlugins({
      project: { rootDir: ".", files: files.map((f) => f.path), readFile: makeMapReader(meta) },
      codeFiles: files,
      tsxFiles: [],
      allProjectPaths: files.map((f) => f.path),
      onlyFiles: new Set(["src/routes.ts"]),
      enabledRuleIds: new Set(["http/ssrf-url-bypass"]),
    })
    const ssrfErrors = out.findings.filter((f) => f.code === "http/ssrf-url-bypass" && f.severity === "error")
    expect(ssrfErrors.length).toBe(1)
    expect(ssrfErrors[0]!.location).toBe("src/routes.ts:13")
    expect(ssrfErrors[0]!.counterexample?.startsWith("https://trusted.example")).toBe(true)
    const ssrfProved = out.proved.filter((p) => p.ruleId === "http/ssrf-url-bypass")
    expect(ssrfProved.length).toBe(1)
  })

  test("httpFrameworkPlugin follows #util/ssrf in actual/packages/sync-server with 0 SSRF errors", async () => {
    const actualDir = "/Users/contra/Projects/screenproof-oss-audit/repos/actual/packages/sync-server"
    if (!existsSync(actualDir)) return
    const paths = ["src/app-simplefin/app-simplefin.ts", "src/util/ssrf.ts"]
    const files = paths.map((p) => ({ path: p, code: readFileSync(join(actualDir, p), "utf8") }))
    const out = await runFrameworkPlugins({
      project: {
        rootDir: actualDir,
        files: paths,
        readFile: (p) => (existsSync(join(actualDir, p)) ? readFileSync(join(actualDir, p), "utf8") : undefined),
      },
      codeFiles: files,
      tsxFiles: [],
      allProjectPaths: paths,
      onlyFiles: new Set(["src/app-simplefin/app-simplefin.ts"]),
      enabledRuleIds: new Set(["http/ssrf-url-bypass"]),
    })
    expect(out.findings.filter((f) => f.code === "http/ssrf-url-bypass" && f.severity === "error")).toEqual([])
    expect(out.trustBoundary.some((b) => b.surface === "module-resolver:imports:packages/sync-server/src/util/ssrf.ts")).toBe(true)
  })

  test("runAutoProofs resolves #imports via shared ts-dataflow/project-binding (paired safe vs buggy)", async () => {
    const files = [
      {
        path: "src/math/divisor.ts",
        code: `export const safeDenom = (x: number) => (x === 0 ? 1 : x)\nexport const badDenom = (x: number) => x\n`,
      },
      {
        path: "src/entry.ts",
        code: [
          `import { safeDenom, badDenom } from "#math/divisor"`,
          `export const safeDiv = (n: number, d: number) => n / safeDenom(d)`,
          `export const badDiv = (n: number, d: number) => n / badDenom(d)`,
        ].join("\n"),
      },
    ]
    const meta: Record<string, string> = {
      "package.json": JSON.stringify({ imports: { "#math/*": "./src/math/*.ts" } }),
      ...Object.fromEntries(files.map((f) => [f.path, f.code])),
    }
    const res = await runAutoProofs(files, {
      onlyFiles: new Set(["src/entry.ts"]),
      enabledRuleIds: new Set(["ts/div-by-zero"]),
      project: { readFile: makeMapReader(meta) },
    })
    const errors = res.findings.filter((f) => f.code === "ts/div-by-zero" && f.severity === "error")
    expect(errors.length).toBe(1)
    expect(errors[0]!.location).toBe("src/entry.ts:3")
    expect(errors[0]!.level).toBe("smt-proved")
    expect(errors[0]!.counterexample).toBe("d = 0, divisor = 0")
    expect(res.proved.some((p) => p.ruleId === "ts/div-by-zero" && p.subject === "src/entry.ts:2" && p.level === "smt-proved")).toBe(true)
    expect(res.trustBoundary.some((b) => b.surface === "auto-proof:imports@src/entry.ts")).toBe(true)
  })

  test("reactFrameworkPlugin reuses pre-populated f.imports without calling project.readFile, and falls back when missing", async () => {
    let readCalls = 0
    const files = [
      {
        path: "src/App.tsx",
        code: `import { Child } from "#ui/Child"\nexport const App = () => <Child />\n`,
        imports: new Map([["#ui/Child", "src/ui/Child.tsx"]]),
      },
      {
        path: "src/ui/Child.tsx",
        code: `export const Child = () => <div />\n`,
        imports: new Map<string, string>(),
      },
    ]
    await reactFrameworkPlugin.verify({
      project: {
        rootDir: ".",
        files: files.map((f) => f.path),
        readFile: () => {
          readCalls++
          return undefined
        },
      },
      codeFiles: [],
      tsxFiles: files,
      allProjectPaths: files.map((f) => f.path),
      enabledRuleIds: new Set(["deep/react/hook-order"]),
    })
    expect(readCalls).toBe(0)

    let fallbackReadCalls = 0
    const unpopulated = files.map((f) => ({ path: f.path, code: f.code }))
    await reactFrameworkPlugin.verify({
      project: {
        rootDir: ".",
        files: unpopulated.map((f) => f.path),
        readFile: () => {
          fallbackReadCalls++
          return undefined
        },
      },
      codeFiles: [],
      tsxFiles: unpopulated,
      allProjectPaths: unpopulated.map((f) => f.path),
      enabledRuleIds: new Set(["deep/react/hook-order"]),
    })
    expect(fallbackReadCalls).toBeGreaterThan(0)
  })

  test("runAutoExtractAudit (CLI path) attaches imports and externalWorkspaceFiles once and omits boundaries when no plugin matches", async () => {
    const repo = mkdtempSync(join(tmpdir(), "sp-cli-resolver-"))
    try {
      const appDir = join(repo, "packages/app")
      const errDir = join(repo, "packages/errors")
      mkdirSync(join(repo, ".git"), { recursive: true })
      mkdirSync(join(appDir, "src"), { recursive: true })
      mkdirSync(join(errDir, "src"), { recursive: true })
      writeFileSync(join(repo, "pnpm-workspace.yaml"), "packages:\n  - packages/*\n")
      writeFileSync(join(repo, "package.json"), JSON.stringify({ name: "mono", private: true }))
      writeFileSync(join(errDir, "package.json"), JSON.stringify({ name: "@acme/errors", version: "1.0.0", exports: { "./*": "./src/*.ts" } }))
      writeFileSync(join(errDir, "src/ApiError.ts"), `import { Data } from "effect"\nexport class ApiError extends Data.TaggedError("ApiError")<{ readonly status: number }> {}\n`)
      writeFileSync(join(appDir, "package.json"), JSON.stringify({ name: "@acme/app", version: "1.0.0", dependencies: { "@acme/errors": "workspace:^", effect: "^4.0.0" } }))
      const entryCode = [
        `import { Effect } from "effect"`,
        `import { ApiError } from "@acme/errors/ApiError"`,
        `export const apiRun = Effect.runPromise(Effect.fail(new ApiError({ status: 500 })))`,
      ].join("\n")
      writeFileSync(join(appDir, "src/run.ts"), entryCode)
      const sharedCache = new Map()
      const out = await runAutoExtractAudit({
        project: {
          rootDir: appDir,
          files: ["src/run.ts"],
          frameworks: ["effect"],
          readFile: (p) => (existsSync(join(appDir, p)) ? readFileSync(join(appDir, p), "utf8") : undefined),
        },
        enabledRuleIds: new Set(["screenproof/effect-kernel-pipeline-effect"]),
        astCache: sharedCache,
        onlyFiles: new Set(["src/run.ts"]),
      })
      const apiErrBoundaries = out.trustBoundary.filter((b) => b.surface === "module-resolver:workspace:packages/errors/src/ApiError.ts")
      expect(apiErrBoundaries.length).toBe(1)
      expect(out.trustBoundary.some((b) => b.surface === "module-resolver:workspace:ancestor-metadata")).toBe(true)
      expect(out.findings.some((f) => f.message === "Typed failure ApiError escapes the Effect.")).toBe(true)

      // Zero matching framework plugins must emit zero module-resolver boundaries.
      const plainCode = `export const x = 42\n`
      writeFileSync(join(appDir, "src/plain.ts"), plainCode)
      const noneOut = await runAutoExtractAudit({
        project: {
          rootDir: appDir,
          files: ["src/plain.ts"],
          readFile: (p) => (existsSync(join(appDir, p)) ? readFileSync(join(appDir, p), "utf8") : undefined),
        },
        enabledRuleIds: new Set(["screenproof/effect-kernel-pipeline-effect"]),
        astCache: new Map(),
      })
      expect(noneOut.trustBoundary.filter((b) => b.surface.startsWith("module-resolver:"))).toEqual([])
    } finally {
      rmSync(repo, { recursive: true, force: true })
    }
  })

  test("effectFrameworkPlugin keeps recognizing Effect.fail/runPromise when packages/effect/src/Effect.ts and CryptoError.ts are loaded via externalWorkspaceFiles", async () => {
    const repo = mkdtempSync(join(tmpdir(), "sp-effect-ext-src-"))
    try {
      const appDir = join(repo, "packages/app")
      const effDir = join(repo, "packages/effect")
      mkdirSync(join(repo, ".git"), { recursive: true })
      mkdirSync(join(appDir, "src"), { recursive: true })
      mkdirSync(join(effDir, "src/crypto"), { recursive: true })
      writeFileSync(join(repo, "pnpm-workspace.yaml"), "packages:\n  - packages/*\n")
      writeFileSync(join(repo, "package.json"), JSON.stringify({ name: "mono", private: true }))
      writeFileSync(join(effDir, "package.json"), JSON.stringify({ name: "effect", version: "4.2.3", exports: { "./*": "./src/*.ts" } }))
      writeFileSync(
        join(effDir, "src/Effect.ts"),
        `export const fail = <E>(error: E) => ({ _tag: "Fail" as const, error })\nexport const runPromise = async <A>(effect: A) => effect\n`
      )
      writeFileSync(
        join(effDir, "src/crypto/CryptoError.ts"),
        `export class CryptoError { readonly _tag = "CryptoError" as const; constructor(readonly init: { readonly reason: string }) {} }\n`
      )
      writeFileSync(join(appDir, "package.json"), JSON.stringify({ name: "@acme/app", version: "1.0.0", dependencies: { effect: "workspace:^" } }))
      const entryCode = [
        `import * as Eff from "effect/Effect"`,
        `import * as CryptoError from "effect/crypto/CryptoError"`,
        `export const taggedRun = Eff.runPromise(Eff.fail(new CryptoError.CryptoError({ reason: "bad" })))`,
        `export const untaggedFail = (msg: string) => Eff.fail(new Error(msg))`,
        `export const typeOnlyCheck = async () => {`,
        `  return 1`,
        `}`,
      ].join("\n")
      writeFileSync(join(appDir, "src/run.ts"), entryCode)
      const out = await runAutoExtractAudit({
        project: {
          rootDir: appDir,
          files: ["src/run.ts"],
          frameworks: ["effect"],
          readFile: (p) => (existsSync(join(appDir, p)) ? readFileSync(join(appDir, p), "utf8") : undefined),
        },
        enabledRuleIds: new Set(["screenproof/effect-kernel-pipeline-effect"]),
        astCache: new Map(),
        onlyFiles: new Set(["src/run.ts"]),
      })
      expect(out.trustBoundary.some((b) => b.surface === "module-resolver:workspace:packages/effect/src/Effect.ts")).toBe(true)
      expect(out.trustBoundary.some((b) => b.surface === "module-resolver:workspace:packages/effect/src/crypto/CryptoError.ts")).toBe(true)
      expect(out.findings.some((f) => f.message.includes("CryptoError.CryptoError is unavailable"))).toBe(false)
      expect(
        out.findings.some(
          (f) => f.meta?.subject === "taggedRun" && f.severity === "error" && f.level === "bounded-model-checked" && f.message === "Typed failure CryptoError escapes the Effect."
        )
      ).toBe(true)
      expect(
        out.findings.some(
          (f) =>
            f.meta?.subject === "untaggedFail" &&
            f.severity === "error" &&
            f.level === "bounded-model-checked" &&
            f.message === "Typed failure (untagged failure) escapes the Effect."
        )
      ).toBe(true)
    } finally {
      rmSync(repo, { recursive: true, force: true })
    }
  })

  test("sibling workspace class extending an unresolved relative import reports inconclusive instead of false (untagged failure)", async () => {
    const repo = mkdtempSync(join(tmpdir(), "sp-effect-rel-base-"))
    try {
      const appDir = join(repo, "packages/app")
      const effDir = join(repo, "packages/effect")
      mkdirSync(join(repo, ".git"), { recursive: true })
      mkdirSync(join(appDir, "src"), { recursive: true })
      mkdirSync(join(effDir, "src/crypto"), { recursive: true })
      writeFileSync(join(repo, "pnpm-workspace.yaml"), "packages:\n  - packages/*\n")
      writeFileSync(join(repo, "package.json"), JSON.stringify({ name: "mono", private: true }))
      writeFileSync(join(effDir, "package.json"), JSON.stringify({ name: "effect", version: "4.2.3", exports: { "./*": "./src/*.ts" } }))
      writeFileSync(
        join(effDir, "src/Effect.ts"),
        `export const fail = <E>(error: E) => ({ _tag: "Fail" as const, error })\nexport const runPromise = async <A>(effect: A) => effect\n`
      )
      writeFileSync(
        join(effDir, "src/crypto/CryptoError.ts"),
        [`import * as Data from "../Data.ts"`, `export class RelTagged extends Data.TaggedError("RelTagged")<{}> {}`, `export class PlainErr extends Error {}`].join("\n")
      )
      writeFileSync(join(appDir, "package.json"), JSON.stringify({ name: "@acme/app", version: "1.0.0", dependencies: { effect: "workspace:^" } }))
      const entryCode = [
        `import * as Eff from "effect/Effect"`,
        `import * as CryptoError from "effect/crypto/CryptoError"`,
        `export const relHelper = (_x: string) => Eff.fail(new CryptoError.RelTagged({}))`,
        `export const plainHelper = (_x: string) => Eff.fail(new CryptoError.PlainErr("boom"))`,
      ].join("\n")
      writeFileSync(join(appDir, "src/run.ts"), entryCode)
      const out = await runAutoExtractAudit({
        project: {
          rootDir: appDir,
          files: ["src/run.ts"],
          frameworks: ["effect"],
          readFile: (p) => (existsSync(join(appDir, p)) ? readFileSync(join(appDir, p), "utf8") : undefined),
        },
        enabledRuleIds: new Set(["screenproof/effect-kernel-pipeline-effect"]),
        astCache: new Map(),
        onlyFiles: new Set(["src/run.ts"]),
      })
      expect(out.findings.some((f) => f.meta?.subject === "relHelper" && f.severity === "error")).toBe(false)
      expect(out.findings.some((f) => f.severity === "inconclusive" && f.message.includes("is unavailable to resolve _tag"))).toBe(true)
      expect(out.findings.some((f) => f.meta?.subject === "plainHelper" && f.severity === "error" && f.message === "Typed failure (untagged failure) escapes the Effect.")).toBe(
        true
      )
    } finally {
      rmSync(repo, { recursive: true, force: true })
    }
  })
})
