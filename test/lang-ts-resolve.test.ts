import { afterAll, expect, test } from "bun:test"
import { closeCompiler, createModuleHost, parseJsonc } from "../src/lang/ts"

afterAll(closeCompiler)
const reader = (files: Record<string, string>) => (path: string) => files[path]
const bundler = { moduleResolution: 100, module: 99, allowJs: true } as const

test("resolves relative imports, inherited paths and package exports through the reader", async () => {
  const host = createModuleHost(
    reader({
      "/w/base.json": '{ "compilerOptions": { "paths": { "@lib/*": ["./lib/*"] } } }',
      "/w/app/tsconfig.json": '{ "extends": "../base.json", /* note */ "compilerOptions": { "module": "esnext", "moduleResolution": "bundler", }, "files": ["a.ts"] }',
      "/w/app/a.ts": "",
      "/w/app/b.ts": "",
      "/w/lib/z.ts": "",
      "/w/node_modules/pkg/package.json": '{ "name": "pkg", "exports": { ".": "./src/i.ts" } }',
      "/w/node_modules/pkg/src/i.ts": "",
    })
  )
  const options = await host.readConfig("/w/app/tsconfig.json")
  const resolve = async (specifier: string) => (await host.resolve(specifier, "/w/app", options))?.resolvedFileName
  expect(await resolve("./b.js")).toBe("/w/app/b.ts")
  expect(await resolve("@lib/z")).toBe("/w/lib/z.ts")
  expect(await host.resolve("pkg", "/w/app", options)).toMatchObject({ resolvedFileName: "/w/node_modules/pkg/src/i.ts", isExternalLibraryImport: true })
  expect(await resolve("./missing")).toBeUndefined()
  await host.dispose()
})

test("two hosts with the same path read their own files", async () => {
  const first = createModuleHost(reader({ "/w/b.ts": "" }))
  const second = createModuleHost(reader({ "/w/b.tsx": "" }))
  const hits = await Promise.all([first, second].map((host) => host.resolve("./b", "/w", bundler)))
  expect(hits.map((hit) => hit?.resolvedFileName)).toEqual(["/w/b.ts", "/w/b.tsx"])
  await Promise.all([first.dispose(), second.dispose()])
})

test("parses JSONC and reports malformed text", async () => {
  expect(await parseJsonc("a.json", '{ "a": "// kept", // gone\n "b": [1,], }')).toEqual({ config: { a: "// kept", b: [1] }, error: undefined })
  expect((await parseJsonc("a.json", '{ "a": ')).error).toBeString()
})
