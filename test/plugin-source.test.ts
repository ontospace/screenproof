import { describe, expect, test } from "bun:test"
import { join } from "node:path"
import { createSourceAccess } from "../src/kernel/project-sources"
import { createVerifyProviders, definePlugin, defineRule, readSource, runPlugin, runRules, type RuleContext, type SourceResult } from "../src/authoring/index"
import { languages } from "../src/lang/registry"

const project = (files: Record<string, string>) => ({ rootDir: ".", files: Object.keys(files), readFile: (path: string) => files[path] })
const access = (files: Record<string, string>) => createSourceAccess(project(files), { read: readSource })

/** Compiles only when the language narrows the result to its own model. */
const summary = (source: SourceResult): string => {
  switch (source.language) {
    case "ts":
    case "js":
      return source.ast.exports.map(({ name }) => name).join()
    case "css":
    case "scss":
    case "sass":
      return source.stylesheet.rules.map(({ file, selector }) => `${file} ${selector.map(({ text }) => text).join()}`).join("; ")
    case "html":
      return source.tree.elements.map(({ tag }) => tag).join()
    case "vue":
    case "svelte":
      return source.sfc.scripts.map(({ content }) => content.trim()).join()
    case "prisma":
      return `${source.schema.provider} ${source.schema.models.map(({ name }) => name).join()}`
    case "sql":
      return source.statements.flatMap((statement) => Object.keys(statement)).join()
    case "unavailable":
      return `${source.requested}: ${source.reason}`
    default:
      return source satisfies never
  }
}
// @ts-expect-error A stylesheet exists only after the language is known.
export const unsafe = (source: SourceResult) => source.stylesheet

describe("ctx.source", () => {
  test("gives the model of each connected adapter", async () => {
    const files: Record<string, string> = {
      "a.tsx": "export const A = () => <p/>",
      "a.cjs": "exports.a = 1",
      "a.mjs": "export const b = 1",
      "a.css": '@import "./b.css"; .a { color: red }',
      "b.css": ".b { color: blue }",
      "a.html": "<!doctype html><title>x</title>",
      "A.vue": "<script>export default {}</script>",
      "A.svelte": "<script>let n = 1</script>",
      "a.sql": "select 1; delete from t",
      "prisma/main.prisma": 'datasource db {\n provider = "sqlite"\n}\nmodel A {\n id Int @id\n bs B[]\n}',
      "prisma/models/b.prisma": "model B {\n id Int @id\n a A @relation(fields: [aId], references: [id])\n aId Int\n}",
    }
    const source = access(files)
    const out = await Promise.all(Object.keys(files).map(async (path) => summary(await source(path))))
    expect(out).toEqual([
      "A",
      "",
      "b",
      "b.css .b; a.css .a",
      "b.css .b",
      "html,head,title,body",
      "export default {}",
      "let n = 1",
      "SelectStmt,DeleteStmt",
      "sqlite A,B",
      "sqlite A,B",
    ])
    expect(await source("a.tsx")).toMatchObject({ language: "ts", path: "a.tsx", text: files["a.tsx"], issues: [] })
  }, 20_000)

  test("compiles SCSS and Sass with authored positions and states the compiler options", async () => {
    const source = access({
      "main.scss": '@use "part" with ($ink: red);\n.a {\n  .b { top: 0 }\n}',
      "_part.scss": "$ink: null !default;\n@if $ink == null { @error 'no ink'; }\n.p { color: $ink }",
      "_alone.sass": ".q\n  top: 0",
    })
    const main = await source("main.scss")
    if (main.language !== "scss") throw new Error(summary(main))
    expect(main.issues).toEqual([])
    expect(main.stylesheet.rules.map(({ file, line, selector }) => [file, line, selector[0]?.text])).toEqual([
      ["_part.scss", 3, ".p"],
      ["main.scss", 3, ".a .b"],
    ])
    expect(main.trustBoundary).toMatchObject([{ surface: "sass-embedded" }])
    expect(summary(await source("_part.scss"))).toBe("_part.scss .p")
    expect(summary(await source("_alone.sass"))).toBe("_alone.sass .q")
    const bad = access({ "bad.scss": ".a {\n  top: $gone;\n}" })
    expect(await bad("bad.scss")).toMatchObject({ language: "scss", issues: [{ file: "bad.scss", line: 2 }] })
  }, 20_000)

  test("gives a reason for each file without a model", async () => {
    const source = access({ "a.graphql": "type A", "A.vue": "<template>", "bad.sql": "selec 1", "bad.prisma": "model {" })
    expect(await source("a.graphql")).toMatchObject({ language: "unavailable", path: "a.graphql", reason: expect.stringContaining("No registered language") })
    expect(await source("gone.css")).toMatchObject({ language: "unavailable", requested: "css", reason: "Cannot read the file." })
    for (const path of ["A.vue", "bad.sql", "bad.prisma"]) expect((await source(path)).language).toBe("unavailable")
    expect(await createSourceAccess(project({ "a.css": "" }), {})("a.css")).toMatchObject({ language: "unavailable", reason: expect.stringContaining("no source reader") })
    const cancelled = createSourceAccess(project({ "a.css": "" }), { read: readSource, signal: AbortSignal.abort() })
    expect(await cancelled("a.css")).toMatchObject({ language: "unavailable", reason: expect.stringContaining("cancelled") })
  })

  test("every registered language has a model or a reason", async () => {
    for (const { extensions } of languages()) {
      const result = await access({ [`x${extensions[0]}`]: "" })(`x${extensions[0]}`)
      if (result.language === "unavailable") expect(result.reason.length).toBeGreaterThan(0)
      else expect(result.text).toBe("")
    }
  })

  test("parallel and later calls share one model, and a changed file gets a new one", async () => {
    const files = { "a.ts": "export const a = 1" }
    const source = access(files)
    const [first, second] = await Promise.all([source("a.ts"), source("a.ts")])
    expect(second).toBe(first)
    files["a.ts"] = "export const b = 1"
    expect(summary(await source("a.ts"))).toBe("b")
  })

  test("a parser failure is not cached", async () => {
    let calls = 0
    const source = createSourceAccess(project({ "a.css": ".a {}" }), {
      read: (request) => {
        calls += 1
        if (calls === 1) throw new Error("worker lost")
        return readSource(request)
      },
    })
    const failed = await Promise.all([source("a.css"), source("a.css")])
    expect(failed.map(summary)).toEqual(Array.from({ length: 2 }, () => "css: The CSS parser failed: worker lost"))
    expect(summary(await source("a.css"))).toBe("a.css .a")
    expect(calls).toBe(2)
  })
})

describe("ctx.source in a rule", () => {
  /** A rule that proves one true fact and ignores every source problem. */
  const careless = (read: (ctx: RuleContext) => Promise<unknown>) =>
    definePlugin({
      name: "careless",
      version: "1",
      rules: [
        defineRule({
          id: "careless/rule",
          title: "careless",
          category: "correctness",
          preset: "recommended",
          defaultSeverity: "error",
          proofLevel: "model-checked",
          trustBoundary: "test",
          needs: ["model-checker"],
          run: async (ctx) => {
            await read(ctx)
            ctx.check.explore({ initial: 0, next: () => [], invariant: (state) => state === 0 })
            return []
          },
        }),
      ],
    })
  const readAll = async (ctx: RuleContext) => {
    for (const path of ctx.files()) await ctx.source(path)
  }

  test("the host blocks a proof over a file that the rule could not read", async () => {
    expect(await runPlugin(careless(readAll), { "a.css": ".a {}" })).toMatchObject({ findings: [], proved: [{ ruleId: "careless/rule" }] })
    for (const [files, location] of [
      [{ "a.css": '@import "./gone.css";' }, "a.css:1"],
      [{ "a.ts": "const x = 1\nfunction (" }, "a.ts:2"],
      [{ "a.graphql": "type A" }, "a.graphql"],
    ] as const) {
      const report = await runPlugin(careless(readAll), files)
      expect(report.proved).toEqual([])
      expect(report.findings[0]).toMatchObject({ code: "careless/rule", severity: "inconclusive", level: "unverified", location })
    }
  })

  test("the host without a reader reports each file", async () => {
    const { source: _, ...providers } = createVerifyProviders()
    const report = await runRules({ target: ".", project: project({ "a.css": ".a {}" }), config: { extends: ["all"] }, builtInPlugins: [careless(readAll)], providers })
    expect(report).toMatchObject({ proved: [], findings: [{ severity: "inconclusive", location: "a.css", message: expect.stringContaining("no source reader") }] })
  })

  test("parseAst and memo retry after a rejection", async () => {
    let parses = 0
    const values: unknown[] = []
    const plugin = careless(async (ctx) => {
      for (let i = 0; i < 2; i += 1) {
        values.push(await ctx.memo!("key", async () => (values.length === 0 ? Promise.reject(new Error("first")) : "second")).catch((error: Error) => error.message))
      }
    })
    await runPlugin(plugin, {})
    expect(values).toEqual(["first", "second"])
    const source = careless(async (ctx) => {
      await ctx.source("a.ts")
      const again = await ctx.source("a.ts")
      values.push(again.language)
    })
    const providers = createVerifyProviders()
    await runPlugin(
      source,
      { "a.ts": "export {}" },
      {
        providers: {
          ...providers,
          source: readSource,
          parseAst: async () => {
            parses += 1
            throw new Error("server lost")
          },
        },
      }
    )
    expect(parses).toBe(2)
    expect(values.at(-1)).toBe("unavailable")
  })
})

describe("stylesheet options of ctx.source", () => {
  const rootDir = join(import.meta.dir, "..")
  const readers = (files: Record<string, string>, sassLoadPaths?: readonly string[]) => {
    const seen: SourceResult[] = []
    const rule = defineRule({
      id: "acme/styles",
      category: "correctness",
      preset: "recommended",
      title: "Styles",
      summary: "Reads each stylesheet.",
      remediation: "None.",
      defaultSeverity: "error",
      proofLevel: "static-ir-proved",
      trustBoundary: "test",
      needs: [],
      languages: ["css", "scss"],
      optionsSchema: { type: "object", properties: { sassLoadPaths: { type: "array" } }, additionalProperties: false },
      run: async (ctx: RuleContext) => {
        for (const path of ctx.files()) seen.push(await ctx.source(path))
        return []
      },
    })
    const plugin = definePlugin({ name: "acme", version: "1.0.0", rules: [rule] })
    const config = { plugins: [plugin], rules: { "acme/styles": sassLoadPaths ? (["error", { sassLoadPaths }] as const) : ("error" as const) } }
    return runRules({ target: "styles", project: { ...project(files), rootDir }, config, builtInPlugins: [], providers: { source: readSource } }).then((report) => ({
      report,
      seen,
    }))
  }

  test("expands Tailwind for the classes of the project", async () => {
    const { report, seen } = await readers({ "app.css": '@import "tailwindcss";', "page.tsx": 'export const P = () => <p className="translate-y-2" />' })
    expect(seen.map(summary).join()).toContain("app.css .translate-y-2")
    expect(seen.map(summary).join()).not.toContain("translate-y-3")
    expect(report.trustBoundary.some(({ surface }) => surface === "tailwindcss")).toBe(true)
    expect(report.findings).toEqual([])
  }, 30_000)

  test("resolves Sass files through the sassLoadPaths option of the rule", async () => {
    const files = { "app.scss": '@use "ink";\n.a { color: ink.$dark }', "design/_ink.scss": "$dark: black;" }
    const { report, seen } = await readers(files, ["design"])
    expect(seen.map(summary)[0]).toBe("app.scss .a")
    expect(report.findings).toEqual([])
    const without = await readers(files)
    expect(without.report.findings).toMatchObject([{ code: "acme/styles", severity: "inconclusive", location: "app.scss:1" }])
    expect(without.report.proved).toEqual([])
  }, 30_000)
})
