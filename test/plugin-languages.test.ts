import { afterAll, describe, expect, test } from "bun:test"
import { mkdirSync, mkdtempSync, readdirSync, readFileSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join } from "node:path"
import clampBounds from "../examples/plugins/css-clamp-bounds/plugin"
import timerDelay from "../examples/plugins/js-timer-delay/plugin"
import undefinedClass from "../examples/plugins/undefined-class/plugin"
import { defineAnalysisPlugin, definePlugin, defineRule, runPlugin, type ScreenproofPlugin } from "../src/authoring/index"
import { scanProjectFiles } from "../src/bin/fs-scan"
import { defineFrameworkPlugin, testFrameworkPlugin, type FrameworkPluginInput, type FrameworkRuleSpec } from "../src/frameworks/sdk"
import { runFramework } from "../src/frameworks/registry"
import { requestedExtensions, scanExtensions } from "../src/kernel/project-sources"
import type { LanguageId } from "../src/lang/registry"

const EXAMPLES = join(import.meta.dir, "../examples/plugins")
const fixture = (plugin: string, kind: "finding" | "safe"): Record<string, string> => {
  const dir = join(EXAMPLES, plugin, "fixtures", kind)
  return Object.fromEntries(readdirSync(dir).map((name) => [name, readFileSync(join(dir, name), "utf8")]))
}

describe("example plugins", () => {
  const cases = [
    { name: "js-timer-delay", plugin: timerDelay, code: "example/timer-delay-overflow", level: "smt-proved", location: "session.js:4" },
    { name: "css-clamp-bounds", plugin: clampBounds, code: "example/clamp-max-ignored", level: "interval-proved", location: "dialog.css:3" },
    { name: "undefined-class", plugin: undefinedClass, code: "example/undefined-class", level: "smt-proved", location: "menu.js:4" },
  ] as const
  for (const { name, plugin, code, level, location } of cases)
    test(`${name} refutes its finding fixture and proves its safe fixture`, async () => {
      const bad = await runPlugin(plugin, fixture(name, "finding"))
      expect(bad.proved).toEqual([])
      expect(bad.findings).toMatchObject([{ code, level, location, severity: "error" }])
      expect(bad.findings[0]?.receipt?.status).toBe("sat")
      const safe = await runPlugin(plugin, fixture(name, "safe"))
      expect(safe.findings).toEqual([])
      expect(safe.proved).toMatchObject([{ ruleId: code, level }])
    }, 20_000)

  const verdicts = async (plugin: ScreenproofPlugin, files: Record<string, string>) => {
    const { findings, proved } = await runPlugin(plugin, files)
    return { findings: findings.map(({ severity, location }) => `${severity} ${location}`), proved: proved.length }
  }

  test("the JavaScript rule resolves the global function and ignores other languages", async () => {
    const late = "setTimeout(f, 2147483648)"
    expect(await verdicts(timerDelay, { "a.js": late, "b.ts": late })).toEqual({ findings: ["error a.js:1"], proved: 0 })
    expect(await verdicts(timerDelay, { "a.js": "setTimeout(f, 2147483647)", "b.ts": late })).toEqual({ findings: [], proved: 1 })
    expect(await verdicts(timerDelay, { "a.js": `export function g(setTimeout) { ${late} }` })).toEqual({ findings: [], proved: 0 })
    expect(await verdicts(timerDelay, { "a.js": "setTimeout(f, delay())" })).toEqual({ findings: ["inconclusive a.js:1"], proved: 0 })
    expect(await verdicts(timerDelay, { "b.ts": late })).toEqual({ findings: [], proved: 0 })
  }, 20_000)

  test("the CSS rule reads nested and animated values and names a bound that it cannot lower", async () => {
    expect(await verdicts(clampBounds, { "a.css": "@media print {\n.a { margin: calc(1px + clamp(5vw, 1em, 2vw)) } }" })).toEqual({ findings: ["error a.css:2"], proved: 0 })
    expect(await verdicts(clampBounds, { "a.css": "@keyframes k { to {\nwidth: clamp(9px, 1em, 8px) } }" })).toEqual({ findings: ["error a.css:2"], proved: 0 })
    expect(await verdicts(clampBounds, { "a.css": "/* clamp(2px, 1em, 1px) */ .a { width: clamp(1px, 1em, 2rem) }" })).toEqual({ findings: ["inconclusive a.css:1"], proved: 0 })
  })

  test("the cross-language rule examines both branches and stays inconclusive without a complete stylesheet", async () => {
    const js = 'export const f = (el, on) => el.classList.add(on ? "open" : "shut")'
    expect(await verdicts(undefinedClass, { "a.js": js, "a.css": ".open {} .shut {}" })).toEqual({ findings: [], proved: 1 })
    expect(await verdicts(undefinedClass, { "a.ts": js, "a.css": '.open {} [data-x=".shut"] {}' })).toEqual({ findings: ["error a.ts:1"], proved: 0 })
    expect(await verdicts(undefinedClass, { "a.js": js, "a.css": '@import "missing.css"; .open {}' })).toEqual({ findings: ["inconclusive a.css:1"], proved: 0 })
    const styles = { "main.scss": '@use "part";\n.a { .open & { top: 0 } }', "_part.scss": ".shut { top: 0 }" }
    expect(await verdicts(undefinedClass, { "a.js": js, ...styles })).toEqual({ findings: [], proved: 1 })
    expect(await verdicts(undefinedClass, { "a.js": js, "main.sass": ".open\n  top: 0" })).toEqual({ findings: ["error a.js:1"], proved: 0 })
    expect(await verdicts(undefinedClass, { "a.js": js, "main.scss": ".open {\n top: $gone }" })).toEqual({ findings: ["inconclusive main.scss:2"], proved: 0 })
    expect(await verdicts(undefinedClass, { "a.js": "export const f = (el, name) => el.classList.add(name)", "a.css": ".open {}" })).toEqual({
      findings: ["inconclusive a.js:1"],
      proved: 0,
    })
  }, 20_000)
})

const probe = (languages: readonly LanguageId[] | undefined, seen: (readonly string[])[], id = "probe/rule") =>
  defineRule({
    id,
    title: id,
    category: "correctness",
    preset: "recommended",
    defaultSeverity: "error",
    proofLevel: "unverified",
    trustBoundary: "test",
    needs: [],
    ...(languages ? { languages } : {}),
    run: (ctx) => {
      seen.push(ctx.files())
      return []
    },
  })
const plugin = (rules: ScreenproofPlugin["rules"], extra: Partial<ScreenproofPlugin> = {}) => definePlugin({ name: "probe", version: "1.0.0", rules, ...extra })

describe("language scope", () => {
  const files = { "b.css": "", "a.ts": "", "a.js": "", "notes.md": "" }

  test("a rule runs once with all files of its languages, and not at all without one", async () => {
    const seen: (readonly string[])[] = []
    await runPlugin(plugin([probe(["js", "css"], seen)]), files)
    expect(seen).toEqual([["b.css", "a.js"]])
    await runPlugin(plugin([probe(["js", "css"], seen)]), { "a.js": "" })
    expect(seen).toEqual([["b.css", "a.js"], ["a.js"]])
    await runPlugin(plugin([probe(["vue", "scss"], seen)]), files)
    expect(seen.length).toBe(2)
  })

  test("a rule without languages keeps its behavior, and a plugin list is only a default", async () => {
    const seen: (readonly string[])[] = []
    await runPlugin(plugin([probe(undefined, seen)]), { "notes.md": "" })
    expect(seen).toEqual([["notes.md"]])
    const mixed = [probe(undefined, seen, "probe/a"), probe(["ts"], seen, "probe/b")]
    await runPlugin(plugin(mixed, { languages: ["css"] }), files)
    await runPlugin({ name: "raw", version: "1", languages: ["css"], rules: mixed }, files)
    expect(seen.slice(1)).toEqual([["b.css"], ["a.ts"], ["b.css"], ["a.ts"]])
  })

  test("a grouped analysis receives only the rules whose languages are present", async () => {
    const seen: string[][] = []
    const grouped = defineAnalysisPlugin({
      name: "grouped",
      version: "1",
      phase: "source",
      languages: ["css"],
      rules: [probe(undefined, [], "grouped/css"), probe(["sql"], [], "grouped/sql")],
      run: async ({ enabledRuleIds }) => {
        seen.push([...enabledRuleIds])
        return { findings: [], proved: [], trustBoundary: [], coveredRuleIds: new Set() }
      },
    })
    await runPlugin(grouped, files)
    await runPlugin(grouped, { "a.ts": "" })
    expect(seen).toEqual([["grouped/css"]])
  })

  test("an unknown or empty list is an error, because it would disable the rule", async () => {
    expect(() => plugin([probe(["typescript" as LanguageId], [])])).toThrow('unknown language "typescript"')
    expect(() => plugin([], { languages: [] })).toThrow("empty language list")
    await expect(runPlugin({ name: "raw", version: "1", rules: [probe(["go" as LanguageId], [])] }, files)).rejects.toThrow('unknown language "go"')
  })
})

describe("framework plugins", () => {
  const rule = (id: string, languages?: readonly LanguageId[]): FrameworkRuleSpec => ({
    id,
    pack: "test",
    category: "correctness",
    severity: "error",
    proofLevel: "unverified",
    needs: ["ast"],
    title: id,
    remediation: "Change the file.",
    ...(languages ? { languages } : {}),
  })
  const framework = (input: Partial<FrameworkPluginInput> & Pick<FrameworkPluginInput, "verify">) =>
    defineFrameworkPlugin({ id: "lang-test", displayName: "Language test", phase: "extract", packages: [], kernels: [], rules: [rule("test/style")], cue: () => true, ...input })

  const styles = framework({
    languages: ["css", "vue"],
    verify: async ({ files, source, codeFiles }) => {
      const findings = []
      for (const path of files()) {
        const file = await source(path)
        const text = file.language === "css" ? file.text : file.language === "vue" ? file.sfc.styles.map(({ content }) => content).join("") : ""
        if (text.includes("red")) findings.push({ code: "test/style", severity: "error" as const, location: path, message: `red beside ${codeFiles.length} code files` })
      }
      return { findings, proved: [], coveredRuleIds: new Set(["test/style"]) }
    },
  })

  test("fixtures can have files in any language, and codeFiles has only code", async () => {
    const script = { path: "a.ts", code: "export const red = 1" }
    const report = await testFrameworkPlugin(styles, {
      positive: [
        { name: "css", files: [script, { path: "a.css", code: ".a { color: red }" }], expectedRuleIds: ["test/style"] },
        { name: "vue", files: [{ path: "A.vue", code: "<template><p/></template><style>p { color: red }</style>" }], expectedRuleIds: ["test/style"] },
      ],
      negative: [{ name: "blue", files: [script, { path: "a.css", code: ".a { color: blue }" }] }],
    })
    expect(report.ok).toBe(true)
  })

  const contextFor = (files: Record<string, string>) => ({
    codeFiles: [],
    tsxFiles: [],
    allProjectPaths: Object.keys(files),
    project: { rootDir: ".", files: Object.keys(files), readFile: (path: string) => files[path] },
  })

  test("verify runs only for a listed language and receives only the matching rules", async () => {
    const seen: string[][] = []
    const scoped = framework({
      languages: ["css"],
      rules: [rule("test/style"), rule("test/query", ["sql"])],
      verify: async ({ enabledRuleIds }) => {
        seen.push([...(enabledRuleIds ?? [])])
        return { findings: [], proved: [] }
      },
    })
    await runFramework(scoped, contextFor({ "a.ts": "" }))
    expect(seen).toEqual([])
    await runFramework(scoped, contextFor({ "a.css": "" }))
    await runFramework(scoped, contextFor({ "a.css": "", "a.sql": "" }))
    expect(seen).toEqual([["test/style"], ["test/style", "test/query"]])
  })

  test("a file that the plugin could not read gives an inconclusive result for the rules of that language", async () => {
    const reader = framework({
      rules: [rule("test/style", ["css", "scss"]), rule("test/query", ["sql"])],
      verify: async ({ files, source }) => {
        for (const path of files()) await source(path)
        return { findings: [], proved: [] }
      },
    })
    const { findings } = await runFramework(reader, contextFor({ "a.css": '@import "gone.css";', "a.sql": "select 1" }))
    expect(findings).toMatchObject([{ code: "test/style", severity: "inconclusive", level: "unverified", location: "a.css:1" }])
  })
})

describe("file discovery", () => {
  const root = mkdtempSync(join(tmpdir(), "sp-plugin-scan-"))
  afterAll(() => rmSync(root, { recursive: true, force: true }))
  mkdirSync(join(root, "node_modules"))
  for (const path of ["a.ts", "schema.GraphQL", "query.sql", "theme.sass", "notes.md", "node_modules/x.sql"]) writeFileSync(join(root, path), "")

  test("the scan includes the extensions and languages of active plugins only", () => {
    const graph = plugin([probe(undefined, [])], { extensions: [".graphql"] })
    const data = { extensions: [], rules: [{ id: "db/query", languages: ["sql" as const] }] }
    const scan = (...args: Parameters<typeof scanExtensions>) => scanProjectFiles(root, { extensions: scanExtensions(...args) }).files
    expect(scanProjectFiles(root).files).toEqual(["a.ts", "theme.sass"])
    expect(scan({ plugins: [graph] })).toEqual(["a.ts", "schema.GraphQL", "theme.sass"])
    expect(scan({ plugins: [graph] }, [data])).toEqual(["a.ts", "query.sql", "schema.GraphQL", "theme.sass"])
    expect(scan({ plugins: [graph], rules: { "probe/rule": "off" } }, [data])).toEqual(["a.ts", "query.sql", "theme.sass"])
    expect(scan({ plugins: [graph], rules: { "probe/rule": ["off", {}] }, overrides: [{ files: ["*"], rules: { "probe/rule": "warn" } }] })).toEqual([
      "a.ts",
      "schema.GraphQL",
      "theme.sass",
    ])
  })

  test("an extension must be one suffix with a dot", () => {
    for (const extension of ["graphql", "", ".", ".d.ts", "*.ts"]) expect(() => requestedExtensions([{ extensions: [extension] }])).toThrow("one suffix with a leading dot")
  })
})
