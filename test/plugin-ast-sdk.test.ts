import { someAsync } from "../src/lang/ts/async"
import { describe, expect, test } from "bun:test"
import * as ts from "../src/lang/ts"
import { createPluginAst, createPluginAstSync, defineConfig, definePlugin, defineRule, runRules, type PluginAstFile } from "../src/index"
import { defineFrameworkPlugin, registerFrameworkPlugin, testFrameworkPlugin, unregisterFrameworkPlugin } from "../src/frameworks/sdk"
import { runFrameworkPlugins } from "../src/frameworks/index"
import { createPluginAstSync as createPluginAstSyncFromPlugins } from "../src/plugins/index"
import { createAstCache } from "../src/verify/ast-utils"

const SAMPLE_TSX = `
// import { fake } from "commented-pkg"
/* import "block-commented-pkg" */
import React, { useState as useLocalState, type ReactNode } from "react"
import * as utils from "@acme/utils/helpers"
import type { User } from "@acme/types"

const decoy = 'import { x } from "string-pkg"; openTx(); <DecoyTag />'

export const ANSWER = 42
export type Id = string
export interface RecordItem { id: Id }
export class Service {}
export { utils }
export * from "./shared"

export async function loadData(id: Id): Promise<ReactNode> {
  const [count] = useLocalState(0)
  const items = await (utils.fetchAll as typeof utils.fetchAll)(id)
  if (count > 0) {
    db.query("select 1")
    return <WidgetCard title="ok" count={count} {...items} />
  }
  return <button onClick={() => db["delete"](id)}>Delete</button>
}

export const helper = (x: number) => x + 1
const exprFn = function namedExpr() { return ANSWER }
export default exprFn
`

describe("plugin AST SDK", () => {
  test("createPluginAst and createPluginAstSync expose accurate imports, exports, and comment/string immunity", async () => {
    const ast = await createPluginAst("src/Widget.tsx", SAMPLE_TSX)
    const syncAst = await createPluginAstSync(ts, "src/Widget.tsx", SAMPLE_TSX)
    expect(createPluginAstSyncFromPlugins).toBe(createPluginAstSync)
    expect(ast.path).toBe("src/Widget.tsx")
    expect<string>(syncAst.sourceFile.fileName).toBe("src/Widget.tsx")

    expect(ast.hasImportFrom("react")).toBe(true)
    expect(ast.hasImportFrom("@acme/utils")).toBe(true)
    expect(ast.hasImportFrom("@acme/utils/helpers")).toBe(true)
    expect(ast.hasImportFrom("@acme/util")).toBe(false)
    expect(ast.hasImportFrom("react-dom")).toBe(false)
    expect(ast.hasImportFrom("commented-pkg")).toBe(false)
    expect(ast.hasImportFrom("block-commented-pkg")).toBe(false)
    expect(ast.hasImportFrom("string-pkg")).toBe(false)

    expect(ast.imports.map((i) => i.specifier)).toEqual(["react", "@acme/utils/helpers", "@acme/types"])
    expect(ast.imports[0]?.defaultName).toBe("React")
    expect(ast.imports[0]?.named).toEqual([
      { imported: "useState", local: "useLocalState" },
      { imported: "ReactNode", local: "ReactNode" },
    ])
    expect(ast.imports[0]?.isTypeOnly).toBe(false)
    expect(ast.imports[1]?.namespaceName).toBe("utils")
    expect(ast.imports[2]?.isTypeOnly).toBe(true)

    expect(ast.exports.map((e) => ({ name: e.name, kind: e.kind }))).toEqual([
      { name: "ANSWER", kind: "const" },
      { name: "Id", kind: "type" },
      { name: "RecordItem", kind: "type" },
      { name: "Service", kind: "class" },
      { name: "utils", kind: "local" },
      { name: "*", kind: "re-export" },
      { name: "loadData", kind: "function" },
      { name: "helper", kind: "const" },
      { name: "default", kind: "default" },
    ])
  })

  test("findCalls, findJsxElements, findFunctions, unwrap, textOf, lineOf, and lowerCfg work cleanly", async () => {
    const ast = await createPluginAst("src/Widget.tsx", SAMPLE_TSX)

    // Calls ignore decoy strings and unwrap `as` assertions.
    expect(ast.findCalls("openTx")).toEqual([])
    expect(ast.findCalls("useLocalState")).toHaveLength(1)
    expect(ast.findCalls("fetchAll")[0]?.receiver).toBe("utils")
    expect(ast.findCalls("db.query")[0]?.args).toHaveLength(1)
    expect(ast.findCalls(/^db\./).map((c) => c.calleeName)).toEqual(["query"])
    expect(ast.findCalls((c) => c.calleeName === "delete")).toHaveLength(1)

    // Global regex does not drop alternate matches.
    expect(ast.findCalls(/db/g)).toHaveLength(2)

    // JSX elements ignore strings and capture attributes + spread flag.
    expect(ast.findJsxElements("DecoyTag")).toEqual([])
    const widgets = ast.findJsxElements("WidgetCard")
    expect(widgets).toHaveLength(1)
    expect(widgets[0]?.hasSpread).toBe(true)
    expect(widgets[0]?.attributes.has("title")).toBe(true)
    expect(widgets[0]?.attributes.has("count")).toBe(true)
    expect(ast.findJsxElements(/^button$/g)[0]?.attributes.has("onClick")).toBe(true)

    const fns = ast.findFunctions()
    const loadData = fns.find((f) => f.name === "loadData")
    expect(loadData?.kind).toBe("declaration")
    expect(loadData?.isAsync).toBe(true)
    expect(loadData?.params).toHaveLength(1)
    expect(fns.find((f) => f.name === "helper")?.kind).toBe("arrow")
    expect(fns.find((f) => f.name === "namedExpr")?.kind).toBe("expression")

    expect(loadData?.body && ast.ts.isBlock(loadData.body)).toBe(true)
    if (loadData?.body && ast.ts.isBlock(loadData.body)) {
      const cfg = ast.lowerCfg(loadData.body, {
        classifyNode: (tsMod, sf, node) =>
          tsMod.isCallExpression(node) && node.expression.getText(sf) === "db.query" ? [{ kind: "event", event: "tx-query", line: ast.lineOf(node), label: ast.textOf(node) }] : [],
      })
      expect(cfg.branches).toHaveLength(1)
      expect(cfg.stmts.some((s) => s.kind === "if")).toBe(true)
    }

    const wrapped = ast.ts.factory.createAsExpression(ast.ts.factory.createIdentifier("x"), ast.ts.factory.createKeywordTypeNode(ast.ts.SyntaxKind.StringKeyword))
    expect(ast.ts.isIdentifier(ast.unwrap(wrapped))).toBe(true)
  })

  test("handles optional-chain calls, tagged templates, multiline callees, type-only import filtering, export variants, arrow names, and duplicate JSX attrs", async () => {
    const code = `
import type { OnlyType } from "type-only-pkg"
import { type T1 } from "all-type-named"
import { val } from "value-pkg"

export const { d1, d2 } = { d1: 1, d2: 2 }
export const [a1, , a2] = [1, 2, 3]
export namespace NS { export const x = 1 }
export { val as renamedLocal }
export { val as reexportedVal } from "./other"
export * as starNs from "./ns"
export = { ok: true }

const obj = {
  handler: () => 1,
}
class Box {
  fieldFn = () => 2
  constructor() {}
  get size() { return 0 }
  set size(_v: number) {}
}

export function run(db: { query?: (s: string) => void }, sql: (s: TemplateStringsArray) => void) {
  db?.query("SELECT 1")
  db
    .query("SELECT 2")
  sql\`SELECT 3\`
  return <div className="a" className="b" />
}
`
    const ast = await createPluginAst("src/edge.tsx", code)
    // Empty specifier never matches.
    expect(ast.hasImportFrom("")).toBe(false)
    // Type-only matching defaults to true, can be excluded via includeTypeOnly: false.
    expect(ast.hasImportFrom("type-only-pkg")).toBe(true)
    expect(ast.hasImportFrom("type-only-pkg", { includeTypeOnly: false })).toBe(false)
    expect(ast.hasImportFrom("all-type-named", { includeTypeOnly: false })).toBe(false)
    expect(ast.hasImportFrom("value-pkg", { includeTypeOnly: false })).toBe(true)

    // Exports distinguish local vs re-export, export=, destructured bindings, and namespaces.
    const exportMap = ast.exports.map((e) => ({ name: e.name, kind: e.kind }))
    expect(exportMap).toContainEqual({ name: "d1", kind: "const" })
    expect(exportMap).toContainEqual({ name: "d2", kind: "const" })
    expect(exportMap).toContainEqual({ name: "a1", kind: "const" })
    expect(exportMap).toContainEqual({ name: "a2", kind: "const" })
    expect(exportMap).toContainEqual({ name: "NS", kind: "namespace" })
    expect(exportMap).toContainEqual({ name: "renamedLocal", kind: "local" })
    expect(exportMap).toContainEqual({ name: "reexportedVal", kind: "re-export" })
    expect(exportMap).toContainEqual({ name: "starNs", kind: "re-export" })
    expect(exportMap).toContainEqual({ name: "export=", kind: "export-assignment" })

    // findCalls matches optional chains, multiline callees without raw newlines, and tagged templates.
    const dbCalls = ast.findCalls("db.query")
    expect(dbCalls).toHaveLength(2)
    expect(dbCalls.every((c) => !c.callee.includes("\n"))).toBe(true)
    expect(ast.findCalls("sql")).toHaveLength(1)

    // findFunctions captures object-property arrows, class-field arrows, constructor, getter, and setter.
    const fnNames = ast.findFunctions().map((f) => f.name)
    expect(fnNames).toContain("handler")
    expect(fnNames).toContain("fieldFn")
    expect(fnNames).toContain("constructor")
    expect(fnNames).toContain("size")

    // JSX preserves duplicate attributes in allAttributes while keeping last-wins in attributes Map.
    const div = ast.findJsxElements("div")[0]
    expect(div?.allAttributes).toHaveLength(2)
    expect(div?.attributes.get("className")?.initializer?.getText(ast.sourceFile)).toBe('"b"')

    // lowerCfg accepts expression bodies as well as blocks and statements.
    const handler = ast.findFunctions().find((f) => f.name === "handler")
    expect(handler?.body).toBeDefined()
    if (handler?.body) {
      const cfg = ast.lowerCfg(handler.body, { classifyNode: () => [] })
      expect(cfg.overBudget).toBe(false)
    }
  })

  test("lazy cache reuses SourceFile across createPluginAstSync calls via SharedAstCache", async () => {
    const cache = createAstCache(ts)
    const a = await createPluginAstSync(ts, "a.ts", "export const x = 1", undefined, cache)
    const b = await createPluginAstSync(ts, "a.ts", "export const x = 1", undefined, cache)
    expect(a.sourceFile).toBe(b.sourceFile)
    expect(cache.size()).toBe(1)

    const mapCache = new Map<string, ts.SourceFile>()
    const m1 = await createPluginAstSync(ts, "m.ts", "export const y = 2", undefined, mapCache)
    const m2 = await createPluginAstSync(ts, "m.ts", "export const y = 2", undefined, mapCache)
    expect(m1.sourceFile).toBe(m2.sourceFile)
    expect(mapCache.size).toBe(1)
  })

  test("runRules provides ctx.parseAst with shared AST cache while preserving ctx.ast", async () => {
    const seen: PluginAstFile[] = []
    let legacyAst: unknown
    const makeInspector = (id: string) =>
      defineRule({
        id,
        title: `Inspect AST (${id})`,
        category: "correctness",
        preset: "recommended",
        defaultSeverity: "error",
        proofLevel: "static-ir-proved",
        trustBoundary: "AST",
        needs: ["ast"],
        appliesTo: () => true,
        run: async (ctx) => {
          legacyAst = ctx.ast("app.ts")
          const ast = await ctx.parseAst?.("app.ts")
          expect(ast).toBeDefined()
          expect(await ctx.parseAst?.("missing.ts")).toBeUndefined()
          if (ast !== undefined) seen.push(ast)
          if (ast?.hasImportFrom("danger-pkg") && ast.findCalls("exec").length > 0) {
            return [
              {
                ruleId: ctx.ruleId,
                severity: "error",
                location: `app.ts:${ast.findCalls("exec")[0]!.line}`,
                message: "Forbidden exec call",
                proofLevel: "static-ir-proved",
              },
            ]
          }
          return []
        },
      })

    const files: Record<string, string> = { "app.ts": `import { exec } from "danger-pkg"\nexec("ls")\n` }
    const receipt = await runRules({
      target: "app",
      project: { rootDir: ".", files: Object.keys(files), readFile: (p) => files[p] },
      config: defineConfig({ extends: ["recommended"] }),
      builtInPlugins: [definePlugin({ name: "ast-pack", version: "1.0.0", rules: [makeInspector("ast/one"), makeInspector("ast/two")] })],
    })

    expect(legacyAst).toBeDefined()
    expect(seen).toHaveLength(2)
    expect(seen[0]?.sourceFile).toBe(seen[1]?.sourceFile)
    expect(receipt.findings.map((f) => f.code)).toEqual(["ast/one", "ast/two"])
  })

  test("testFrameworkPlugin and runFrameworkPlugins wire ctx.parseAst with shared cache", async () => {
    const ruleId = "fw/ast-sdk-test/forbidden-call"
    const seenSources: ts.SourceFile[] = []
    const plugin = defineFrameworkPlugin({
      id: "ast-sdk-test",
      displayName: "AST SDK Test",
      phase: "extract",
      packages: ["my-sdk"],
      kernels: [],
      rules: [
        {
          id: ruleId,
          pack: "framework/ast-sdk-test",
          category: "correctness",
          severity: "error",
          proofLevel: "ast-pattern",
          needs: ["ast"],
          title: "Disallow unsafeOp calls",
          remediation: "Use safeOp instead.",
        },
      ],
      cue: async (ctx) => await someAsync(ctx.codeFiles, async (f) => (await ctx.parseAst?.(f))?.hasImportFrom("my-sdk") ?? false),
      verify: async (ctx) => {
        const findings = []
        for (const file of ctx.codeFiles) {
          const ast = await ctx.parseAst?.(file)
          const byPath = await ctx.parseAst?.(file.path)
          expect(ast).toBeDefined()
          expect(ast?.sourceFile).toBe(byPath?.sourceFile)
          if (ast !== undefined) seenSources.push(ast.sourceFile)
          for (const call of ast?.findCalls("unsafeOp") ?? []) {
            findings.push({
              severity: "error" as const,
              code: ruleId,
              location: `${file.path}:${call.line}`,
              message: "unsafeOp is forbidden.",
              level: "ast-pattern" as const,
            })
          }
        }
        return { findings, proved: [], coveredRuleIds: new Set([ruleId]), trustBoundary: [] }
      },
    })

    const report = await testFrameworkPlugin(plugin, {
      positive: [
        {
          name: "catches real call",
          files: [{ path: "bad.ts", code: `import { unsafeOp } from "my-sdk"\nunsafeOp()\n` }],
          expectedRuleIds: [ruleId],
        },
      ],
      negative: [
        {
          name: "ignores comment and string",
          files: [{ path: "good.ts", code: `// import { unsafeOp } from "my-sdk"\nconst s = "unsafeOp()"\n` }],
        },
      ],
    })
    expect(report.ok).toBe(true)

    seenSources.length = 0
    registerFrameworkPlugin(plugin)
    try {
      const out = await runFrameworkPlugins(
        {
          codeFiles: [{ path: "app.ts", code: `import { unsafeOp } from "my-sdk"\nunsafeOp()\n` }],
          tsxFiles: [],
          allProjectPaths: ["app.ts"],
        },
        "extract"
      )
      expect(out.findings.map((f) => f.code)).toEqual([ruleId])
      expect(seenSources).toHaveLength(1)
    } finally {
      expect(unregisterFrameworkPlugin("ast-sdk-test")).toBe(true)
    }
  })
})
