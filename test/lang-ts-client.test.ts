import { afterAll, expect, test } from "bun:test"
import { resolve } from "node:path"
import * as ast from "tsrs/ast"
import * as lang from "../src/lang/ts"
import { isTypeOnlyImport, questionTokenOf } from "../src/lang/ts/compat"
import { closeCompiler, compilerApi, createProgram, parseSource, parseSources, syntaxErrorsOf, transpileModule } from "../src/lang/ts/client"

afterAll(closeCompiler)
const options = { target: 9, module: 99, moduleResolution: 100, strictNullChecks: true, noLib: true, allowJs: true, noEmit: true } as const

const initializer = (file: ast.SourceFile, index: number): ast.VariableDeclaration => (file.statements[index] as ast.VariableStatement).declarationList.declarations[0]!

test("parses a batch and records syntax errors per file", async () => {
  const files = await parseSources([
    { path: "/a.ts", code: "const a = 1" },
    { path: "/bad.ts", code: "const = ;" },
    { path: "/c.jsx", code: "const c = <b>x</b>" },
  ])
  expect(files.get("/a.ts")!.statements[0]!.getText()).toBe("const a = 1")
  expect(syntaxErrorsOf(files.get("/a.ts")!)).toEqual([])
  expect(syntaxErrorsOf(files.get("/bad.ts")!).length).toBeGreaterThan(0)
  expect(syntaxErrorsOf(files.get("/c.jsx")!)).toEqual([])
})

test("concurrent programs with the same path keep their own types", async () => {
  const sources = ["export const q = 1", "export const q = 'two'"]
  const texts = await Promise.all(
    sources.map(async (code) => {
      const program = await createProgram([{ path: "/src/a.ts", code }], options)
      const type = await program.checker.getTypeAtLocation(initializer(program.getSourceFile("/src/a.ts")!, 0).name)
      const text = await program.checker.typeToString(type)
      await program.dispose()
      return text
    })
  )
  expect(texts).toEqual(["1", '"two"'])
})

test("an import edge decides the target, and a missing edge stays unresolved", async () => {
  const sources = [
    { path: "/w/src/a.ts", code: "import { z } from 'virt'\nexport const k = z" },
    { path: "/w/lib/z.ts", code: "export const z = 7" },
  ]
  const typeOfK = async (edges: Parameters<typeof createProgram>[2]): Promise<string> => {
    const program = await createProgram(sources, options, edges)
    const name = initializer(program.getSourceFile("/w/src/a.ts")!, 1).name
    const text = await program.checker.typeToString(await program.checker.getTypeAtLocation(name))
    const symbol = await program.checker.getSymbolAtLocation(name)
    expect(symbol!.valueDeclaration).toBe(initializer(program.getSourceFile("/w/src/a.ts")!, 1))
    await program.dispose()
    return text
  }
  expect(await typeOfK([{ directory: "/w/src", specifier: "virt", target: "/w/lib/z.ts" }])).toBe("7")
  expect(await typeOfK([])).toBe("any")
})

test("a query accepts a node of another tree with the same text, and rejects other text", async () => {
  const code = "/** doc */ export const k = { v: 7 }\nexport const m = k.v"
  const program = await createProgram([{ path: "/a.ts", code }], options)
  const nameIn = async (text: string): Promise<ast.Node> => initializer((await parseSources([{ path: "/a.ts", code: text }])).get("/a.ts")!, 1).name
  const symbol = await program.checker.getSymbolAtLocation(await nameIn(code))
  expect(symbol!.valueDeclaration).toBe(initializer(program.getSourceFile("/a.ts")!, 1))
  const stale = await nameIn(`\n${code}`)
  await expect(program.checker.getSymbolAtLocation(stale)).rejects.toThrow("does not contain this version")
  await program.dispose()
})

test("optional members and type-only imports read through the renamed fields", async () => {
  const code = "import type { A } from './b'\nimport { B } from './b'\ninterface I { a?: A; b: B; c?(): void }\nclass C { d?: A; e!: A }"
  const file = (await parseSources([{ path: "/a.ts", code }])).get("/a.ts")!
  const clause = (index: number) => (file.statements[index] as ast.ImportDeclaration).importClause
  expect([isTypeOnlyImport(clause(0)), isTypeOnlyImport(clause(1))]).toEqual([true, false])
  const members = [...(file.statements[2] as ast.InterfaceDeclaration).members, ...(file.statements[3] as ast.ClassDeclaration).members]
  expect(members.map((member) => questionTokenOf(member) !== undefined)).toEqual([true, false, true, true, false])
})

test("a hole in an array pattern is an omitted expression, not a binding", async () => {
  const file = (await parseSources([{ path: "/a.ts", code: "const [, a] = x\nconst y = [, 1]" }])).get("/a.ts")!
  const pattern = initializer(file, 0).name as ast.ArrayBindingPattern
  const list = initializer(file, 1).initializer as ast.ArrayLiteralExpression
  expect(pattern.elements.map((item) => [lang.isOmittedExpression(item), lang.isBindingElement(item)])).toEqual([
    [true, false],
    [false, true],
  ])
  expect(list.elements.map((item) => lang.isOmittedExpression(item))).toEqual([true, false])
})

test.each(["bun", "node"])(
  "%s waits for a pending request, then exits while the server is idle",
  async (runtime) => {
    const client = resolve(import.meta.dir, "../src/lang/ts/client.ts")
    const built = await Bun.build({ entrypoints: [client], target: "node", packages: "external" })
    const code = `${await built.outputs[0]!.text()}\nconst f = await parseSources([{ path: "/a.ts", code: "const a = 1" }]); console.log("statements", f.get("/a.ts").statements.length)`
    const child = Bun.spawn([runtime, "--input-type=module", "-e", code], { cwd: resolve(import.meta.dir, ".."), stdout: "pipe", stderr: "pipe", timeout: 20_000 })
    const [out, err, exit] = await Promise.all([new Response(child.stdout).text(), new Response(child.stderr).text(), child.exited])
    expect({ out: out.trim(), exit, err: exit === 0 ? "" : err }).toEqual({ out: "statements 1", exit: 0, err: "" })
  },
  30_000
)

test("heritage elements, and JSX text keep their TypeScript 5 meaning", async () => {
  const file = await lang.parseSource("a.ts", "class A extends f(x) implements C {}\ninterface I extends n.J<string> {}")
  const bases = file.statements
    .flatMap((s) => (lang.isClassDeclaration(s) || lang.isInterfaceDeclaration(s) ? (s.heritageClauses ?? []) : []))
    .flatMap((c) => c.types.map((t) => lang.heritageExpression(t).getText()))
  expect(bases).toEqual(["f(x)", "C", "n.J"])
  const emitted = await lang.transpileModule("const v = <div>a &amp;\n  b</div>", "t.tsx", { jsx: lang.JsxEmit.React, jsxFactory: "el", target: lang.ScriptTarget.ES2022 })
  expect(emitted).toContain('"a & b"')
})

test("a parsed file keeps the relative path of its caller", async () => {
  const file = await parseSource("deep/a.ts", "export const a = 1")
  expect<string>(file.fileName).toBe("deep/a.ts")
  expect<string>(file.statements[0]!.getSourceFile().fileName).toBe("deep/a.ts")
  expect<string>((await parseSource("deep/a.ts", "export const a = 1")).fileName).toBe("deep/a.ts")
  const program = await createProgram([{ path: "/deep/a.ts", code: "export const a = 1" }], options)
  expect<string>(program.getSourceFile("/deep/a.ts")!.fileName).toBe("/deep/a.ts")
  expect<string>((await parseSource("../up.ts", "1")).fileName).toBe("../up.ts")
})

test("two imports of one module give one resolution entry", async () => {
  const edge = { directory: "/", specifier: "./b", target: "/b.ts" }
  const program = await createProgram(
    [
      { path: "/a.ts", code: 'import { b } from "./b"; import * as all from "./b"; b' },
      { path: "/b.ts", code: "export const b = 1" },
    ],
    options,
    [edge, edge]
  )
  expect(program.getSourceFile("/a.ts")).toBeDefined()
})

test("a new server starts after the old one is lost", async () => {
  const { api } = await compilerApi()
  ;(api as unknown as { client: { process: { kill: () => void } } }).client.process.kill()
  await new Promise((resolve) => setTimeout(resolve, 100))
  expect((await parseSource("again.ts", "const a = 1")).statements).toHaveLength(1)
})

test("a repeated question does not reach the compiler process again", async () => {
  const program = await createProgram([{ path: "/a.ts", code: "const a = 1; export const b = a" }], options)
  const names: ast.Node[] = []
  const visit = (node: ast.Node): void => {
    if (lang.isIdentifier(node)) names.push(node)
    node.forEachChild(visit)
  }
  visit(program.getSourceFile("/a.ts")!)
  const first = program.checker.getSymbolAtLocation(names[0]!)
  expect(program.checker.getSymbolAtLocation(names[0]!)).toBe(first)
  expect(await program.checker.getSymbolAtLocation(names.at(-1)!)).toBe((await first)!)
})

test("code from another file type keeps its name and uses the given language", async () => {
  const page = await parseSource("/index.html", "const a = <b>x</b>", ".tsx")
  expect<string>(page.fileName).toBe("/index.html")
  expect(syntaxErrorsOf(page)).toEqual([])
  expect(syntaxErrorsOf(await parseSource("/other.html", "const a = <b>x</b>"))).not.toEqual([])
  const program = await createProgram(
    [
      { path: "/a.ts", code: 'import { b } from "./B.vue"; b' },
      { path: "/B.vue", code: "export const b = 1" },
    ],
    options,
    [{ directory: "/", specifier: "./B.vue", target: "/B.vue" }]
  )
  const use = (program.getSourceFile("/a.ts")!.statements[1] as ast.ExpressionStatement).expression
  const symbol = await program.checker.getAliasedSymbol((await program.checker.getSymbolAtLocation(use))!)
  expect<string | undefined>(symbol.declarations?.[0]?.getSourceFile().fileName).toBe("/B.vue")
  expect(symbol.declarations?.[0]?.getSourceFile()).toBe(program.getSourceFile("/B.vue")!)
})

test("a boolean type has the members true and false by name", async () => {
  const program = await createProgram([{ path: "/a.ts", code: "declare const flag: boolean; flag" }], options)
  const type = await program.checker.getTypeAtLocation((program.getSourceFile("/a.ts")!.statements[1] as ast.ExpressionStatement).expression)
  expect(type.isUnion() && type.types.map((member) => member.intrinsicName)).toEqual(["false", "true"])
})

test("equal files in two programs have trees, symbols and names of their own", async () => {
  const sources = [
    { path: "/a.ts", code: 'import * as all from "./b"; export const use = all' },
    { path: "/b.ts", code: "export const b = 1" },
  ]
  const [one, two] = await Promise.all([createProgram(sources, options), createProgram(sources, options)])
  const [first, second] = [one.getSourceFile("/b.ts")!, two.getSourceFile("/b.ts")!]
  expect(first).not.toBe(second)
  expect(await parseSource("/b.ts", sources[1]!.code)).not.toBe(first)
  const symbol = await one.checker.getSymbolAtLocation(first)
  expect(symbol?.name).toBe('"/b"')
  expect(symbol).not.toBe(await two.checker.getSymbolAtLocation(second))
  const use = (one.getSourceFile("/a.ts")!.statements[1] as ast.VariableStatement).declarationList.declarations[0]!.name
  expect(await one.checker.typeToString(await one.checker.getTypeAtLocation(use))).toBe('typeof import("/b")')
})

test("emit starts a script with a directive and leaves a module as it is", async () => {
  expect(await transpileModule("const a: number = 1", "a.ts", { target: 9 })).toBe('"use strict";\nconst a = 1;\n')
  expect(await transpileModule("export const a: number = 1", "a.ts", { target: 9, module: 99 })).toBe("export const a = 1;\n")
})

test("the global undefined has an empty declaration list", async () => {
  const program = await createProgram([{ path: "/a.ts", code: "undefined" }], options)
  const symbol = await program.checker.getSymbolAtLocation((program.getSourceFile("/a.ts")!.statements[0] as ast.ExpressionStatement).expression)
  expect(symbol?.declarations).toEqual([])
})

test("a request runs again on a new server when the server is lost", async () => {
  const { api } = await compilerApi()
  const server = (api as unknown as { client: { process: { kill: (signal: string) => void } } }).client.process
  const parsed = parseSource("/lost.ts", "export const a = 1")
  server.kill("SIGKILL")
  expect((await parsed).statements).toHaveLength(1)
  const program = await createProgram([{ path: "/b.ts", code: "export const b = 1" }], options)
  expect(program.getSourceFile("/b.ts")?.statements).toHaveLength(1)
})

test("same-directory files can disagree about a package without changing each other's binding", async () => {
  const code = "import { x } from 'pkg'; export const y=x"
  const sources = [
    { path: "/src/a.ts", code },
    { path: "/src/b.ts", code },
    { path: "/src/unmapped.ts", code },
    { path: "/src/other.ts", code: "import { y } from './b'; export const z=y" },
    { path: "/one.ts", code: "export const x=1" },
    { path: "/two.ts", code: "export const x=2" },
  ]
  const edges = [
    { importer: "/src/a.ts", specifier: "pkg", target: "/one.ts" },
    { importer: "/src/b.ts", specifier: "pkg", target: "/two.ts" },
    { importer: "/src/other.ts", specifier: "./b", target: "/src/b.ts" },
  ]
  for (const order of [edges, edges.toReversed()]) {
    const p = await createProgram(sources, options, order)
    try {
      const read = async (path: string) => {
        const file = p.getSourceFile(path)!
        expect(String(file.fileName)).toBe(path)
        const name = initializer(file, 1).name
        return p.checker.typeToString(await p.checker.getTypeAtLocation(name))
      }
      expect(await read("/src/a.ts")).toBe("1")
      expect(await read("/src/b.ts")).toBe("2")
      expect(await read("/src/other.ts")).toBe("2")
      expect(await read("/src/unmapped.ts")).toBe("any")
      const diagnostics = await p.getSemanticDiagnostics()
      expect(diagnostics.filter((d) => d.code === 2307).map((d) => String(d.fileName))).toEqual(["/src/unmapped.ts"])
    } finally {
      await p.dispose()
    }
  }
})

test("two conflicting targets for one import are not resolved by insertion order", async () => {
  const a = { importer: "/a.ts", specifier: "pkg", target: "/one.ts" }
  await expect(createProgram([{ path: "/a.ts", code: "import 'pkg'" }], options, [a, { ...a, target: "/two.ts" }])).rejects.toThrow("Conflicting import targets")
})
