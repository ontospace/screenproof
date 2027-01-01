import { afterAll, expect, test } from "bun:test"
import { resolve } from "node:path"
import * as ast from "tsrs/ast"
import { closeCompiler, createProgram, parseSources, syntaxErrorsOf } from "../src/lang/ts/client"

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
