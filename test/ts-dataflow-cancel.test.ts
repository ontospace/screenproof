import { afterAll, expect, spyOn, test } from "bun:test"
import { mkdtempSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join } from "node:path"
import { Worker } from "node:worker_threads"
import * as langTs from "../src/lang/ts"
import { closeCompiler, CompilerAbortedError, parseSources, syntaxErrorsOf } from "../src/lang/ts/client"
import { resolveWorkerUrl } from "../src/verify/shard-dispatch"
import { makeReactPlugin } from "../src/plugins/react-source"
import { syntax } from "../src/standard/syntax"
import { createAstCache, loadTypeScript, type AstCache } from "../src/verify/ast-utils"
import { runAutoProofs } from "../src/verify/auto-proof"
import { runFormalVerifiers } from "../src/verify/formal-verifiers"
import { createDataflowProgram, createDataflowProgramCache, getOrCreateDataflowProgram, type DataflowFile } from "../src/verify/ts-dataflow"
import { SYNTHETIC_LIB_PATH } from "../src/verify/ts-dataflow/lib-source"
import { verifyReactComponent, verifyReactTree } from "../src/verify/react/index"
import { verifySources } from "../src/plugins/project-source"

afterAll(closeCompiler)

const typeOfVar = async (program: Awaited<ReturnType<typeof createDataflowProgram>>, path: string, stmtIndex: number): Promise<string> => {
  const sf = program.getSourceFile(path)!
  const stmt = sf.statements[stmtIndex] as langTs.VariableStatement
  const name = stmt.declarationList.declarations[0]!.name
  return await program.checker.typeToString(await program.checker.getTypeAtLocation(name))
}

test("pre-aborted createDataflowProgram and getOrCreateDataflowProgram reject with CompilerAbortedError without poisoning caches", async () => {
  const ts = (await loadTypeScript())!
  const files: readonly DataflowFile[] = [
    { path: "src/a.ts", code: "import { x } from './b'\nexport const y = x\n" },
    { path: "src/b.ts", code: "export const x = 42\n" },
  ]
  const controller = new AbortController()
  controller.abort()

  await expect(createDataflowProgram(ts, files, { signal: controller.signal })).rejects.toBeInstanceOf(CompilerAbortedError)
  await expect(getOrCreateDataflowProgram(ts, files, { signal: controller.signal })).rejects.toBeInstanceOf(CompilerAbortedError)

  const lru = createDataflowProgramCache(4)
  await expect(lru.get(ts, files, { signal: controller.signal })).rejects.toBeInstanceOf(CompilerAbortedError)
  expect(lru.size()).toBe(0)

  // Immediate uncancelled call with the exact same `files` array reference succeeds with exact symbols & types.
  const program = await getOrCreateDataflowProgram(ts, files)
  expect(await typeOfVar(program, "src/a.ts", 1)).toBe("42")
  const sfA = program.getSourceFile("src/a.ts")!
  const yDecl = (sfA.statements[1] as langTs.VariableStatement).declarationList.declarations[0]!
  const sym = await program.symbolOf(yDecl.name)
  expect(sym?.getName()).toBe("y")
  expect(sym?.valueDeclaration).toBe(yDecl)

  const cached = await lru.get(ts, files)
  expect(await typeOfVar(cached, "src/a.ts", 1)).toBe("42")
  expect(lru.size()).toBe(1)

  await program.program.dispose()
  await cached.program.dispose()
})

test("createDataflowProgram checks AstCache.has, batches only uncached files without SYNTHETIC_LIB, and preserves edge isolation", async () => {
  const ts = (await loadTypeScript())!
  const baseCache = createAstCache(ts)
  const hasCalls: string[] = []
  const getCalls: string[] = []
  const trackedCache: AstCache = {
    has: (path, code) => {
      hasCalls.push(path)
      return baseCache.has(path, code)
    },
    get: (path, code) => {
      getCalls.push(path)
      return baseCache.get(path, code)
    },
    clear: () => baseCache.clear(),
    size: () => baseCache.size(),
  }

  // Warm cache for src/a.ts and a stale version of src/b.ts (so src/b.ts must be re-parsed in the uncached batch).
  await baseCache.get("src/a.ts", "import { v } from 'pkg'\nexport const outA = v\n")
  await baseCache.get("src/b.ts", "export const stale = 0\n")

  const files: readonly DataflowFile[] = [
    { path: "src/a.ts", code: "import { v } from 'pkg'\nexport const outA = v\n", imports: new Map([["pkg", "src/one.ts"]]) },
    { path: "src/b.ts", code: "import { v } from 'pkg'\nexport const outB = v\n", imports: new Map([["pkg", "src/two.ts"]]) },
    { path: "src/unmapped.ts", code: "import { v } from 'pkg'\nexport const outU = v\n", imports: new Map() },
    { path: "src/one.ts", code: "export const v = 111\n" },
    { path: "src/two.ts", code: "export const v = 222\n" },
  ]

  const parseSpy = spyOn(langTs, "parseSources")
  try {
    const program = await createDataflowProgram(ts, files, { astCache: trackedCache })
    try {
      // Only src/a.ts had a valid cache hit via has() -> get(); src/b.ts had stale text and was NOT fetched via get().
      expect(hasCalls).toContain("src/a.ts")
      expect(hasCalls).toContain("src/b.ts")
      expect(getCalls).toEqual(["src/a.ts"])

      // All uncached files were batched in a single parseSources call, excluding SYNTHETIC_LIB and cached src/a.ts, with skipDiagnostics: true.
      expect(parseSpy).toHaveBeenCalledTimes(1)
      const [batchedSources, batchedOpts] = parseSpy.mock.calls[0]!
      const batchedPaths = batchedSources.map((s) => s.path).sort()
      expect(batchedPaths).toEqual(["/src/b.ts", "/src/one.ts", "/src/two.ts", "/src/unmapped.ts"])
      expect(batchedPaths).not.toContain(SYNTHETIC_LIB_PATH)
      expect(batchedPaths).not.toContain("/src/a.ts")
      expect(batchedOpts?.skipDiagnostics).toBe(true)

      // Exact edge semantics: matching edges resolve to isolated targets; missing edge stays unresolved (`any`).
      expect(await typeOfVar(program, "src/a.ts", 1)).toBe("111")
      expect(await typeOfVar(program, "src/b.ts", 1)).toBe("222")
      expect(await typeOfVar(program, "src/unmapped.ts", 1)).toBe("any")
    } finally {
      await program.program.dispose()
    }
  } finally {
    parseSpy.mockRestore()
  }
})

test("parseSources with skipDiagnostics: true skips recording diagnostics while default parseSources records syntaxErrorsOf", async () => {
  const sources = [
    { path: "/ok.ts", code: "export const ok = 1\n" },
    { path: "/broken.ts", code: "export const = ;\n" },
  ]
  const withDiag = await parseSources(sources)
  expect(syntaxErrorsOf(withDiag.get("/ok.ts")!)).toEqual([])
  expect(syntaxErrorsOf(withDiag.get("/broken.ts")!).length).toBeGreaterThan(0)

  const withoutDiag = await parseSources(sources, { skipDiagnostics: true })
  expect(withoutDiag.get("/ok.ts")!.statements).toHaveLength(1)
  expect(withoutDiag.get("/broken.ts")!.statements.length).toBeGreaterThan(0)
  // Skipping diagnostics must never masquerade as zero syntax errors.
  expect(() => syntaxErrorsOf(withoutDiag.get("/ok.ts")!)).toThrow("No parse result is recorded")
  expect(() => syntaxErrorsOf(withoutDiag.get("/broken.ts")!)).toThrow("No parse result is recorded")
})

test("react-source plugin emits explicit inconclusive findings when aborted mid-loop instead of silent pass", async () => {
  const controller = new AbortController()
  let componentCalls = 0
  const plugin = makeReactPlugin(
    {
      verifyReactComponent: async (code, opts) => {
        componentCalls += 1
        const res = await verifyReactComponent(code, opts)
        // Abort after first component so second component hits the mid-loop cancellation check.
        controller.abort()
        return res
      },
      verifyReactTree,
    },
    true
  )
  const files = new Map([
    ["src/First.tsx", "export function First() { return <div>one</div> }\n"],
    ["src/Second.tsx", "export function Second() { return <div>two</div> }\n"],
  ])
  const enabledRuleIds = new Set(["react/hook-order", "react/provider-key-composition"])
  const analysis = plugin.rules[0]!.analysis!
  const report = await analysis.run({
    project: {
      rootDir: "/proj",
      files: [...files.keys()],
      readFile: (p) => files.get(p),
      frameworks: ["react"],
    },
    enabledRuleIds,
    signal: controller.signal,
  })
  expect(componentCalls).toBe(1)
  const hookInc = report.findings.find((f) => f.code === "react/hook-order")
  const providerInc = report.findings.find((f) => f.code === "react/provider-key-composition")
  expect(hookInc).toMatchObject({ code: "react/hook-order", location: "src/Second.tsx", severity: "inconclusive", level: "unverified" })
  expect(providerInc).toMatchObject({ code: "react/provider-key-composition", location: "/proj", severity: "inconclusive", level: "unverified" })
  expect(report.coveredRuleIds.has("react/hook-order")).toBe(false)
  expect(report.coveredRuleIds.has("react/provider-key-composition")).toBe(false)
})

test("syntax.inspect, verifySources, runFormalVerifiers, and runAutoProofs report explicit inconclusive on abort", async () => {
  const controller = new AbortController()
  controller.abort()
  const project = {
    rootDir: "/proj",
    files: ["src/a.ts"],
    readFile: (p: string) => (p === "src/a.ts" ? "export const x = 1\n" : undefined),
  }

  const syntaxReport = await syntax.inspect({ project, enabledRuleIds: new Set(["core/parse-error", "dangerous-html"]), signal: controller.signal })
  expect(syntaxReport.findings.some((f) => f.code === "core/parse-error" && f.severity === "inconclusive" && f.level === "unverified")).toBe(true)
  expect(syntaxReport.findings.some((f) => f.code === "dangerous-html" && f.severity === "inconclusive" && f.level === "unverified")).toBe(true)

  const srcReport = await verifySources({ project, enabledRuleIds: new Set(["test/rule"]), signal: controller.signal }, "test/rule", async () => {})
  expect(srcReport.findings).toHaveLength(1)
  expect(srcReport.findings[0]).toMatchObject({ code: "test/rule", severity: "inconclusive", level: "unverified" })

  const formalReport = await runFormalVerifiers({ project, enabledRuleIds: new Set(["ts/div-by-zero"]), signal: controller.signal })
  expect(formalReport.findings.some((f) => f.code === "ts/div-by-zero" && f.severity === "inconclusive" && f.level === "unverified")).toBe(true)

  const autoReport = await runAutoProofs([{ path: "src/a.ts", code: "export const div = (a: number, b: number) => a / b\n" }], {
    enabledRuleIds: new Set(["ts/div-by-zero"]),
    signal: controller.signal,
  })
  expect(autoReport.trustBoundary.some((b) => b.surface === "auto-proof:cancelled")).toBe(true)
})

test("syntax.inspect converts CompilerLostError to explicit cancellation when signal is aborted", async () => {
  const controller = new AbortController()
  const parseSpy = spyOn(langTs, "parseSources").mockImplementation(async () => {
    controller.abort()
    throw new langTs.CompilerLostError("Pending response rejected since connection got disposed")
  })
  try {
    const report = await syntax.inspect({
      project: {
        rootDir: "/proj",
        files: ["src/a.ts"],
        readFile: () => "export const x = 1\n",
      },
      enabledRuleIds: new Set(["core/parse-error", "dangerous-html"]),
      signal: controller.signal,
    })
    expect(report.findings).toHaveLength(2)
    for (const f of report.findings) {
      expect(f.severity).toBe("inconclusive")
      expect(f.level).toBe("unverified")
      expect(f.message).toBe("Analysis was cancelled before completion.")
      expect(f.meta?.analysisFailure).toBe(true)
    }
    expect(report.coveredRuleIds.size).toBe(0)
  } finally {
    parseSpy.mockRestore()
  }
})

test("extract shard worker delivers its result message after closeCompiler()", async () => {
  const cwd = mkdtempSync(join(tmpdir(), "sp-worker-close-"))
  try {
    writeFileSync(
      join(cwd, "discard.ts"),
      "export function discard(parent: HTMLElement) {\n  const nodes = parent.children\n  for (let i = 0; i < nodes.length; i += 1) parent.removeChild(nodes[i])\n}\n"
    )
    const workerUrl = resolveWorkerUrl()
    expect(workerUrl).toBeDefined()
    const worker = new Worker(workerUrl!, {
      workerData: {
        kind: "extract",
        rootDir: cwd,
        files: ["discard.ts"],
        features: { frameworks: [], capabilities: {} },
        enabledRuleIds: ["web/live-collection-mutation-loop"],
        deepEnabledRuleIds: [],
        skipSmt: true,
        runExtract: true,
      },
    })
    const messages: unknown[] = []
    const errors: unknown[] = []
    const exitCode = await new Promise<number>((resolveExit) => {
      worker.on("message", (msg) => messages.push(msg))
      worker.on("error", (err) => errors.push(err))
      worker.on("exit", (code) => resolveExit(code))
    })
    expect(errors).toEqual([])
    expect(exitCode).toBe(0)
    expect(messages).toHaveLength(1)
    const payload = messages[0] as { readonly kind: string; readonly extractResult?: { readonly findings: readonly { readonly code: string }[] } }
    expect(payload.kind).toBe("extract")
    expect(payload.extractResult?.findings).toContainEqual(expect.objectContaining({ code: "web/live-collection-mutation-loop" }))
  } finally {
    rmSync(cwd, { recursive: true, force: true })
  }
}, 30_000)
