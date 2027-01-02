import { isTypeOnlyImport } from "../lang/ts/compat"
import { defineCompilerPlugin } from "../kernel/analysis"
import { isCodeRel, type TsModule, type TsSourceFile } from "../verify/ast-utils"
import type { HydrationOptions, HydrationReport } from "../verify/hydration"
import type { RenderCostSourceOptions, RenderCostReport } from "../verify/render-cost"
import { verifySources } from "./project-source"

type RenderApi = (source: string, options: HydrationOptions & RenderCostSourceOptions) => Promise<HydrationReport | RenderCostReport>

// Choose an execution environment. A server module import or a framework
// capability establishes the SSR contract, never the parity verdict.
const serverEntry = (ts: TsModule, sf: TsSourceFile, ssr: boolean | undefined): boolean => {
  let native = false
  let server = false
  for (const statement of sf.statements) {
    if (ts.isImportDeclaration(statement) && !isTypeOnlyImport(statement.importClause) && ts.isStringLiteralLike(statement.moduleSpecifier)) {
      const from = statement.moduleSpecifier.text
      if (from === "react-native" || from === "expo" || from.startsWith("expo-")) native = true
      if (from === "react-dom/server" || from.startsWith("react-server-dom") || from.startsWith("next/") || from.startsWith("@remix-run/")) server = true
      if (from === "react-dom/client") {
        const named = statement.importClause?.namedBindings
        if (named && ts.isNamedImports(named) && named.elements.some((m) => !m.isTypeOnly && (m.propertyName ?? m.name).text === "hydrateRoot")) server = true
      }
    }
    if (
      ts.isFunctionDeclaration(statement) &&
      statement.modifiers?.some((m) => m.kind === ts.SyntaxKind.ExportKeyword) &&
      (statement.name?.text === "getServerSideProps" || statement.name?.text === "getStaticProps")
    )
      server = true
  }
  return server || (ssr === true && !native)
}

const hydration = "core/hydration-proof"
const cost = "performance/dom-cardinality"
export const makeRenderPlugin = (code: typeof hydration | typeof cost, verify: RenderApi, portable: boolean) => {
  const ssr = code === hydration
  return defineCompilerPlugin({
    name: "@ontoapp/screenproof/" + (ssr ? "hydration" : "renderCost"),
    version: "1.0.0",
    phase: "source",
    rules: [
      {
        id: code,
        title: ssr ? "P28 HydrationProof SSR/CSR determinism and valid HTML nesting" : "P32 DOM cardinality and render identity",
        category: ssr ? "correctness" : "policy",
        preset: ssr ? "recommended" : "performance",
        defaultSeverity: "error",
        proofLevel: "static-ir-proved",
        needs: portable ? ["ast", "view-ir"] : ["ast", "view-ir", "smt"],
        appliesTo: (p) => p.files.some(isCodeRel),
        pack: ssr ? "core" : "performance",
        trustBoundary: ssr
          ? "Compare server and client host trees with shared render inputs in SSR projects."
          : "Compare mounted subtrees, identities and re-render paths under the supplied list-length bound.",
        optionsSchema: {
          type: "object",
          properties: ssr ? { ssr: { type: "boolean" } } : { maxDomNodes: { type: "number", min: 0 }, maxListLength: { type: "number", min: 0, max: 4294967295 } },
          additionalProperties: false,
        },
      },
    ],
    run: async (input) => {
      const settings = input.options?.get(code)
      const maxDomNodes = settings?.maxDomNodes
      const maxListLength = settings?.maxListLength
      const budget = typeof maxDomNodes === "number" && typeof maxListLength === "number" ? { maxDomNodes, maxListLength } : undefined
      if (!ssr && !budget && (maxDomNodes !== undefined || maxListLength !== undefined))
        throw new TypeError("performance/dom-cardinality requires maxDomNodes and maxListLength together.")
      return verifySources(input, code, async (source, { program, projectFiles, findings, proved, boundary }) => {
        const file = source.path
        const sourceFile = program.getSourceFile(file)!
        if (ssr && !(typeof settings?.ssr === "boolean" ? settings.ssr : serverEntry(program.ts, sourceFile, input.project.capabilities?.ssr))) return
        const report = await verify(source.code, {
          fileName: file,
          sourceFile,
          program,
          projectFiles,
          skipSmt: portable || input.skipSmt === true,
          ...(input.signal ? { signal: input.signal } : {}),
          ...(input.timeoutMs !== undefined ? { timeoutMs: input.timeoutMs } : {}),
          ...(input.cache ? { cache: input.cache } : {}),
          // The project report already emits every unresolved call below as
          // inconclusive. Only a proved mismatch is a hydration violation.
          ...(ssr ? { checkSsrDrift: true, flagUnknownExternalCalls: false } : budget ? { budget } : {}),
        })
        for (const f of report.findings) {
          findings.push({
            code,
            severity: f.severity,
            location: f.file + ":" + f.line,
            message: f.message,
            level: f.level,
            meta: { subject: f.subject, kind: f.code },
            ...(f.counterexample === undefined ? {} : { counterexample: f.counterexample }),
          })
        }
        for (const item of report.inconclusive)
          findings.push({
            code,
            severity: "inconclusive",
            location: item.file + ":" + item.line,
            message: item.subject + " — " + item.reason,
            level: "unverified",
            meta: { subject: item.subject },
          })
        for (const claim of report.proved) proved.push({ ...claim, file })
        if (report.proved.length || report.findings.length || report.inconclusive.length) for (const item of report.trustBoundary) boundary.set(JSON.stringify(item), item)
      })
    },
  })
}
