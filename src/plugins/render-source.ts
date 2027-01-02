import { isTypeOnlyImport } from "../lang/ts/compat"
import { defineCompilerPlugin, type AnalysisRule } from "../kernel/analysis"
import { isCodeRel, type TsModule, type TsSourceFile } from "../verify/ast-utils"
import type { HydrationOptions, HydrationReport } from "../verify/hydration"
import type { RenderCostSourceOptions, RenderCostReport } from "../verify/render-cost"
import { COST_RULE_ID, IDENTITY_RULE_ID } from "../verify/render-cost/policy"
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
const cost = COST_RULE_ID
const identity = IDENTITY_RULE_ID

const isIdentityFinding = (kind: string): boolean => kind === "broken-memo-inline-prop" || kind === "context-provider-inline-value"

const renderCostRemediation = (kind: string): string => {
  if (kind === "context-provider-inline-value") {
    return "Memoize the context provider value with useMemo (or hoist a static value to module scope) so repeat renders preserve object identity."
  }
  if (kind === "broken-memo-inline-prop") {
    return "Memoize the prop with useMemo/useCallback (or hoist a static value to module scope) so React.memo can bail out on repeat renders."
  }
  return "Virtualize long lists (> 1,000 rows) to keep rendered DOM node counts bounded."
}

const makeRenderCostRule = (id: typeof cost | typeof identity, portable: boolean): AnalysisRule => ({
  id,
  title: id === identity ? "P32 React memo prop and context provider value identity" : "P32 DOM cardinality budget and nested list fan-out",
  category: "policy",
  preset: "performance",
  defaultSeverity: "error",
  proofLevel: "static-ir-proved",
  needs: portable ? ["ast", "view-ir"] : ["ast", "view-ir", "smt"],
  appliesTo: (p) => p.files.some(isCodeRel),
  pack: "performance",
  trustBoundary:
    id === identity
      ? "Compare allocated identities of memoized component props and context provider values across paired initial and repeat renders."
      : "Compare mounted subtrees and re-render paths under the supplied list-length bound.",
  optionsSchema:
    id === identity
      ? { type: "object", properties: {}, additionalProperties: false }
      : {
          type: "object",
          properties: { maxDomNodes: { type: "number", min: 0 }, maxListLength: { type: "number", min: 0, max: 4294967295 } },
          additionalProperties: false,
        },
})

export const makeRenderCostPlugin = (verify: RenderApi, portable: boolean) =>
  defineCompilerPlugin({
    name: "@ontoapp/screenproof/renderCost",
    version: "1.0.0",
    phase: "source",
    rules: [makeRenderCostRule(cost, portable), makeRenderCostRule(identity, portable)],
    run: async (input) => {
      const wantCost = input.enabledRuleIds.has(cost)
      const wantIdentity = input.enabledRuleIds.has(identity)
      const settings = input.options?.get(cost)
      const maxDomNodes = settings?.maxDomNodes
      const maxListLength = settings?.maxListLength
      const budget = typeof maxDomNodes === "number" && typeof maxListLength === "number" ? { maxDomNodes, maxListLength } : undefined
      if (wantCost && !budget && (maxDomNodes !== undefined || maxListLength !== undefined))
        throw new TypeError("performance/dom-cardinality requires maxDomNodes and maxListLength together.")
      const report = await verifySources(input, wantCost ? cost : identity, async (source, { program, projectFiles, findings, proved, boundary }) => {
        const file = source.path
        const sourceFile = program.getSourceFile(file)!
        const res = await verify(source.code, {
          fileName: file,
          sourceFile,
          program,
          projectFiles,
          skipSmt: portable || input.skipSmt === true,
          ...(input.signal ? { signal: input.signal } : {}),
          ...(input.timeoutMs !== undefined ? { timeoutMs: input.timeoutMs } : {}),
          ...(input.cache ? { cache: input.cache } : {}),
          ...(budget ? { budget } : {}),
        })
        let emitted = false
        for (const f of res.findings) {
          const ruleId = isIdentityFinding(f.code) ? identity : cost
          if (!input.enabledRuleIds.has(ruleId)) continue
          emitted = true
          findings.push({
            code: ruleId,
            severity: f.severity,
            location: f.file + ":" + f.line,
            message: f.message,
            level: f.level,
            remediation: renderCostRemediation(f.code),
            meta: { subject: f.subject, kind: f.code },
            ...(f.counterexample === undefined ? {} : { counterexample: f.counterexample }),
          })
        }
        for (const item of res.inconclusive) {
          const targets = /identity|comparator|key/i.test(item.reason) && wantIdentity ? [identity] : [...(wantCost ? [cost] : []), ...(wantIdentity ? [identity] : [])]
          for (const ruleId of targets) {
            emitted = true
            findings.push({
              code: ruleId,
              severity: "inconclusive",
              location: item.file + ":" + item.line,
              message: item.subject + " — " + item.reason,
              level: "unverified",
              meta: { subject: item.subject },
            })
          }
        }
        for (const claim of res.proved) {
          if (wantCost) {
            emitted = true
            proved.push({ ...claim, ruleId: cost, file })
          }
          if (wantIdentity) {
            emitted = true
            proved.push({
              ...claim,
              ruleId: identity,
              property: "No modeled allocation-driven memo prop or context provider identity churn on repeat renders",
              file,
            })
          }
        }
        if (emitted) for (const item of res.trustBoundary) boundary.set(JSON.stringify(item), item)
      })
      const coveredRuleIds = new Set(report.coveredRuleIds)
      if (wantCost) coveredRuleIds.add(cost)
      if (wantIdentity) coveredRuleIds.add(identity)
      return { ...report, coveredRuleIds }
    },
  })

export const makeRenderPlugin = (code: typeof hydration | typeof cost, verify: RenderApi, portable: boolean) => {
  if (code === cost) return makeRenderCostPlugin(verify, portable)
  return defineCompilerPlugin({
    name: "@ontoapp/screenproof/hydration",
    version: "1.0.0",
    phase: "source",
    rules: [
      {
        id: code,
        title: "P28 HydrationProof SSR/CSR determinism and valid HTML nesting",
        category: "correctness",
        preset: "recommended",
        defaultSeverity: "error",
        proofLevel: "static-ir-proved",
        needs: portable ? ["ast", "view-ir"] : ["ast", "view-ir", "smt"],
        appliesTo: (p) => p.files.some(isCodeRel),
        pack: "core",
        trustBoundary: "Compare server and client host trees with shared render inputs in SSR projects.",
        optionsSchema: {
          type: "object",
          properties: { ssr: { type: "boolean" } },
          additionalProperties: false,
        },
      },
    ],
    run: async (input) => {
      const settings = input.options?.get(code)
      return verifySources(input, code, async (source, { program, projectFiles, findings, proved, boundary }) => {
        const file = source.path
        const sourceFile = program.getSourceFile(file)!
        if (!(typeof settings?.ssr === "boolean" ? settings.ssr : serverEntry(program.ts, sourceFile, input.project.capabilities?.ssr))) return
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
          checkSsrDrift: true,
          flagUnknownExternalCalls: false,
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
