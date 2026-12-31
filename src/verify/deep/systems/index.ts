// lemmascript-exempt(io-adapter): Barrel exporting deep symbolic CSS, resource typestate, financial BMC, and schema-refinement verifiers.
import type { EngineReceipt, ProofLevel, TrustBoundaryItem } from "../../../receipt"
import { loadTypeScript } from "../../hir"
import { verifyFinancialBmc, type FinancialBmcFinding, type FinancialBmcFindingCode, type FinancialBmcInput, type FinancialBmcReport } from "./financial-bmc"
import {
  verifyResourceTypestate,
  type ResourceTypestateFinding,
  type ResourceTypestateFindingCode,
  type ResourceTypestateInput,
  type ResourceTypestateReport,
} from "./resource-typestate"
import {
  verifySchemaRefinement,
  type SchemaRefinementFinding,
  type SchemaRefinementFindingCode,
  type SchemaRefinementInput,
  type SchemaRefinementReport,
} from "./schema-refinement"
import { verifySymbolicCss, type CegarCssWitness, type SymbolicCssFinding, type SymbolicCssFindingCode, type SymbolicCssInput, type SymbolicCssReport } from "./symbolic-css"

export {
  verifyFinancialBmc,
  verifyResourceTypestate,
  verifySchemaRefinement,
  verifySymbolicCss,
  type CegarCssWitness,
  type FinancialBmcFinding,
  type FinancialBmcFindingCode,
  type FinancialBmcInput,
  type FinancialBmcReport,
  type ResourceTypestateFinding,
  type ResourceTypestateFindingCode,
  type ResourceTypestateInput,
  type ResourceTypestateReport,
  type SchemaRefinementFinding,
  type SchemaRefinementFindingCode,
  type SchemaRefinementInput,
  type SchemaRefinementReport,
  type SymbolicCssFinding,
  type SymbolicCssFindingCode,
  type SymbolicCssInput,
  type SymbolicCssReport,
}

export type SystemsDeepFinding = SymbolicCssFinding | ResourceTypestateFinding | FinancialBmcFinding | SchemaRefinementFinding

export interface SystemsDeepInput {
  readonly source: string
  readonly css?: string
  readonly fileName?: string
  readonly sourceFile?: import("typescript").SourceFile
  readonly isWorker?: boolean
  readonly z3Path?: string
  readonly timeoutMs?: number
}

export interface SystemsDeepReport {
  readonly ok: boolean
  readonly proofLevel: ProofLevel
  readonly findings: readonly SystemsDeepFinding[]
  readonly proved: readonly string[]
  readonly receipts: readonly EngineReceipt[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
  readonly reports: {
    readonly symbolicCss: SymbolicCssReport
    readonly resourceTypestate: ResourceTypestateReport
    readonly financialBmc: FinancialBmcReport
    readonly schemaRefinement: SchemaRefinementReport
  }
}

/** Run all four deep systems verifiers (symbolic CSS, resource typestate, financial BMC, schema refinement) on one source unit. */
export const verifySystemsDeep = async (input: SystemsDeepInput): Promise<SystemsDeepReport> => {
  const ts = await loadTypeScript()
  const fileName = input.fileName ?? "component.tsx"
  const sf = input.sourceFile ?? ts?.createSourceFile(fileName, input.source, ts.ScriptTarget.ES2024, true, fileName.endsWith(".ts") ? ts.ScriptKind.TS : ts.ScriptKind.TSX)
  const shared = {
    source: input.source,
    fileName,
    ...(sf !== undefined ? { sourceFile: sf } : {}),
    ...(input.z3Path !== undefined ? { z3Path: input.z3Path } : {}),
    ...(input.timeoutMs !== undefined ? { timeoutMs: input.timeoutMs } : {}),
  }
  const [symbolicCss, resourceTypestate, financialBmc, schemaRefinement] = await Promise.all([
    verifySymbolicCss({ ...shared, ...(input.css !== undefined ? { css: input.css } : {}) }),
    verifyResourceTypestate({ ...shared, ...(input.isWorker !== undefined ? { isWorker: input.isWorker } : {}) }),
    verifyFinancialBmc(shared),
    verifySchemaRefinement(shared),
  ])
  const findings: SystemsDeepFinding[] = [...symbolicCss.findings, ...resourceTypestate.findings, ...financialBmc.findings, ...schemaRefinement.findings]
  const receipts: EngineReceipt[] = [...symbolicCss.receipts, ...resourceTypestate.receipts, ...financialBmc.receipts, ...schemaRefinement.receipts]
  const trustBoundary: TrustBoundaryItem[] = [...symbolicCss.trustBoundary, ...resourceTypestate.trustBoundary, ...financialBmc.trustBoundary, ...schemaRefinement.trustBoundary]
  const proved: string[] = []
  if (symbolicCss.ok) proved.push("symbolic-css")
  if (resourceTypestate.ok) proved.push("resource-typestate")
  if (financialBmc.ok) proved.push("financial-bmc")
  if (schemaRefinement.ok) proved.push("schema-refinement")
  const hasSmt = [symbolicCss, resourceTypestate, financialBmc, schemaRefinement].some((r) => r.proofLevel === "smt-proved")
  return {
    ok: symbolicCss.ok && resourceTypestate.ok && financialBmc.ok && schemaRefinement.ok,
    proofLevel: hasSmt ? "smt-proved" : "static-ir-proved",
    findings,
    proved,
    receipts,
    trustBoundary,
    reports: { symbolicCss, resourceTypestate, financialBmc, schemaRefinement },
  }
}
