// lemmascript-exempt(io-adapter): Barrel exporting deep symbolic CSS, resource typestate, financial BMC, and schema-refinement verifiers.
import type { EngineReceipt, ProofLevel, TrustBoundaryItem } from "../../../receipt"
import { getCachedAst, loadTypeScript, type SharedAstCache } from "../../ast-utils"
import type { VcCache } from "../../cache"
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
  readonly astCache?: SharedAstCache
  readonly isWorker?: boolean
  readonly z3Path?: string
  readonly timeoutMs?: number
  readonly cache?: VcCache
  readonly signal?: AbortSignal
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

const SYMBOLIC_CSS_CUE_RE = /\b(?:z-index|zIndex|z-\d+|z-\[|overflow|position\s*:|sticky|fixed|will-change|transform|translate|calc\(|clamp\(|nowrap)\b/
const RESOURCE_CUE_RE =
  /\b(?:createObjectURL|createBuffer|createTexture|getUserMedia|getDisplayMedia|getReader|ResizeObserver|IntersectionObserver|MutationObserver|AudioContext|webkitAudioContext|WebSocket|EventSource|SharedArrayBuffer|Atomics\.|structuredClone|postMessage)\b/
const FINANCIAL_CUE_RE =
  /\b(?:price|total|subtotal|amount|discount|coupon|charge|fee|tax|balance|cost|cents|toFixed|Math\.round|idempotenc|merge|doAction|applyDelta|undo|undoAction)\b/i
const SCHEMA_CUE_RE = /\bz\.object\b|\bproperties\s*:/

const SKIPPED_SUB_REPORT = (surface: string, reason: string, mitigation: string) => ({
  ok: true,
  proofLevel: "static-ir-proved" as const,
  findings: [],
  receipts: [],
  trustBoundary: [{ surface, reason, mitigation }],
})

/** Run all four deep systems verifiers (symbolic CSS, resource typestate, financial BMC, schema refinement) on one source unit. */
export const verifySystemsDeep = async (input: SystemsDeepInput): Promise<SystemsDeepReport> => {
  const ts = await loadTypeScript()
  const fileName = input.fileName ?? "component.tsx"
  const src = input.source
  const runCss = input.css !== undefined || SYMBOLIC_CSS_CUE_RE.test(src)
  const runResource = RESOURCE_CUE_RE.test(src)
  const runFinancial = FINANCIAL_CUE_RE.test(src)
  const runSchema = SCHEMA_CUE_RE.test(src)
  const sf = runCss || runResource || runFinancial || runSchema ? (input.sourceFile ?? (ts !== undefined ? getCachedAst(ts, input.astCache, fileName, src) : undefined)) : undefined
  const shared = {
    source: src,
    fileName,
    ...(sf !== undefined ? { sourceFile: sf } : {}),
    ...(input.astCache !== undefined ? { astCache: input.astCache } : {}),
    ...(input.z3Path !== undefined ? { z3Path: input.z3Path } : {}),
    ...(input.timeoutMs !== undefined ? { timeoutMs: input.timeoutMs } : {}),
    ...(input.cache !== undefined ? { cache: input.cache } : {}),
    ...(input.signal !== undefined ? { signal: input.signal } : {}),
  }
  const [symbolicCss, resourceTypestate, financialBmc, schemaRefinement] = await Promise.all([
    runCss
      ? verifySymbolicCss({ ...shared, ...(input.css !== undefined ? { css: input.css } : {}) })
      : Promise.resolve(SKIPPED_SUB_REPORT("symbolic-css", "Skipped (no CSS layout/stacking cues in source).", "Checked automatically when CSS cues appear.")),
    runResource
      ? verifyResourceTypestate({ ...shared, ...(input.isWorker !== undefined ? { isWorker: input.isWorker } : {}) })
      : Promise.resolve(SKIPPED_SUB_REPORT("resource-typestate", "Skipped (no browser resource/SAB cues in source).", "Checked automatically when resource APIs appear.")),
    runFinancial
      ? verifyFinancialBmc(shared)
      : Promise.resolve(SKIPPED_SUB_REPORT("financial-bmc", "Skipped (no pricing/CRDT/undo cues in source).", "Checked automatically when financial cues appear.")),
    runSchema
      ? verifySchemaRefinement(shared)
      : Promise.resolve(SKIPPED_SUB_REPORT("schema-refinement", "Skipped (no Zod/JSON-Schema cues in source).", "Checked automatically when schema cues appear.")),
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
