// Barrel exporting deep symbolic CSS, resource typestate, financial BMC, and schema-refinement verifiers.
import type { EngineReceipt, ProofLevel, ReceiptFinding, TrustBoundaryItem } from "../../../receipt"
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
  readonly sourceFile?: import("../../../lang/ts").SourceFile
  readonly astCache?: SharedAstCache
  readonly isWorker?: boolean
  readonly resolveWorkerSource?: ResourceTypestateInput["resolveWorkerSource"]
  readonly z3Path?: string
  readonly timeoutMs?: number
  readonly cache?: VcCache
  readonly signal?: AbortSignal
}

export interface SystemsDeepReport {
  readonly ok: boolean
  readonly proofLevel: ProofLevel
  readonly findings: readonly SystemsDeepFinding[]
  readonly incomplete: readonly ReceiptFinding[]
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

export interface SystemsEngineCues {
  readonly css: boolean
  readonly resource: boolean
  readonly financial: boolean
  readonly schema: boolean
}

/** Select source units for lowering. These cues include every supported operation surface. */
export const matchSystemsCues = (src: string, fileName = "component.tsx", hasCss = false): SystemsEngineCues => ({
  css: hasCss || /\.[jt]sx$/i.test(fileName),
  resource:
    /\b(?:URL|Worker|SharedWorker|SharedArrayBuffer|Atomics|ArrayBuffer|MessagePort|OffscreenCanvas|ImageBitmap|createBuffer|createTexture|getUserMedia|getDisplayMedia|getReader|ResizeObserver|IntersectionObserver|MutationObserver|AudioContext|webkitAudioContext|WebSocket|EventSource|structuredClone|postMessage)\b/.test(
      src
    ),
  financial: /(?:total|price|pricing|discount|coupon|tax|fee|amount|cost|balance|cents|merge|undo|doAction|applyDelta|fetch)/i.test(src),
  schema: /\.[jt]sx$/i.test(fileName) || /\b(?:zod|valibot|typebox|useForm|useState|properties)\b/.test(src),
})

const SKIPPED_SUB_REPORT = (surface: string, reason: string, mitigation: string) => ({
  ok: true,
  proofLevel: "unverified" as const,
  checked: false,
  findings: [],
  receipts: [],
  incomplete: [],
  trustBoundary: [{ surface, reason, mitigation }],
})

/** Run all four deep systems verifiers (symbolic CSS, resource typestate, financial BMC, schema refinement) on one source unit. */
export const verifySystemsDeep = async (input: SystemsDeepInput): Promise<SystemsDeepReport> => {
  const ts = await loadTypeScript()
  const fileName = input.fileName ?? "component.tsx"
  const src = input.source
  const cues = matchSystemsCues(src, fileName, input.css !== undefined)
  const sf =
    cues.css || cues.resource || cues.financial || cues.schema
      ? (input.sourceFile ?? (ts !== undefined ? await getCachedAst(ts, input.astCache, fileName, src) : undefined))
      : undefined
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
    cues.css
      ? verifySymbolicCss({ ...shared, ...(input.css !== undefined ? { css: input.css } : {}) })
      : Promise.resolve(SKIPPED_SUB_REPORT("symbolic-css", "Skipped (no CSS layout/stacking cues in source).", "Checked automatically when CSS cues appear.")),
    cues.resource
      ? verifyResourceTypestate({
          ...shared,
          ...(input.isWorker !== undefined ? { isWorker: input.isWorker } : {}),
          ...(input.resolveWorkerSource ? { resolveWorkerSource: input.resolveWorkerSource } : {}),
        })
      : Promise.resolve(SKIPPED_SUB_REPORT("resource-typestate", "Skipped (no browser resource/SAB cues in source).", "Checked automatically when resource APIs appear.")),
    cues.financial
      ? verifyFinancialBmc(shared)
      : Promise.resolve(SKIPPED_SUB_REPORT("financial-bmc", "Skipped (no pricing/CRDT/undo cues in source).", "Checked automatically when financial cues appear.")),
    cues.schema
      ? verifySchemaRefinement(shared)
      : Promise.resolve(SKIPPED_SUB_REPORT("schema-refinement", "Skipped (no Zod/JSON-Schema cues in source).", "Checked automatically when schema cues appear.")),
  ])
  const findings: SystemsDeepFinding[] = [...symbolicCss.findings, ...resourceTypestate.findings, ...financialBmc.findings, ...schemaRefinement.findings]
  const receipts: EngineReceipt[] = [...symbolicCss.receipts, ...resourceTypestate.receipts, ...financialBmc.receipts, ...schemaRefinement.receipts]
  const trustBoundary: TrustBoundaryItem[] = [...symbolicCss.trustBoundary, ...resourceTypestate.trustBoundary, ...financialBmc.trustBoundary, ...schemaRefinement.trustBoundary]
  const subs = { "symbolic-css": symbolicCss, "resource-typestate": resourceTypestate, "financial-bmc": financialBmc, "schema-refinement": schemaRefinement }
  const complete = Object.entries(subs).filter(([, rep]) => rep.checked && rep.incomplete.length === 0)
  const proved = complete.filter(([, rep]) => rep.ok && rep.findings.length === 0).map(([name]) => name)
  const incomplete = Object.values(subs).flatMap((rep) => rep.incomplete)
  const levels = new Set(complete.map(([, rep]) => rep.proofLevel))
  const proofLevel = levels.size === 1 ? [...levels][0]! : "unverified"
  return {
    ok: symbolicCss.ok && resourceTypestate.ok && financialBmc.ok && schemaRefinement.ok,
    proofLevel,
    incomplete,
    findings,
    proved,
    receipts,
    trustBoundary,
    reports: { symbolicCss, resourceTypestate, financialBmc, schemaRefinement },
  }
}
