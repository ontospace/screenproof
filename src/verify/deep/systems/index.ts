// Barrel exporting deep symbolic CSS, resource typestate, financial BMC, and schema-refinement verifiers.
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

export interface SystemsEngineCues {
  readonly css: boolean
  readonly resource: boolean
  readonly financial: boolean
  readonly schema: boolean
}

const OVERLAY_CUE_RE = /\b(?:dropdown|popover|tooltip|menu|dialog|modal|listbox|combobox|autocomplete|select|overlay|backdrop|portal)\b/i
const ZINDEX_CUE_RE = /(?:z-index|zIndex|\bz-\d+|\bz-\[)/
const FIXED_CUE_RE = /(?:position\s*:\s*["']?fixed|className=[^>\n]*\bfixed\b)/
const OVERFLOW_CLIP_CUE_RE = /(?:overflow\s*:\s*["']?(?:hidden|clip)|overflow-(?:[xy]-)?(?:hidden|clip))/
const RESOURCE_CUE_RE =
  /\b(?:createObjectURL|createBuffer|createTexture|getUserMedia|getDisplayMedia|getReader|ResizeObserver|IntersectionObserver|MutationObserver|AudioContext|webkitAudioContext|WebSocket|EventSource|SharedArrayBuffer|Atomics\.|structuredClone|postMessage)\b/
const FINANCIAL_DIRECT_CUE_RE = /\b(?:calculateTotal|idempotencyKey|Idempotency-Key)\b/i
const FINANCIAL_MONEY_CUE_RE = /\b(?:price|subtotal|discount|coupon|currency|checkout|cents|taxAmount|feeAmount|total|amount|cost|balance|charge|tax|fee)\b/i
const FINANCIAL_CALC_CUE_RE =
  /(?:[^\S\r\n][-*][^\S\r\n]|[+*]\s*[\d(]|\bMath\.(?:max|min|round|floor|ceil)\b|\.toFixed\s*\(|\bfetch\s*\(|\b(?:submit|placeOrder|handleSubmit|onSubmit|pay|purchase)\b)/i
const FINANCIAL_ALGEBRA_CUE_RE = /\b(?:function\s+(?:merge|applyDelta|doAction|undo|undoAction)|(?:const|let)\s+(?:merge|applyDelta|doAction|undo|undoAction)\s*=)/
const SCHEMA_DEF_RE = /\bz\.object\b|\bType\.Object\b|\bv\.object\b|\bproperties\s*:\s*\{/
const SCHEMA_CONSUMER_RE = /\b(?:payload|body|submitBody|dataToSend)\b|set(?:Is)?(?:Submitting|Loading|Saving)\s*\(|<input\b|<select\b|\.test\s*\(|\?\?\s*["']["']|\|\|\s*["']["']/

const stripCommentsQuick = (src: string): string => (src.includes("/*") || src.includes("//") ? src.replace(/\/\*[\s\S]*?\*\//g, "").replace(/\/\/[^\n]*/g, "") : src)
const hasCssCue = (src: string, fileName: string): boolean => {
  if (!/\.[jt]sx$/i.test(fileName)) return false
  if (ZINDEX_CUE_RE.test(src) || FIXED_CUE_RE.test(src)) return true
  return OVERFLOW_CLIP_CUE_RE.test(src) && OVERLAY_CUE_RE.test(src)
}
const hasFinancialCodeCue = (src: string): boolean => {
  const code = stripCommentsQuick(src)
  return FINANCIAL_MONEY_CUE_RE.test(code) && FINANCIAL_CALC_CUE_RE.test(code)
}
const hasFinancialCue = (src: string): boolean =>
  FINANCIAL_DIRECT_CUE_RE.test(src) || FINANCIAL_ALGEBRA_CUE_RE.test(src) || (FINANCIAL_MONEY_CUE_RE.test(src) && hasFinancialCodeCue(src))
const hasSchemaCue = (src: string): boolean => SCHEMA_DEF_RE.test(src) && SCHEMA_CONSUMER_RE.test(src)
const hasAnyCue = (cues: SystemsEngineCues): boolean => cues.css || cues.resource || cues.financial || cues.schema

/** Determine which of the four deep systems engines match a source file via tight cue gates. */
export const matchSystemsCues = (src: string, fileName = "component.tsx", hasCss = false): SystemsEngineCues => ({
  css: hasCss || hasCssCue(src, fileName),
  resource: RESOURCE_CUE_RE.test(src),
  financial: hasFinancialCue(src),
  schema: hasSchemaCue(src),
})

const SKIPPED_SUB_REPORT = (surface: string, reason: string, mitigation: string) => ({
  ok: true,
  proofLevel: "static-ir-proved" as const,
  checked: false,
  findings: [],
  receipts: [],
  trustBoundary: [{ surface, reason, mitigation }],
})

/** Run all four deep systems verifiers (symbolic CSS, resource typestate, financial BMC, schema refinement) on one source unit. */
export const verifySystemsDeep = async (input: SystemsDeepInput): Promise<SystemsDeepReport> => {
  const ts = await loadTypeScript()
  const fileName = input.fileName ?? "component.tsx"
  const src = input.source
  const cues = matchSystemsCues(src, fileName, input.css !== undefined)
  const sf = hasAnyCue(cues) ? (input.sourceFile ?? (ts !== undefined ? getCachedAst(ts, input.astCache, fileName, src) : undefined)) : undefined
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
      ? verifyResourceTypestate({ ...shared, ...(input.isWorker !== undefined ? { isWorker: input.isWorker } : {}) })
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
  const proved: string[] = []
  if (cues.css && symbolicCss.ok) proved.push("symbolic-css")
  if (cues.resource && resourceTypestate.ok) proved.push("resource-typestate")
  if (cues.financial && financialBmc.ok && financialBmc.checked === true) proved.push("financial-bmc")
  if (cues.schema && schemaRefinement.ok) proved.push("schema-refinement")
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
