// Orchestrates JSDoc consumer contracts, native //@ ts-dafny verification, and zero-annotation auto-proofs.
import type { ProjectSnapshot } from "../kernel/types"
import type { ReceiptClaim, ReceiptFinding, TrustBoundaryItem } from "../receipt"
import type { SharedAstCache, TsSourceFile } from "./ast-utils"
import { runAutoProofs } from "./auto-proof/index"
import type { VcCache } from "./cache"
import { hasJsdocContractCue, verifyJsdocContracts } from "./jsdoc-contracts"
import { hasContractDirective } from "./ts-dafny/contracts"
import { checkContractMutations, verifyTsFilesWithBayleaf } from "./ts-dafny/index"

const SEV_MAP: Readonly<Record<string, "error" | "warning" | "inconclusive">> = {
  warn: "warning",
  warning: "warning",
  info: "warning",
  inconclusive: "inconclusive",
}
const mapSeverity = (sev: "error" | "warn" | "warning" | "info" | "inconclusive" | undefined): "error" | "warning" | "inconclusive" =>
  (sev !== undefined ? SEV_MAP[sev] : undefined) ?? "error"

const shouldIncludeFile = (rel: string, onlyFiles: ReadonlySet<string> | undefined): boolean => onlyFiles === undefined || onlyFiles.has(rel)
const stripLoc = (loc: string): string => loc.replace(/:\d+(?::\d+)?$/, "")

export interface FormalTsPassInput {
  readonly project: ProjectSnapshot
  readonly codeFiles: readonly { readonly path: string; readonly code: string }[]
  readonly astCache: SharedAstCache
  readonly getAst: (path: string, code: string) => TsSourceFile
  readonly onlyFiles?: ReadonlySet<string>
  readonly skipSmt?: boolean
  readonly skipProve?: boolean
  readonly seeds?: readonly number[]
  readonly checkMutations?: boolean
  readonly cache?: VcCache
  readonly signal?: AbortSignal
  readonly findings: ReceiptFinding[]
  readonly proved: ReceiptClaim[]
  readonly trustBoundary: TrustBoundaryItem[]
  readonly coveredRuleIds: Set<string>
}

/** Run JSDoc `@screenproof-*`, native `//@` TS-to-Dafny contracts, and zero-annotation auto-proofs. */
export const runFormalTsContractAndAutoPasses = async (input: FormalTsPassInput): Promise<void> => {
  const { project, codeFiles, astCache, getAst, onlyFiles, findings, proved, trustBoundary, coveredRuleIds } = input
  if (codeFiles.length === 0) return

  if (codeFiles.some((f) => hasJsdocContractCue(f.code))) {
    const jsdocReport = await verifyJsdocContracts(
      codeFiles.map((f) => ({ ...f, sourceFile: getAst(f.path, f.code) })),
      {
        rootDir: project.rootDir,
        astCache,
        skipSmt: input.skipSmt === true,
        ...(input.cache !== undefined ? { cache: input.cache } : {}),
        ...(input.signal !== undefined ? { signal: input.signal } : {}),
      }
    )
    for (const jf of jsdocReport.findings) {
      if (!shouldIncludeFile(stripLoc(jf.location), onlyFiles)) continue
      findings.push({
        severity: mapSeverity(jf.severity),
        code: jf.code,
        location: jf.location,
        message: jf.message,
        level: jf.level,
        ...(jf.counterexample !== undefined ? { counterexample: jf.counterexample } : {}),
      })
    }
    proved.push(...jsdocReport.proved)
    trustBoundary.push(...jsdocReport.trustBoundary)
  }

  if (input.skipProve !== true) {
    const contractFiles = codeFiles.filter((f) => shouldIncludeFile(f.path, onlyFiles) && hasContractDirective(f.code))
    if (contractFiles.length > 0) {
      const results = await verifyTsFilesWithBayleaf(
        contractFiles.map((f) => ({ filePath: f.path, code: f.code })),
        {
          astCache,
          skipVacuityCheck: false,
          ...(input.seeds !== undefined ? { seeds: input.seeds } : {}),
          ...(input.cache !== undefined ? { cache: input.cache } : {}),
          ...(input.signal !== undefined ? { signal: input.signal } : {}),
        }
      )
      for (const res of results) {
        if (input.checkMutations === true && res.status === "verified" && res.verifiedCount > 0) {
          const cf = contractFiles.find((f) => f.path === res.filePath)
          if (cf !== undefined) {
            const mut = await checkContractMutations(cf.code, {
              filePath: cf.path,
              ...(input.cache !== undefined ? { cache: input.cache } : {}),
              ...(input.signal !== undefined ? { signal: input.signal } : {}),
            })
            if (mut.survived > 0) {
              findings.push({
                severity: "warning",
                code: "ts/contract-violation",
                location: `${cf.path}:1`,
                message: `Mutation check survived ${mut.survived}/${mut.totalMutants} mutant(s); strengthen contracts.`,
                level: "smt-proved",
              })
            }
          }
        }
        for (const f of res.findings) {
          findings.push({
            severity: f.severity === "error" ? "error" : "warning",
            code: f.ruleId,
            location: `${f.filePath}:${f.line}`,
            column: f.column,
            message: f.message,
            level: f.ruleId === "ts/contract-violation" ? "smt-proved" : "static-ir-proved",
          })
          coveredRuleIds.add(f.ruleId)
        }
        if (res.status === "verified" && res.verifiedCount > 0) {
          coveredRuleIds.add("ts/contract-violation")
          proved.push({
            subject: res.filePath,
            property: "Native //@ contract verification",
            level: "smt-proved",
            detail: `Verified ${res.verifiedCount} member(s) via Bayleaf.`,
          })
        }
        for (const tb of res.trustBoundary) {
          trustBoundary.push({ surface: `${res.filePath}:${tb.name}`, reason: tb.reason, mitigation: "Verify external calls separately." })
        }
      }
    }
  }

  const autoRes = await runAutoProofs(codeFiles, {
    astCache,
    skipSmt: input.skipSmt === true,
    ...(onlyFiles !== undefined ? { onlyFiles } : {}),
    ...(input.cache !== undefined ? { cache: input.cache } : {}),
    ...(input.signal !== undefined ? { signal: input.signal } : {}),
  })
  findings.push(...autoRes.findings)
  proved.push(...autoRes.proved)
  trustBoundary.push(...autoRes.trustBoundary)
  for (const id of autoRes.coveredRuleIds) coveredRuleIds.add(id)
}
