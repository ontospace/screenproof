// Orchestrates JSDoc consumer contracts, native //@ ts-dafny verification, and zero-annotation auto-proofs.
import { mapAsync } from "../lang/ts/async"
import { existsSync, readFileSync } from "node:fs"
import { resolve } from "node:path"
import type { ProjectSnapshot } from "../kernel/types"
import type { ReceiptClaim, ReceiptFinding, TrustBoundaryItem } from "../receipt"
import type { SharedAstCache, TsSourceFile } from "./ast-utils"
import { AUTO_PROOF_RULE_IDS, runAutoProofs } from "./auto-proof/index"
import type { VcCache } from "./cache"
import { hasJsdocContractCue, verifyJsdocContracts } from "./jsdoc-contracts"
import { hasContractDirective } from "./ts-dafny/contracts"
import { checkContractMutations, verifyTsFilesWithBayleaf } from "./ts-dafny/index"
import { scrubDafnyTempPaths } from "./ts-dafny/verify-helpers"

import { mapSeverity, shouldIncludeFile, stripLoc } from "../kernel/location"
export { mapSeverity, shouldIncludeFile, stripLoc } from "../kernel/location"

export interface FormalTsPassInput {
  readonly project: ProjectSnapshot
  readonly codeFiles: readonly { readonly path: string; readonly code: string }[]
  readonly astCache: SharedAstCache
  readonly getAst: (path: string, code: string) => Promise<TsSourceFile>
  readonly onlyFiles?: ReadonlySet<string>
  readonly enabledRuleIds?: ReadonlySet<string>
  readonly skipSmt?: boolean
  readonly skipProve?: boolean
  readonly timeoutMs?: number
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
  const { project, codeFiles, astCache, getAst, onlyFiles, enabledRuleIds, findings, proved, trustBoundary, coveredRuleIds } = input
  if (codeFiles.length === 0) return
  const jsdocEnabled = enabledRuleIds === undefined || [...enabledRuleIds].some((id) => id.startsWith("core/jsdoc-"))
  const nativeContractsEnabled = enabledRuleIds === undefined || [...enabledRuleIds].some((id) => id.startsWith("ts/contract-") || id === "ts/trust-boundary")

  if (jsdocEnabled && codeFiles.some((f) => hasJsdocContractCue(f.code))) {
    const jsdocReport = await verifyJsdocContracts(await mapAsync(codeFiles, async (f) => ({ ...f, sourceFile: await getAst(f.path, f.code) })), {
      rootDir: project.rootDir,
      astCache,
      skipSmt: input.skipSmt === true,
      ...(input.timeoutMs !== undefined ? { timeoutMs: input.timeoutMs } : {}),
      ...(input.cache !== undefined ? { cache: input.cache } : {}),
      ...(input.signal !== undefined ? { signal: input.signal } : {}),
    })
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
    for (const id of jsdocReport.coveredRuleIds) coveredRuleIds.add(id)
  }

  if (nativeContractsEnabled && input.skipProve !== true) {
    const contractFiles = codeFiles.filter((f) => shouldIncludeFile(f.path, onlyFiles) && hasContractDirective(f.code))
    if (contractFiles.length > 0) {
      const fileMap = new Map(codeFiles.map((f) => [f.path, f.code]))
      const readFile = (p: string): string | undefined => {
        const abs = existsSync(p) ? p : resolve(project.rootDir, p)
        return existsSync(abs) ? readFileSync(abs, "utf8") : undefined
      }
      const results = await verifyTsFilesWithBayleaf(
        contractFiles.map((f) => ({ filePath: f.path, code: f.code })),
        {
          astCache,
          files: fileMap,
          readFile,
          resolveImports: true,
          skipVacuityCheck: false,
          ...(input.timeoutMs !== undefined ? { timeoutMs: input.timeoutMs } : {}),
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
              astCache,
              files: fileMap,
              readFile,
              resolveImports: true,
              skipOriginalCheck: true,
              ...(input.timeoutMs !== undefined ? { timeoutMs: input.timeoutMs } : {}),
              ...(input.cache !== undefined ? { cache: input.cache } : {}),
              ...(input.signal !== undefined ? { signal: input.signal } : {}),
            })
            if (mut.totalMutants === 0) {
              findings.push({
                severity: "warning",
                code: "ts/contract-violation",
                location: `${cf.path}:1`,
                message: "Mutation check generated 0 mutants for verified contract(s); review operator coverage.",
                level: "static-ir-proved",
              })
            } else if (mut.survived > 0) {
              const firstLine = mut.details.find((d) => d.outcome === "survived")?.mutant.line ?? 1
              findings.push({
                severity: "warning",
                code: "ts/contract-violation",
                location: `${cf.path}:${firstLine}`,
                message: `Mutation check survived ${mut.survived}/${mut.totalMutants} mutant(s); strengthen contracts.`,
                level: "smt-proved",
              })
            }
          }
        }
        const seenInconclusiveFns = new Set<string>()
        for (const f of res.findings) {
          const isInconclusive = f.severity === "inconclusive" || f.ruleId === "ts/contract-error"
          if (isInconclusive && f.severity !== "error") {
            const fnKey = `${f.filePath}:${f.functionName ?? f.line}`
            if (seenInconclusiveFns.has(fnKey)) continue
            seenInconclusiveFns.add(fnKey)
            findings.push({
              severity: "inconclusive",
              code: f.ruleId,
              location: `${f.filePath}:${f.line}`,
              column: f.column,
              message: scrubDafnyTempPaths(f.message),
            })
            coveredRuleIds.add(f.ruleId)
            continue
          }
          findings.push({
            severity: f.severity === "error" ? "error" : "warning",
            code: f.ruleId,
            location: `${f.filePath}:${f.line}`,
            column: f.column,
            message: scrubDafnyTempPaths(f.message),
            ...(f.ruleId === "ts/contract-violation" && f.level !== undefined ? { level: f.level } : {}),
            ...(f.counterexample !== undefined ? { counterexample: f.counterexample } : {}),
          })
          coveredRuleIds.add(f.ruleId)
        }
        if ((res.status === "unknown" || res.status === "timeout" || res.status === "unavailable") && res.findings.length === 0) {
          findings.push({
            severity: "inconclusive",
            code: "ts/contract-error",
            location: res.filePath,
            message: scrubDafnyTempPaths(res.reason ?? `Contract verification ended with status: ${res.status}.`),
          })
          coveredRuleIds.add("ts/contract-error")
        }
        if (res.status === "verified" && res.verifiedCount > 0) {
          coveredRuleIds.add("ts/contract-violation")
          proved.push({
            subject: res.filePath,
            ruleId: "ts/contract-violation",
            property: "Native //@ contract verification",
            level: "smt-proved",
            detail: res.receipt?.engine === "smt" ? "Verified via Z3 QF_FP." : `Verified ${res.verifiedCount} member(s) via the verifier.`,
          })
        }
        for (const tb of res.trustBoundary) {
          trustBoundary.push({ surface: `${res.filePath}:${tb.name}`, reason: tb.reason, mitigation: "Verify external calls separately." })
        }
      }
    }
  }

  if (enabledRuleIds !== undefined && AUTO_PROOF_RULE_IDS.every((id) => !enabledRuleIds.has(id))) return
  const autoRes = await runAutoProofs(codeFiles, {
    project,
    astCache,
    ...(enabledRuleIds !== undefined ? { enabledRuleIds } : {}),
    skipSmt: input.skipSmt === true,
    ...(input.timeoutMs !== undefined ? { smtTimeoutMs: input.timeoutMs } : {}),
    ...(onlyFiles !== undefined ? { onlyFiles } : {}),
    ...(input.cache !== undefined ? { cache: input.cache } : {}),
    ...(input.signal !== undefined ? { signal: input.signal } : {}),
  })
  findings.push(...autoRes.findings)
  proved.push(...autoRes.proved)
  trustBoundary.push(...autoRes.trustBoundary)
  for (const id of autoRes.coveredRuleIds) coveredRuleIds.add(id)
}
