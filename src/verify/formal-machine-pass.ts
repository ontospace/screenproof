// Auto-discovered Bayleaf UI machine and bidirectional storage lens verification passes.
import type { ReceiptClaim, ReceiptFinding, TrustBoundaryItem } from "../receipt"
import type { VcCache } from "./cache"
import { proveUiMachineSource } from "./core"
import { isLensMigrationSource } from "./formal-cues"
import { isUiMachineSource } from "./harness"
import { verifyStorageLensMigration } from "./lens/index"
import { PoolAbortedError, runPool } from "./pool"

export interface FormalMachinePassContext {
  readonly codeFiles: readonly { readonly path: string; readonly code: string }[]
  readonly enabledRuleIds: ReadonlySet<string>
  readonly shouldIncludeFile: (rel: string) => boolean
  readonly mapSeverity: (sev: "error" | "warn" | "warning" | "info" | "inconclusive" | undefined) => "error" | "warning" | "inconclusive"
  readonly skipProve: boolean
  readonly timeoutMs?: number
  readonly cache?: VcCache
  readonly signal?: AbortSignal
  readonly findings: ReceiptFinding[]
  readonly proved: ReceiptClaim[]
  readonly trustBoundary: TrustBoundaryItem[]
  readonly coveredRuleIds: Set<string>
}

/** Run auto-discovered Bayleaf UI machine proofs and bidirectional storage lens checks. */
export const runFormalMachineAndLensPasses = async (ctx: FormalMachinePassContext): Promise<void> => {
  const { codeFiles, enabledRuleIds, shouldIncludeFile, mapSeverity, skipProve, timeoutMs, cache, signal, findings, proved, trustBoundary, coveredRuleIds } = ctx
  const machineCandidates = skipProve ? [] : codeFiles.filter((f) => shouldIncludeFile(f.path) && isUiMachineSource(f.code))
  if (machineCandidates.length > 0) {
    let results: readonly { readonly path: string; readonly res: Awaited<ReturnType<typeof proveUiMachineSource>> }[] = []
    try {
      results = await runPool(
        machineCandidates,
        async (f, _i, sig) => ({
          path: f.path,
          res: await proveUiMachineSource(f.code, {
            fileName: f.path,
            ...(timeoutMs !== undefined ? { timeoutMs } : {}),
            ...(cache !== undefined ? { cache } : {}),
            signal: sig,
          }),
        }),
        ...(signal !== undefined ? [{ signal }] : [{}])
      )
    } catch (err) {
      if (err instanceof PoolAbortedError || signal?.aborted) {
        trustBoundary.push({ surface: "machine:pool", reason: "Proof pool aborted before completion.", mitigation: "Re-run without cancellation or raise --max-duration." })
      } else {
        throw err
      }
    }
    for (const { path, res } of results) {
      if (res.ok && res.level === "smt-proved" && res.receipt !== undefined) {
        proved.push({
          subject: path,
          property: "UI machine invariant preservation",
          level: "smt-proved",
          detail: `Auto-discovered and proved (${res.backendUsed ?? "auto"}).`,
        })
      } else if (res.status === "refuted" || res.status === "vacuous") {
        const cleanMsg = res.reason ?? `Proof ${res.status}.`
        findings.push({
          severity: "error",
          code: "prove/refuted",
          location: path,
          message: cleanMsg,
          level: res.level,
          ...(res.counterexample !== undefined ? { counterexample: res.counterexample } : {}),
        })
      } else {
        const reason = res.reason ?? res.status
        findings.push({
          severity: "inconclusive",
          code: "prove/inconclusive",
          location: path,
          message: `UI machine proof unavailable or inconclusive: ${reason}`,
          level: "unverified",
        })
        trustBoundary.push({
          surface: `machine:${path}`,
          reason,
          mitigation: "Keep machine in HIR subset, let bundled @ontoapp/bayleaf auto-download its native addon, set BAYLEAF_MODE=wasm, or set optional Z3_PATH / BAYLEAF_PATH.",
        })
      }
    }
  }

  if (enabledRuleIds.has("core/storage-lenses")) {
    const lensFiles = codeFiles.filter((f) => shouldIncludeFile(f.path) && isLensMigrationSource(f.code))
    for (const f of lensFiles) {
      const report = await verifyStorageLensMigration({ name: f.path, storageKind: "localStorage", source: f.code, ...(timeoutMs !== undefined ? { timeoutMs } : {}) })
      coveredRuleIds.add("core/storage-lenses")
      for (const lf of report.findings) {
        findings.push({ severity: mapSeverity(lf.severity), code: "core/storage-lenses", location: f.path, message: lf.message, level: report.proofLevel })
      }
      if (report.ok && report.findings.length === 0) {
        proved.push({
          subject: `core/storage-lenses:${f.path}`,
          property: "Bidirectional migration round-trip",
          level: report.proofLevel,
          detail: `Verified via ${report.backendUsed}.`,
        })
      }
    }
  }
}
