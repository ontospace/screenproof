// Shared UI machine fuzz runner and regex-gated auto-discovery for check and fuzz commands.
import { join } from "node:path"
import { pathToFileURL } from "node:url"
import type { ProjectSnapshot } from "../kernel/types"
import type { UiMachineModule } from "../machine"
import type { ReceiptClaim, ReceiptFinding, TrustBoundaryItem } from "../receipt"
import { fuzzUiMachine, type MessageGenerator } from "../testing/index"
import { isScriptFile } from "../verify/script-files"

const EXPORT_INIT_RE = /\bexport\s+(?:const|let|var|function|async\s+function)\s+init\b|\bexport\s*\{[^}]*\binit\b[^}]*\}/
const EXPORT_UPDATE_RE = /\bexport\s+(?:const|let|var|function|async\s+function)\s+update\b|\bexport\s*\{[^}]*\bupdate\b[^}]*\}/
const EXPORT_GEN_RE =
  /\bexport\s+(?:const|let|var|function)\s+(?:messageGenerators|generateMessage|sampleMessages)\b|\bexport\s*\{[^}]*\b(?:messageGenerators|generateMessage|sampleMessages)\b[^}]*\}/

interface FuzzableModule extends UiMachineModule<unknown, unknown, unknown> {
  readonly generateMessage?: MessageGenerator<unknown>
  readonly messageGenerators?: readonly MessageGenerator<unknown>[]
  readonly sampleMessages?: readonly unknown[]
}

/** Options controlling a single UI machine fuzz execution. */
export interface FuzzMachineOptions {
  readonly runs: number
  readonly seed: number
  readonly twice: boolean
}

/** Result of fuzzing a single UI machine module file. */
export type FuzzFileResult =
  | { readonly ok: true; readonly findings: readonly ReceiptFinding[]; readonly proved: readonly ReceiptClaim[] }
  | { readonly ok: false; readonly kind: "usage" | "runtime"; readonly error: string }

/** Result of auto-discovering and fuzzing UI machine modules across a project snapshot. */
export interface AutoFuzzAuditResult {
  readonly findings: readonly ReceiptFinding[]
  readonly proved: readonly ReceiptClaim[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
}

const hasGenCue = (source: string): boolean => source.includes("messageGenerators") || source.includes("generateMessage") || source.includes("sampleMessages")

const hasFuzzCues = (source: string): boolean => source.includes("export") && source.includes("init") && source.includes("update") && hasGenCue(source)

/** Fast regex gate checking whether source text exports `init`, `update`, and a message generator source. */
export const isFuzzableMachineSource = (source: string): boolean =>
  hasFuzzCues(source) && EXPORT_INIT_RE.test(source) && EXPORT_UPDATE_RE.test(source) && EXPORT_GEN_RE.test(source)

const extractGenerators = (mod: Partial<FuzzableModule>): readonly MessageGenerator<unknown>[] | undefined => {
  if (Array.isArray(mod.messageGenerators) && mod.messageGenerators.length > 0 && mod.messageGenerators.every((g) => typeof g === "function")) {
    return mod.messageGenerators
  }
  if (typeof mod.generateMessage === "function") return [mod.generateMessage]
  const samples = mod.sampleMessages
  if (Array.isArray(samples) && samples.length > 0) return [(nextInt) => samples[nextInt(samples.length)]]
  return undefined
}

/** Dynamically import and fuzz a single UI machine module file with explicit validation. */
export const fuzzMachineFile = async (absPath: string, displayPath: string, opts: FuzzMachineOptions): Promise<FuzzFileResult> => {
  let mod: Partial<FuzzableModule>
  try {
    mod = (await import(pathToFileURL(absPath).href)) as Partial<FuzzableModule>
  } catch (err: unknown) {
    return { ok: false, kind: "usage", error: `Failed to import ${displayPath}: ${err instanceof Error ? err.message : String(err)}` }
  }
  if (typeof mod.init !== "function" || typeof mod.update !== "function") {
    return { ok: false, kind: "usage", error: `Module ${displayPath} must export init() and update(state, msg).` }
  }
  const generators = extractGenerators(mod)
  if (generators === undefined) {
    return { ok: false, kind: "usage", error: `Module ${displayPath} must export messageGenerators[], generateMessage(nextInt), or non-empty sampleMessages[].` }
  }
  let report
  try {
    report = fuzzUiMachine(mod as UiMachineModule<unknown, unknown, unknown>, generators, {
      runs: opts.runs,
      seed: opts.seed,
      twice: opts.twice,
    })
  } catch (err: unknown) {
    return { ok: false, kind: "runtime", error: `Fuzzing ${displayPath} threw: ${err instanceof Error ? err.message : String(err)}` }
  }
  const findings: ReceiptFinding[] = report.ok
    ? []
    : [
        {
          severity: "error",
          code: "fuzz/invariant-violation",
          location: displayPath,
          message: report.failure?.reason ?? "Invariant violated during fuzzing.",
          level: "property-checked",
          ...(report.failure?.state !== undefined ? { counterexample: JSON.stringify(report.failure.state) } : {}),
          ...(report.replayToken !== undefined ? { replayToken: report.replayToken } : {}),
        },
      ]
  const proved: ReceiptClaim[] = report.ok
    ? [{ subject: displayPath, property: "Seeded invariant fuzzing", level: "property-checked", detail: `${report.runs} runs, seed=${report.seed}, steps=${report.steps}.` }]
    : []
  return { ok: true, findings, proved }
}

/** Auto-discover regex-gated fuzzable UI machines in `project` and fuzz them safely. */
export const runAutoFuzzAudit = async (opts: {
  readonly project: ProjectSnapshot
  readonly runs: number
  readonly seed: number
  readonly twice: boolean
  readonly onlyFiles?: ReadonlySet<string>
  readonly signal?: AbortSignal
}): Promise<AutoFuzzAuditResult> => {
  const findings: ReceiptFinding[] = []
  const proved: ReceiptClaim[] = []
  const trustBoundary: TrustBoundaryItem[] = []
  for (const rel of opts.project.files) {
    if (opts.signal?.aborted) break
    if (!isScriptFile(rel)) continue
    if (opts.onlyFiles !== undefined && !opts.onlyFiles.has(rel)) continue
    const source = opts.project.readFile(rel)
    if (source === undefined || !isFuzzableMachineSource(source)) continue
    const abs = join(opts.project.rootDir, rel)
    const res = await fuzzMachineFile(abs, rel, { runs: opts.runs, seed: opts.seed, twice: opts.twice })
    if (!res.ok) {
      trustBoundary.push({
        surface: `fuzz:${rel}`,
        reason: res.error,
        mitigation: `Run \`screenproof fuzz ${rel}\` directly to inspect module loading or generator errors.`,
      })
      continue
    }
    findings.push(...res.findings)
    proved.push(...res.proved)
  }
  return { findings, proved, trustBoundary }
}
