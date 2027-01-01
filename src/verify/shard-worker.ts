// Worker thread entrypoint executing sharded per-file Screenproof checks or dedicated deep, extract, and fuzz suites.
import { readFileSync, statSync } from "node:fs"
import { resolve } from "node:path"
import { parentPort, workerData } from "node:worker_threads"
import { runAutoFuzzAudit } from "../bin/fuzz-probe"
import type { ProjectCapabilities, ProjectMode, ProjectSnapshot } from "../kernel/types"
import type { ReceiptClaim, ReceiptFinding, TrustBoundaryItem } from "../receipt"
import { runAutoExtractAudit } from "./auto-extract-audit"
import { createVcCache } from "./cache"
import { runDeepAudit } from "./deep-audit"
import { runFormalVerifiers } from "./formal-verifiers"
import { auditJsxDirectory } from "./jsx-audit"
import { shutdownSmtPool } from "./smt"

export interface WorkerExtractPayload {
  readonly findings: readonly ReceiptFinding[]
  readonly proved: readonly ReceiptClaim[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
  readonly coveredRuleIds: readonly string[]
}

export interface WorkerFuzzPayload {
  readonly findings: readonly ReceiptFinding[]
  readonly proved: readonly ReceiptClaim[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
}

export interface ShardWorkerInput {
  readonly kind: "shard" | "deep-react" | "deep-security" | "extract" | "fuzz"
  readonly rootDir: string
  readonly files: readonly string[]
  readonly features: {
    readonly frameworks: readonly string[]
    readonly capabilities: ProjectCapabilities
    readonly mode?: ProjectMode
  }
  readonly enabledRuleIds: readonly string[]
  readonly deepEnabledRuleIds: readonly string[]
  readonly skipSmt: boolean
  readonly skipFormal?: boolean
  readonly reactTreeGroup?: "a" | "b"
  readonly skipStatic?: boolean
  readonly skipProve?: boolean
  readonly runExtract?: boolean
  readonly runFuzz?: boolean
  readonly maxStates?: number
  readonly maxZones?: number
  readonly authFunctions?: readonly string[]
  readonly fuzzRuns?: number
  readonly fuzzSeed?: number
  readonly fuzzTwice?: boolean
  readonly onlyFiles?: readonly string[]
  readonly cacheDir?: string
  readonly timeoutMs?: number
  readonly maxFileBytes?: number
}

export interface ShardWorkerOutput {
  readonly kind: ShardWorkerInput["kind"]
  readonly findings: readonly ReceiptFinding[]
  readonly proved: readonly ReceiptClaim[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
  readonly coveredRuleIds: readonly string[]
  readonly jsxFilesScanned: number
  readonly jsxOk: boolean
  readonly extractResult?: WorkerExtractPayload
  readonly fuzzResult?: WorkerFuzzPayload
  readonly error?: string
}

const makeSnapshot = (input: ShardWorkerInput): ProjectSnapshot => {
  const maxBytes = input.maxFileBytes ?? 2 * 1024 * 1024
  const fileCache = new Map<string, string | undefined>()
  return {
    rootDir: input.rootDir,
    files: input.files,
    frameworks: input.features.frameworks,
    capabilities: input.features.capabilities,
    ...(input.features.mode !== undefined ? { mode: input.features.mode } : {}),
    readFile: (relPath) => {
      if (fileCache.has(relPath)) return fileCache.get(relPath)
      const abs = resolve(input.rootDir, relPath)
      let text: string | undefined
      try {
        const st = statSync(abs, { throwIfNoEntry: false })
        if (st && st.isFile() && st.size <= maxBytes) text = readFileSync(abs, "utf8")
      } catch {
        text = undefined
      }
      fileCache.set(relPath, text)
      return text
    },
  }
}

const EMPTY_AUDIT = { findings: [] as ReceiptFinding[], proved: [] as ReceiptClaim[], trustBoundary: [] as TrustBoundaryItem[], coveredRuleIds: new Set<string>() }
const EMPTY_JSX = {
  issues: [] as { severity: "error" | "warning"; code: string; file: string; line?: number; level?: "static-ir-proved"; message: string }[],
  filesScanned: 0,
  ok: true,
}

/** Omit optional object properties when their value is `undefined`. */
export const opt = <K extends string, V>(key: K, value: V | undefined): { readonly [P in K]?: V } => (value === undefined ? {} : ({ [key]: value } as { readonly [P in K]?: V }))

/** Build an empty `ShardWorkerOutput` skeleton for a given worker kind. */
export const emptyWorkerOutput = (kind: ShardWorkerInput["kind"]): ShardWorkerOutput => ({
  kind,
  findings: [],
  proved: [],
  trustBoundary: [],
  coveredRuleIds: [],
  jsxFilesScanned: 0,
  jsxOk: true,
})

const runWorkerExtract = async (
  project: ProjectSnapshot,
  input: ShardWorkerInput,
  astCache: Map<string, import("typescript").SourceFile>,
  vcCache: ReturnType<typeof createVcCache> | undefined,
  onlyFiles: ReadonlySet<string> | undefined
): Promise<WorkerExtractPayload> => {
  const rep = await runAutoExtractAudit({
    project,
    enabledRuleIds: new Set(input.enabledRuleIds),
    astCache,
    ...opt("cache", vcCache),
    ...opt("timeoutMs", input.timeoutMs),
    ...opt("maxStates", input.maxStates),
    ...opt("maxZones", input.maxZones),
    ...opt("authFunctions", input.authFunctions),
    ...opt("onlyFiles", onlyFiles),
  })
  return { findings: rep.findings, proved: rep.proved, trustBoundary: rep.trustBoundary, coveredRuleIds: [...rep.coveredRuleIds] }
}

const runWorkerFuzz = (project: ProjectSnapshot, input: ShardWorkerInput, onlyFiles: ReadonlySet<string> | undefined): Promise<WorkerFuzzPayload> =>
  runAutoFuzzAudit({
    project,
    runs: input.fuzzRuns ?? 200,
    seed: input.fuzzSeed ?? 1337,
    twice: input.fuzzTwice === true,
    ...opt("onlyFiles", onlyFiles),
  })

const runDeepDedicated = async (
  project: ProjectSnapshot,
  input: ShardWorkerInput,
  astCache: Map<string, import("typescript").SourceFile>,
  vcCache: ReturnType<typeof createVcCache> | undefined,
  onlyFiles: ReadonlySet<string> | undefined
): Promise<ShardWorkerOutput> => {
  const rep = await runDeepAudit({
    project,
    skipSmt: false,
    astCache,
    enabledRuleIds: new Set(input.deepEnabledRuleIds),
    ...opt("cache", vcCache),
    ...opt("timeoutMs", input.timeoutMs),
    ...opt("onlyFiles", onlyFiles),
    ...opt("reactTreeGroup", input.reactTreeGroup),
  })
  return {
    ...emptyWorkerOutput(input.kind),
    findings: rep.findings,
    proved: rep.proved,
    trustBoundary: rep.trustBoundary,
    coveredRuleIds: [...rep.coveredRuleIds],
  }
}

const runExtractDedicated = async (
  project: ProjectSnapshot,
  input: ShardWorkerInput,
  astCache: Map<string, import("typescript").SourceFile>,
  vcCache: ReturnType<typeof createVcCache> | undefined,
  onlyFiles: ReadonlySet<string> | undefined
): Promise<ShardWorkerOutput> => {
  const extractResult = await runWorkerExtract(project, input, astCache, vcCache, onlyFiles)
  const fuzzResult = input.runFuzz === true ? await runWorkerFuzz(project, input, onlyFiles) : undefined
  return { ...emptyWorkerOutput("extract"), extractResult, ...opt("fuzzResult", fuzzResult) }
}

const runFuzzDedicated = async (
  project: ProjectSnapshot,
  input: ShardWorkerInput,
  _astCache: Map<string, import("typescript").SourceFile>,
  _vcCache: ReturnType<typeof createVcCache> | undefined,
  onlyFiles: ReadonlySet<string> | undefined
): Promise<ShardWorkerOutput> => ({
  ...emptyWorkerOutput("fuzz"),
  fuzzResult: await runWorkerFuzz(project, input, onlyFiles),
})

const DEDICATED_HANDLERS: Partial<Record<ShardWorkerInput["kind"], typeof runDeepDedicated>> = {
  "deep-react": runDeepDedicated,
  "deep-security": runDeepDedicated,
  extract: runExtractDedicated,
  fuzz: runFuzzDedicated,
}

const runDedicatedJob = (
  project: ProjectSnapshot,
  input: ShardWorkerInput,
  astCache: Map<string, import("typescript").SourceFile>,
  vcCache: ReturnType<typeof createVcCache> | undefined,
  onlyFiles: ReadonlySet<string> | undefined
): Promise<ShardWorkerOutput | undefined> => {
  const handler = DEDICATED_HANDLERS[input.kind]
  return handler !== undefined ? handler(project, input, astCache, vcCache, onlyFiles) : Promise.resolve(undefined)
}

const runJob = async (input: ShardWorkerInput): Promise<ShardWorkerOutput> => {
  const project = makeSnapshot(input)
  const astCache = new Map<string, import("typescript").SourceFile>()
  const vcCache = input.cacheDir !== undefined ? createVcCache({ diskDir: input.cacheDir }) : undefined
  const onlyFiles = input.onlyFiles !== undefined ? new Set(input.onlyFiles) : undefined

  try {
    const dedicated = await runDedicatedJob(project, input, astCache, vcCache, onlyFiles)
    if (dedicated !== undefined) return dedicated

    const enabledRuleIds = new Set(input.enabledRuleIds)
    const deepEnabledRuleIds = new Set(input.deepEnabledRuleIds)
    const [jsxRep, formalRep, deepRep, extractResult, fuzzResult] = await Promise.all([
      input.skipStatic === true
        ? Promise.resolve(EMPTY_JSX)
        : auditJsxDirectory(input.rootDir, {
            files: input.files,
            readFile: project.readFile,
            astCache,
          }),
      input.skipFormal === true
        ? Promise.resolve(EMPTY_AUDIT)
        : runFormalVerifiers({
            project,
            enabledRuleIds,
            ...opt("cache", vcCache),
            ...opt("timeoutMs", input.timeoutMs),
            skipSmt: input.skipSmt,
            ...(input.skipProve === true ? { skipProve: true } : {}),
            astCache,
            passMode: "per-file",
            ...opt("onlyFiles", onlyFiles),
          }),
      input.skipSmt || deepEnabledRuleIds.size === 0
        ? Promise.resolve(EMPTY_AUDIT)
        : runDeepAudit({
            project,
            skipSmt: false,
            astCache,
            enabledRuleIds: deepEnabledRuleIds,
            ...opt("cache", vcCache),
            ...opt("timeoutMs", input.timeoutMs),
            ...opt("onlyFiles", onlyFiles),
          }),
      input.runExtract === true ? runWorkerExtract(project, input, astCache, vcCache, onlyFiles) : Promise.resolve(undefined),
      input.runFuzz === true ? runWorkerFuzz(project, input, onlyFiles) : Promise.resolve(undefined),
    ])

    const jsxIssues = onlyFiles !== undefined ? jsxRep.issues.filter((issue) => onlyFiles.has(issue.file.replaceAll("\\", "/"))) : jsxRep.issues
    const jsxFindings: ReceiptFinding[] = jsxIssues.map((issue) => ({
      severity: issue.severity,
      code: issue.code,
      location: issue.line !== undefined ? `${issue.file}:${issue.line}` : issue.file,
      message: issue.message,
      ...(issue.level !== undefined ? { level: issue.level } : {}),
    }))
    const covered = new Set<string>([...formalRep.coveredRuleIds, ...deepRep.coveredRuleIds])
    return {
      kind: "shard",
      findings: [...formalRep.findings, ...deepRep.findings, ...jsxFindings],
      proved: [...formalRep.proved, ...deepRep.proved],
      trustBoundary: [...formalRep.trustBoundary, ...deepRep.trustBoundary],
      coveredRuleIds: [...covered],
      jsxFilesScanned: jsxRep.filesScanned,
      jsxOk: jsxRep.ok,
      ...opt("extractResult", extractResult),
      ...opt("fuzzResult", fuzzResult),
    }
  } finally {
    shutdownSmtPool()
  }
}

const port = parentPort
if (port !== null) {
  const input = workerData as ShardWorkerInput
  void runJob(input).then(
    (result) => {
      port.postMessage(result)
    },
    (err: unknown) => {
      port.postMessage({
        ...emptyWorkerOutput(input.kind),
        error: err instanceof Error ? err.message : String(err),
      } satisfies ShardWorkerOutput)
    }
  )
}
