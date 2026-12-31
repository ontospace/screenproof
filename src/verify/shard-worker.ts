// lemmascript-exempt(io-adapter): Worker thread entrypoint executing sharded per-file Screenproof checks or dedicated deep suites.
import { readFileSync, statSync } from "node:fs"
import { resolve } from "node:path"
import { parentPort, workerData } from "node:worker_threads"
import type { ProjectSnapshot } from "../kernel/types"
import type { ReceiptClaim, ReceiptFinding, TrustBoundaryItem } from "../receipt"
import { createVcCache } from "./cache"
import { runDeepAudit } from "./deep-audit"
import { runFormalVerifiers } from "./formal-verifiers"
import { auditJsxDirectory } from "./jsx-audit"
import { shutdownSmtPool } from "./smt"

export interface ShardWorkerInput {
  readonly kind: "shard" | "deep-react" | "deep-security"
  readonly rootDir: string
  readonly files: readonly string[]
  readonly features: {
    readonly hasReact: boolean
    readonly hasExpo: boolean
    readonly hasEffect: boolean
    readonly hasExact: boolean
    readonly hasLintPreset: boolean
    readonly hasI18nCatalog?: boolean
    readonly hasSsr?: boolean
    readonly hasAiBoundary?: boolean
  }
  readonly enabledRuleIds: readonly string[]
  readonly deepEnabledRuleIds: readonly string[]
  readonly skipSmt: boolean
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
  readonly error?: string
}

const makeSnapshot = (input: ShardWorkerInput): ProjectSnapshot => {
  const maxBytes = input.maxFileBytes ?? 2 * 1024 * 1024
  const fileCache = new Map<string, string | undefined>()
  return {
    rootDir: input.rootDir,
    files: input.files,
    hasReact: input.features.hasReact,
    hasEffect: input.features.hasEffect,
    hasExpo: input.features.hasExpo,
    hasExact: input.features.hasExact,
    hasLintPreset: input.features.hasLintPreset,
    ...(input.features.hasI18nCatalog !== undefined ? { hasI18nCatalog: input.features.hasI18nCatalog } : {}),
    ...(input.features.hasSsr !== undefined ? { hasSsr: input.features.hasSsr } : {}),
    ...(input.features.hasAiBoundary !== undefined ? { hasAiBoundary: input.features.hasAiBoundary } : {}),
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

const runJob = async (input: ShardWorkerInput): Promise<ShardWorkerOutput> => {
  const project = makeSnapshot(input)
  const astCache = new Map<string, import("typescript").SourceFile>()
  const vcCache = input.cacheDir !== undefined ? createVcCache({ diskDir: input.cacheDir }) : undefined
  const onlyFiles = input.onlyFiles !== undefined ? new Set(input.onlyFiles) : undefined

  try {
    if (input.kind === "deep-react" || input.kind === "deep-security") {
      const rep = await runDeepAudit({
        project,
        skipSmt: false,
        astCache,
        enabledRuleIds: new Set([input.kind]),
        ...(vcCache !== undefined ? { cache: vcCache } : {}),
        ...(input.timeoutMs !== undefined ? { timeoutMs: input.timeoutMs } : {}),
        ...(onlyFiles !== undefined ? { onlyFiles } : {}),
      })
      return {
        kind: input.kind,
        findings: rep.findings,
        proved: rep.proved,
        trustBoundary: rep.trustBoundary,
        coveredRuleIds: [...rep.coveredRuleIds],
        jsxFilesScanned: 0,
        jsxOk: true,
      }
    }

    const enabledRuleIds = new Set(input.enabledRuleIds)
    const deepEnabledRuleIds = new Set(input.deepEnabledRuleIds)
    const [jsxRep, formalRep, deepRep] = await Promise.all([
      auditJsxDirectory(input.rootDir, {
        files: input.files,
        readFile: project.readFile,
        astCache,
      }),
      runFormalVerifiers({
        project,
        enabledRuleIds,
        ...(vcCache !== undefined ? { cache: vcCache } : {}),
        skipSmt: input.skipSmt,
        astCache,
        passMode: "per-file",
        ...(onlyFiles !== undefined ? { onlyFiles } : {}),
      }),
      input.skipSmt || deepEnabledRuleIds.size === 0
        ? Promise.resolve({ findings: [] as ReceiptFinding[], proved: [] as ReceiptClaim[], trustBoundary: [] as TrustBoundaryItem[], coveredRuleIds: new Set<string>() })
        : runDeepAudit({
            project,
            skipSmt: false,
            astCache,
            enabledRuleIds: deepEnabledRuleIds,
            ...(vcCache !== undefined ? { cache: vcCache } : {}),
            ...(input.timeoutMs !== undefined ? { timeoutMs: input.timeoutMs } : {}),
            ...(onlyFiles !== undefined ? { onlyFiles } : {}),
          }),
    ])

    const jsxIssues = onlyFiles !== undefined ? jsxRep.issues.filter((issue) => onlyFiles.has(issue.file.replaceAll("\\", "/"))) : jsxRep.issues
    const jsxFindings: ReceiptFinding[] = jsxIssues.map((issue) => ({
      severity: issue.severity,
      code: issue.code,
      location: issue.line !== undefined ? `${issue.file}:${issue.line}` : issue.file,
      message: issue.message,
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
        kind: input.kind,
        findings: [],
        proved: [],
        trustBoundary: [],
        coveredRuleIds: [],
        jsxFilesScanned: 0,
        jsxOk: true,
        error: err instanceof Error ? err.message : String(err),
      } satisfies ShardWorkerOutput)
    }
  )
}
