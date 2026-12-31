// lemmascript-exempt(io-adapter): Type contracts for modular Screenproof framework plugins.
import type { ExtractedRouteMeta } from "../extract/routes"
import type { ProjectSnapshot } from "../kernel/types"
import type { ProofLevel, ReceiptClaim, ReceiptFinding, TrustBoundaryItem } from "../receipt"
import type { SharedAstCache } from "../verify/ast-utils"
import type { BayleafBackend } from "../verify/bayleaf"
import type { VcCache } from "../verify/cache"

export interface FrameworkKernelSpec {
  readonly id: string
  readonly moduleName: string
  /** Optional absolute or package-root-relative path to the `.dfy` kernel file. */
  readonly specPath?: string
}

export type FrameworkCatalogRule = readonly [
  id: string,
  pack: string,
  category: "correctness" | "a11y" | "security" | "compliance" | "performance",
  severity: "error" | "warning" | "inconclusive",
  proofLevel: ProofLevel,
  needs: readonly ("ast" | "smt" | "bayleaf" | "chromium")[],
  title: string,
  remediation: string,
]

export interface FrameworkSourceFile {
  readonly path: string
  readonly code: string
  readonly sourceFile?: import("typescript").SourceFile
}

export interface FrameworkVerifyContext {
  readonly project?: ProjectSnapshot
  readonly codeFiles: readonly FrameworkSourceFile[]
  readonly tsxFiles: readonly FrameworkSourceFile[]
  readonly allProjectPaths: readonly string[]
  readonly extractedRoutes?: readonly ExtractedRouteMeta[]
  readonly enabledRuleIds?: ReadonlySet<string>
  readonly onlyFiles?: ReadonlySet<string>
  readonly skipSmt?: boolean
  readonly timeoutMs?: number
  readonly cache?: VcCache
  readonly astCache?: SharedAstCache
  readonly signal?: AbortSignal
  readonly bayleafBackend?: BayleafBackend
  readonly reactTreeGroup?: "a" | "b"
}

export interface FrameworkVerifyOutput {
  readonly findings: readonly ReceiptFinding[]
  readonly proved: readonly ReceiptClaim[]
  readonly coveredRuleIds: ReadonlySet<string>
  readonly trustBoundary: readonly TrustBoundaryItem[]
}

export type FrameworkPhase = "deep" | "extract"

export interface FrameworkPlugin {
  readonly id: string
  readonly displayName: string
  readonly phase: FrameworkPhase
  readonly packages: readonly string[]
  readonly kernels: readonly FrameworkKernelSpec[]
  readonly rules: readonly FrameworkCatalogRule[]
  /** Fast predicate checking whether a project has cues relevant to this framework. */
  readonly cue: (ctx: FrameworkVerifyContext) => boolean
  readonly verify: (ctx: FrameworkVerifyContext) => Promise<FrameworkVerifyOutput>
}
