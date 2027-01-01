// Type contracts for modular Screenproof framework plugins.
import type { ExtractedRouteMeta } from "../extract/routes"
import type { FrameworkRuleSpec, ProjectMode, ProjectSnapshot } from "../kernel/types"
import type { PluginAstFile } from "../plugins/ast"
import type { ReceiptClaim, ReceiptFinding, TrustBoundaryItem } from "../receipt"
import type { SharedAstCache } from "../verify/ast-utils"
import type { BayleafBackend } from "../verify/bayleaf"
import type { VcCache } from "../verify/cache"

export type { FrameworkRuleSpec }

export interface FrameworkKernelSpec {
  readonly id: string
  readonly moduleName: string
  /** Optional absolute or package-root-relative path to the `.dfy` kernel file. */
  readonly specPath?: string
}

export interface FrameworkSourceFile {
  readonly path: string
  readonly code: string
  readonly sourceFile?: import("../lang/ts").SourceFile
}

export interface FrameworkVerifyContext {
  readonly project?: ProjectSnapshot
  readonly codeFiles: readonly FrameworkSourceFile[]
  readonly tsxFiles: readonly FrameworkSourceFile[]
  readonly allProjectPaths: readonly string[]
  readonly extractedRoutes?: readonly ExtractedRouteMeta[]
  readonly enabledRuleIds?: ReadonlySet<string>
  readonly onlyFiles?: ReadonlySet<string>
  readonly skipProve?: boolean
  readonly maxStates?: number
  readonly maxZones?: number
  readonly skipSmt?: boolean
  readonly timeoutMs?: number
  readonly cache?: VcCache
  readonly astCache?: SharedAstCache
  /** Parse a framework source file (or project path) into a cached TypeScript AST with ergonomic query helpers. */
  readonly parseAst?: (file: string | FrameworkSourceFile) => Promise<PluginAstFile | undefined>
  readonly signal?: AbortSignal
  readonly bayleafBackend?: BayleafBackend
  readonly mode?: ProjectMode
  readonly options?: Readonly<Record<string, unknown>>
}

/** Internal extension carrying parallel worker shard hints not exposed in the public SDK. */
export interface InternalFrameworkVerifyContext extends FrameworkVerifyContext {
  readonly reactTreeGroup?: "a" | "b"
}

export interface FrameworkVerifyOutput {
  readonly findings: readonly ReceiptFinding[]
  readonly proved: readonly ReceiptClaim[]
  readonly coveredRuleIds: ReadonlySet<string>
  readonly trustBoundary: readonly TrustBoundaryItem[]
}

export interface FrameworkVerifyPartialOutput {
  readonly findings: readonly ReceiptFinding[]
  readonly proved: readonly ReceiptClaim[]
  readonly coveredRuleIds?: ReadonlySet<string>
  readonly trustBoundary?: readonly TrustBoundaryItem[]
}

export type FrameworkPhase = "deep" | "extract"

export interface FrameworkPlugin {
  readonly apiVersion: 1
  readonly version?: string
  readonly extensions?: readonly string[]
  readonly id: string
  readonly displayName: string
  readonly phase: FrameworkPhase
  readonly packages: readonly string[]
  readonly kernels: readonly FrameworkKernelSpec[]
  readonly rules: readonly FrameworkRuleSpec[]
  /** Fast predicate checking whether a project has cues relevant to this framework. */
  readonly cue: (ctx: FrameworkVerifyContext) => boolean | Promise<boolean>
  readonly verify: (ctx: FrameworkVerifyContext) => Promise<FrameworkVerifyOutput>
}

/** Author-friendly plugin shape allowing `apiVersion`, `coveredRuleIds`, and `trustBoundary` to default. */
export interface FrameworkPluginInput extends Omit<FrameworkPlugin, "verify" | "apiVersion"> {
  readonly apiVersion?: 1
  readonly verify: (ctx: FrameworkVerifyContext) => Promise<FrameworkVerifyPartialOutput>
}
