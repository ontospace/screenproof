// Type contracts for modular Screenproof framework plugins.
import type { ExtractedRouteMeta } from "../extract/routes"
import type { ListFiles, ReadSource } from "../kernel/project-sources"
import type { FrameworkRuleSpec, ProjectMode, ProjectSnapshot } from "../kernel/types"
import type { LanguageId } from "../lang/registry"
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
  readonly imports?: ReadonlyMap<string, string>
}

export interface FrameworkVerifyContext {
  readonly project?: ProjectSnapshot
  readonly codeFiles: readonly FrameworkSourceFile[]
  readonly tsxFiles: readonly FrameworkSourceFile[]
  /** Non-target sibling workspace source files resolved via imports (type/symbol lookup only; never verified as targets). */
  readonly externalWorkspaceFiles?: readonly FrameworkSourceFile[]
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
  /** Parse a project file with the parser of its language. Always set for plugins from `defineFrameworkPlugin`. */
  readonly source?: ReadSource
  /** List project files by language. Always set for plugins from `defineFrameworkPlugin`. */
  readonly files?: ListFiles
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
  /** Default `languages` for the rules of this plugin. `verify` runs once when the project has a file in at least one of them. */
  readonly languages?: readonly LanguageId[]
  /** More file extensions for the project scan, such as ".graphql". The extensions of `languages` are always included. */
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

/** The context that `defineFrameworkPlugin` gives to `cue` and `verify`. */
export type FrameworkAuthorContext = FrameworkVerifyContext & Required<Pick<FrameworkVerifyContext, "source" | "files">>

/** Author-friendly plugin shape allowing `apiVersion`, `coveredRuleIds`, and `trustBoundary` to default. */
export interface FrameworkPluginInput extends Omit<FrameworkPlugin, "verify" | "cue" | "apiVersion"> {
  readonly apiVersion?: 1
  readonly cue: (ctx: FrameworkAuthorContext) => boolean | Promise<boolean>
  readonly verify: (ctx: FrameworkAuthorContext) => Promise<FrameworkVerifyPartialOutput>
}
