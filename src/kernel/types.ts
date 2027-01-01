// Type definitions for Screenproof plugin, rule, config, preset, and RuleContext contracts.
import type { Analysis } from "./analysis"
import type { ProofOperations } from "./operations"
import type { LanguageId } from "../lang/registry"
import type { PluginAstFile } from "../plugins/ast"
import type { ListFiles, ReadSource } from "./project-sources"
import type { EngineReceipt, ProofLevel, TrustBoundaryItem } from "../receipt"

export type ProjectMode = "auto" | "app" | "library"
export type RuleCategory = "correctness" | "policy"
export type RuleSeverity = "off" | "warn" | "error"
export type PresetName = "recommended" | "strict" | "backend" | "frontend" | "contracts" | "a11yStrict" | "securityStrict" | "compliance" | "agentic" | "performance" | "all"
export type EngineNeed = "ast" | "hir" | "view-ir" | "smt" | "bayleaf" | "interval" | "model-checker" | "dfa" | "browser" | "native"

export type OptionSchemaType = "boolean" | "number" | "string" | "array" | "object"

export interface OptionPropertySchema {
  readonly type: OptionSchemaType
  readonly min?: number
  readonly max?: number
  readonly enum?: readonly (string | number | boolean)[]
  readonly required?: boolean
}

export interface OptionSchema {
  readonly type: "object"
  readonly properties?: Readonly<Record<string, OptionPropertySchema>>
  readonly additionalProperties?: boolean
}

export interface ProjectCapabilities {
  readonly ssr?: boolean
  readonly i18n?: boolean
  readonly aiBoundary?: boolean
  readonly lintPreset?: boolean
}

export interface ProjectSnapshot {
  readonly rootDir: string
  readonly files: readonly string[]
  readonly frameworks?: readonly string[]
  readonly capabilities?: ProjectCapabilities
  readonly mode?: ProjectMode
  readonly readFile: (relPath: string) => string | undefined
}

export interface RuleDiagnostic {
  readonly ruleId: string
  readonly severity: RuleSeverity | "inconclusive"
  readonly location: string
  readonly message: string
  readonly proofLevel: ProofLevel
  readonly receipt?: EngineReceipt
  readonly counterexample?: string
  readonly replayToken?: string
  readonly trustBoundary?: TrustBoundaryItem
  readonly fix?: {
    readonly description: string
    readonly safe: boolean
    readonly file: string
    readonly replacement: string
  }
}

export interface SmtCheckOptions {
  readonly logic?: string
  readonly timeoutMs?: number
  readonly seed?: number
  readonly solverVersionTag?: string
}

export interface EngineCheckResult {
  readonly status: "unsat" | "sat" | "verified" | "proved" | "unknown" | "timeout" | "unavailable"
  readonly model?: string
  readonly receipt?: EngineReceipt
  readonly reason?: string
}

export interface RuleContext {
  readonly ruleId: string
  readonly project: ProjectSnapshot
  readonly engines: {
    readonly smtTimeoutMs?: number
    readonly maxStates: number
    readonly maxZones: number
    readonly browserEngine: "auto" | "blood" | "chromium" | "off"
  }
  readonly check: ProofOperations
  readonly signal?: AbortSignal
  readonly ast: (relPath: string) => unknown
  /** Parse a project source file into a cached TypeScript AST with ergonomic query helpers. */
  readonly parseAst?: (relPath: string) => Promise<PluginAstFile | undefined>
  /**
   * Parse a project file with the parser of its language. Switch on `source.language` to narrow the result.
   * The runner reports each part that the parser could not read as inconclusive, and then the rule is not proved.
   */
  readonly source: ReadSource
  /** List project files by language. The default is the `languages` list of the rule, and then every project file. */
  readonly files: ListFiles
  readonly hir: (relPath: string) => unknown
  readonly viewIr: (relPath: string) => unknown
  readonly smt: {
    readonly check: (smt2: string, opts?: SmtCheckOptions) => Promise<EngineCheckResult>
  }
  readonly bayleaf: {
    readonly prove: (dfySource: string, opts?: { readonly timeoutMs?: number }) => Promise<EngineCheckResult>
  }
  /** @deprecated An observation alone cannot certify a result. Use ctx.check for checked obligations. */
  readonly interval: {
    readonly verify: (label: string, ok: boolean, assertionCount: number) => EngineReceipt
  }
  /** @deprecated An observation alone cannot certify a result. Use ctx.check for checked obligations. */
  readonly modelChecker: {
    readonly record: (label: string, assertionCount: number, status?: "verified" | "refuted" | "inconclusive") => EngineReceipt
  }
  /** @deprecated An observation alone cannot certify a result. Use ctx.check for checked obligations. */
  readonly dfa: {
    readonly record: (label: string, assertionCount: number) => EngineReceipt
  }
  /** Memoize per-run rule computations (e.g. parsed JSON or AST analyses shared across rules in a pack). */
  readonly memo?: <T>(key: string, compute: () => T) => T
  /** Record that the rule actually inspected `count` real inputs/targets (prevents empty no-op rules from reporting `proved`). */
  readonly markChecked?: (count?: number) => void
  readonly browser?: {
    readonly engine: "blood-browser" | "chromium"
    readonly snapshot: (url: string) => Promise<unknown>
  }
}

export interface ScreenproofRule<TOptions = Readonly<Record<string, unknown>>> {
  readonly pack?: string
  readonly summary?: string
  readonly remediation?: string
  readonly analysis?: Analysis
  /** Also run the portable model implementation when an explicit model exists. */
  readonly explicitModels?: boolean
  readonly id: string
  readonly title: string
  readonly category: RuleCategory
  readonly preset: PresetName
  readonly defaultSeverity: RuleSeverity
  readonly proofLevel: ProofLevel
  readonly trustBoundary: string
  readonly needs: readonly EngineNeed[]
  readonly optionsSchema?: OptionSchema
  /**
   * Languages that the rule reads. The runner calls the rule once when the project has a file in at least one of them.
   * `ctx.files()` lists all matching files. Without this field, only `appliesTo` decides.
   */
  readonly languages?: readonly LanguageId[]
  readonly appliesTo: (project: ProjectSnapshot) => boolean
  readonly run: (ctx: RuleContext, options: TOptions) => Promise<readonly RuleDiagnostic[]> | readonly RuleDiagnostic[]
}

export interface ScreenproofPlugin {
  readonly name: string
  readonly version: string
  /** Default `languages` for the rules of this plugin. */
  readonly languages?: readonly LanguageId[]
  /** More file extensions for the project scan, such as ".graphql". The extensions of `languages` are always included. */
  readonly extensions?: readonly string[]
  readonly rules: readonly ScreenproofRule[]
}

export type RuleSetting = RuleSeverity | readonly [RuleSeverity, Readonly<Record<string, unknown>>]

export interface ScreenproofOverride {
  readonly files: readonly string[]
  readonly extends?: readonly PresetName[]
  readonly rules?: Readonly<Record<string, RuleSetting>>
}

/** Declarative metadata for a rule contributed by a framework plugin (browser-safe). */
export interface FrameworkRuleSpec {
  readonly id: string
  readonly pack: string
  readonly summary?: string
  readonly trustBoundary?: string
  readonly category: RuleCategory | "a11y" | "security" | "compliance" | "performance"
  readonly severity: "error" | "warning" | "inconclusive"
  readonly proofLevel: ProofLevel
  readonly needs: readonly (EngineNeed | "chromium")[]
  readonly title: string
  readonly remediation: string
  readonly preset?: PresetName
  readonly fixable?: boolean
  readonly docsUrl?: string
  /** Languages that the rule reads. The default is the list of its plugin. */
  readonly languages?: readonly LanguageId[]
  readonly deprecated?: boolean | string
}

/** Browser-safe structural contract accepted by `ScreenproofConfig.frameworkPlugins`. */
export interface FrameworkPluginConfigEntry {
  readonly apiVersion?: 1
  readonly version?: string
  readonly languages?: readonly LanguageId[]
  readonly extensions?: readonly string[]
  readonly id: string
  readonly displayName: string
  readonly phase: "deep" | "extract"
  readonly packages: readonly string[]
  readonly kernels: readonly { readonly id: string; readonly moduleName: string; readonly specPath?: string }[]
  readonly rules: readonly FrameworkRuleSpec[]
  readonly cue: (ctx: never) => boolean | Promise<boolean>
  readonly verify: (ctx: never) => Promise<unknown>
}

export interface ScreenproofConfig {
  readonly schemaVersion?: 1
  readonly $schema?: string
  readonly mode?: ProjectMode
  readonly autoDiscoverPlugins?: boolean
  readonly extends?: readonly PresetName[]
  readonly plugins?: readonly ScreenproofPlugin[]
  readonly frameworkPlugins?: readonly FrameworkPluginConfigEntry[]
  readonly rules?: Readonly<Record<string, RuleSetting>>
  readonly overrides?: readonly ScreenproofOverride[]
  readonly ignore?: readonly string[]
  readonly authFunctions?: readonly string[]
  readonly engines?: {
    readonly smtTimeoutMs?: number
    readonly maxStates?: number
    readonly maxZones?: number
    readonly concurrency?: number
    readonly browserEngine?: "auto" | "blood" | "chromium" | "off"
  }
}
