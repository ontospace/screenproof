// lemmascript-exempt(io-adapter): Type definitions for Screenproof plugin, rule, config, preset, and RuleContext contracts.
import type { EngineReceipt, ProofLevel, TrustBoundaryItem } from "../receipt"

export type ProjectMode = "auto" | "app" | "library"
export type RuleCategory = "correctness" | "policy"
export type RuleSeverity = "off" | "warn" | "error"
export type PresetName = "recommended" | "a11yStrict" | "securityStrict" | "compliance" | "agentic" | "performance" | "all"
export type EngineNeed = "ast" | "hir" | "view-ir" | "smt" | "bayleaf" | "interval" | "model-checker" | "dfa" | "browser"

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

export interface ProjectSnapshot {
  readonly rootDir: string
  readonly files: readonly string[]
  readonly hasReact?: boolean
  readonly hasVue?: boolean
  readonly hasSvelte?: boolean
  readonly hasSolid?: boolean
  readonly hasAngular?: boolean
  readonly hasNextjs?: boolean
  readonly hasHttpServer?: boolean
  readonly hasDb?: boolean
  readonly isLibrary?: boolean
  readonly hasEffect?: boolean
  readonly hasExpo?: boolean
  readonly hasExact?: boolean
  readonly hasI18nCatalog?: boolean
  readonly hasSsr?: boolean
  readonly hasAiBoundary?: boolean
  readonly hasLintPreset?: boolean
  readonly detectedFrameworks?: readonly string[]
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
    readonly z3TimeoutMs: number
    readonly maxStates: number
    readonly maxZones: number
    readonly browserEngine: "auto" | "blood" | "chromium" | "off"
  }
  readonly ast: (relPath: string) => unknown
  readonly hir: (relPath: string) => unknown
  readonly viewIr: (relPath: string) => unknown
  readonly smt: {
    readonly check: (smt2: string, opts?: SmtCheckOptions) => Promise<EngineCheckResult>
  }
  readonly bayleaf: {
    readonly prove: (dfySource: string, opts?: { readonly timeoutMs?: number }) => Promise<EngineCheckResult>
  }
  readonly interval: {
    readonly verify: (label: string, ok: boolean, assertionCount: number) => EngineReceipt
  }
  readonly modelChecker: {
    readonly record: (label: string, assertionCount: number, status?: "verified" | "inconclusive") => EngineReceipt
  }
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
  readonly id: string
  readonly title: string
  readonly category: RuleCategory
  readonly preset: PresetName
  readonly defaultSeverity: RuleSeverity
  readonly proofLevel: ProofLevel
  readonly trustBoundary: string
  readonly needs: readonly EngineNeed[]
  readonly optionsSchema?: OptionSchema
  readonly appliesTo: (project: ProjectSnapshot) => boolean
  readonly run: (ctx: RuleContext, options: TOptions) => Promise<readonly RuleDiagnostic[]> | readonly RuleDiagnostic[]
}

export interface ScreenproofPlugin {
  readonly name: string
  readonly version: string
  readonly rules: readonly ScreenproofRule[]
}

export type RuleEntry = RuleSeverity | readonly [RuleSeverity, Readonly<Record<string, unknown>>]
export type RuleSetting = RuleEntry

export interface ScreenproofOverride {
  readonly files: readonly string[]
  readonly extends?: readonly PresetName[]
  readonly rules?: Readonly<Record<string, RuleSetting>>
}

/** Declarative metadata for a rule contributed by a framework plugin (browser-safe). */
export interface FrameworkRuleSpec {
  readonly id: string
  readonly pack: string
  readonly category: "correctness" | "a11y" | "security" | "compliance" | "performance"
  readonly severity: "error" | "warning" | "inconclusive"
  readonly proofLevel: ProofLevel
  readonly needs: readonly ("ast" | "smt" | "bayleaf" | "chromium")[]
  readonly title: string
  readonly remediation: string
  readonly preset?: PresetName
  readonly fixable?: boolean
  readonly docsUrl?: string
  readonly deprecated?: boolean | string
}

/** Browser-safe structural contract accepted by `ScreenproofConfig.frameworkPlugins`. */
export interface FrameworkPluginConfigEntry {
  readonly apiVersion?: 1
  readonly version?: string
  readonly extensions?: readonly string[]
  readonly id: string
  readonly displayName: string
  readonly phase: "deep" | "extract"
  readonly packages: readonly string[]
  readonly kernels: readonly { readonly id: string; readonly moduleName: string; readonly specPath?: string }[]
  readonly rules: readonly unknown[]
  readonly cue: (ctx: never) => boolean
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
  readonly engines?: {
    /** @deprecated Prefer `smtTimeoutMs`. */
    readonly z3TimeoutMs?: number
    readonly smtTimeoutMs?: number
    readonly maxStates?: number
    readonly maxZones?: number
    readonly concurrency?: number
    readonly browserEngine?: "auto" | "blood" | "chromium" | "off"
  }
}
