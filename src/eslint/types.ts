// lemmascript-exempt(io-adapter): Zero-dependency structural types for ESLint 9 flat plugins and Oxlint jsPlugins.

export interface AstPosition {
  readonly line: number
  readonly column: number
}

export interface AstSourceLocation {
  readonly start: AstPosition
  readonly end: AstPosition
}

export interface AstComment {
  readonly type: string
  readonly value: string
  readonly loc?: AstSourceLocation
  readonly range?: readonly [number, number]
}

export interface AstNode {
  readonly type: string
  readonly loc?: AstSourceLocation
  readonly range?: readonly [number, number]
  readonly parent?: AstNode
  readonly name?: string | AstNode
  readonly value?: unknown
  readonly raw?: string
  readonly kind?: string
  readonly operator?: string
  readonly computed?: boolean
  readonly id?: AstNode
  readonly init?: AstNode | null
  readonly callee?: AstNode
  readonly object?: AstNode
  readonly property?: AstNode
  readonly left?: AstNode
  readonly right?: AstNode
  readonly consequent?: AstNode
  readonly alternate?: AstNode
  readonly expression?: AstNode
  readonly expressions?: readonly AstNode[]
  readonly quasis?: readonly AstNode[]
  readonly elements?: readonly (AstNode | null)[]
  readonly arguments?: readonly AstNode[]
  readonly properties?: readonly AstNode[]
  readonly key?: AstNode
  readonly attributes?: readonly AstNode[]
  readonly declarations?: readonly AstNode[]
  readonly cooked?: string | null
  readonly body?: AstNode | readonly AstNode[]
}

export interface EslintSourceCode {
  readonly ast?: { readonly comments?: readonly AstComment[] }
  readonly lines?: readonly string[]
  getAllComments?: () => readonly AstComment[]
  getText?: (node?: AstNode) => string
}

export interface EslintFix {
  readonly range: readonly [number, number]
  readonly text: string
}

export interface EslintRuleFixer {
  replaceText: (node: AstNode, text: string) => EslintFix
  replaceTextRange: (range: readonly [number, number], text: string) => EslintFix
}

export interface EslintSuggestionDescriptor {
  readonly messageId?: string
  readonly desc?: string
  readonly data?: Readonly<Record<string, string>>
  readonly fix: (fixer: EslintRuleFixer) => EslintFix | readonly EslintFix[] | null
}

export interface EslintReportDescriptor {
  readonly node?: AstNode
  readonly loc?: AstSourceLocation
  readonly messageId: string
  readonly data?: Readonly<Record<string, string>>
  readonly message?: string
  readonly suggest?: readonly EslintSuggestionDescriptor[]
}

export interface EslintRuleContext {
  readonly id?: string
  readonly filename?: string
  readonly options?: readonly unknown[]
  readonly sourceCode?: EslintSourceCode
  getFilename?: () => string
  getSourceCode?: () => EslintSourceCode
  report: (descriptor: EslintReportDescriptor) => void
}

export interface EslintRuleMeta {
  readonly type: "problem" | "suggestion" | "layout"
  readonly docs: {
    readonly description: string
    readonly recommended?: boolean
    readonly url?: string
  }
  readonly fixable?: "code" | "whitespace"
  readonly hasSuggestions?: boolean
  readonly schema: readonly unknown[]
  readonly messages: Readonly<Record<string, string>>
}

export type EslintRuleListener = Record<string, (node: AstNode) => void>

export interface EslintRule {
  readonly meta: EslintRuleMeta
  readonly create: (context: EslintRuleContext) => EslintRuleListener
}

export type EslintRuleSeverity = "off" | "warn" | "error" | 0 | 1 | 2
export type EslintRuleEntry = EslintRuleSeverity | readonly [EslintRuleSeverity, ...unknown[]]

export interface EslintPluginMeta {
  readonly name: "screenproof"
  readonly version: string
}

export interface EslintFlatConfig {
  readonly name?: string
  readonly files?: readonly string[]
  readonly ignores?: readonly string[]
  readonly plugins?: Readonly<Record<string, EslintPlugin>>
  readonly rules?: Readonly<Record<string, EslintRuleEntry>>
  readonly languageOptions?: Readonly<Record<string, unknown>>
  readonly settings?: Readonly<Record<string, unknown>>
}

export type OxlintJsPluginEntry = string | { readonly name: string; readonly specifier: string }

export interface OxlintOverrideConfig {
  readonly files: readonly string[]
  readonly plugins?: readonly string[]
  readonly jsPlugins?: readonly OxlintJsPluginEntry[]
  readonly rules?: Readonly<Record<string, EslintRuleEntry>>
  readonly env?: Readonly<Record<string, boolean>>
  readonly globals?: Readonly<Record<string, string>>
}

export interface OxlintPresetConfig {
  readonly plugins?: readonly string[]
  readonly jsPlugins?: readonly OxlintJsPluginEntry[]
  readonly categories?: Readonly<Record<string, EslintRuleSeverity>>
  readonly options?: Readonly<Record<string, unknown>>
  readonly rules?: Readonly<Record<string, EslintRuleEntry>>
  readonly overrides?: readonly OxlintOverrideConfig[]
  readonly extends?: readonly unknown[]
  readonly ignorePatterns?: readonly string[]
  readonly env?: Readonly<Record<string, boolean>>
  readonly globals?: Readonly<Record<string, string>>
  readonly settings?: Readonly<Record<string, unknown>>
}

export interface EslintPlugin {
  readonly meta: EslintPluginMeta
  readonly rules: Readonly<Record<string, EslintRule>>
  readonly configs: Readonly<Record<string, EslintFlatConfig>>
}
