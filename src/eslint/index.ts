// lemmascript-exempt(io-adapter): Drop-in ESLint 9 flat plugin and Oxlint jsPlugins subpath with zero hard imports from eslint or oxlint.
import { readFileSync } from "node:fs"
import type {
  AstComment,
  AstNode,
  EslintFlatConfig,
  EslintPlugin,
  EslintPluginMeta,
  EslintRule,
  EslintRuleContext,
  EslintRuleEntry,
  EslintSuggestionDescriptor,
  OxlintJsPluginEntry,
  OxlintPresetConfig,
} from "./types.js"

export type {
  AstComment,
  AstNode,
  AstPosition,
  AstSourceLocation,
  EslintFix,
  EslintFlatConfig,
  EslintPlugin,
  EslintPluginMeta,
  EslintReportDescriptor,
  EslintRule,
  EslintRuleContext,
  EslintRuleEntry,
  EslintRuleFixer,
  EslintRuleListener,
  EslintRuleMeta,
  EslintRuleSeverity,
  EslintSourceCode,
  EslintSuggestionDescriptor,
  OxlintJsPluginEntry,
  OxlintOverrideConfig,
  OxlintPresetConfig,
} from "./types.js"

declare const __SCREENPROOF_VERSION__: string | undefined

const readPackageVersion = (): string => {
  try {
    const pkg = JSON.parse(readFileSync(new URL("../../package.json", import.meta.url), "utf8")) as { readonly version?: unknown }
    if (typeof pkg.version === "string" && pkg.version.length > 0) return pkg.version
  } catch {
    // Fall back to build-time define when bundled without adjacent package.json.
  }
  return typeof __SCREENPROOF_VERSION__ === "string" ? __SCREENPROOF_VERSION__ : "0.0.0"
}

const RULE_DOC_BASE = "https://github.com/ontospace/screenproof/blob/main/docs/eslint-and-oxlint.md"

export const meta: EslintPluginMeta = { name: "screenproof", version: readPackageVersion() }

const VERIFIED_BOUNDARY_RE = /\bscreenproof\s+verified-boundary\s*\([^)]*\S[^)]*\)/
const DEPS_INTENT_RE = /\bscreenproof\s+deps-intent\s*\([^)]*\S[^)]*\)/
const DISABLE_DIRECTIVE_RE = /^\s*(?:eslint|oxlint)-disable(?:-(?:next-)?line)?\s+([^\n*]*)/
const EXHAUSTIVE_DEPS_TOKEN_RE = /(?:^|\/)exhaustive-deps$/
const GLOBAL_NAMES = new Set(["window", "globalThis", "self"])

const getComments = (context: EslintRuleContext): readonly AstComment[] => {
  const sc = context.sourceCode ?? context.getSourceCode?.()
  return sc ? (sc.getAllComments?.() ?? sc.ast?.comments ?? []) : []
}

const getStaticPropName = (member: AstNode): string | undefined => {
  if (!member.computed && member.property?.type === "Identifier" && typeof member.property.name === "string") return member.property.name
  if (member.computed && member.property?.type === "Literal" && typeof member.property.value === "string") return member.property.value
  return undefined
}

const isGlobalObject = (node: AstNode | undefined): boolean => node?.type === "Identifier" && typeof node.name === "string" && GLOBAL_NAMES.has(node.name)

const isDocumentObject = (node: AstNode | undefined): boolean => {
  if (!node) return false
  if (node.type === "Identifier" && node.name === "document") return true
  return node.type === "MemberExpression" && isGlobalObject(node.object) && getStaticPropName(node) === "document"
}

const hasNearbyMarker = (comments: readonly AstComment[], line: number | undefined, pattern: RegExp): boolean => {
  if (line === undefined) return false
  return comments.some((c) => {
    const startLine = c.loc?.start.line
    const endLine = c.loc?.end.line
    if (startLine === undefined || endLine === undefined) return false
    return ((endLine >= line - 1 && endLine <= line) || (startLine >= line - 1 && startLine <= line)) && pattern.test(c.value)
  })
}

const combineVariants = (left: readonly string[], right: readonly string[]): string[] => left.flatMap((a) => right.map((b) => a + b))

const evaluateStaticArray = (
  node: AstNode | undefined,
  constStrings: ReadonlyMap<string, readonly string[] | null>,
  constArrays: ReadonlyMap<string, readonly string[] | null>
): string[] | undefined => {
  if (!node) return undefined
  if (node.type === "Identifier" && typeof node.name === "string") {
    const found = constArrays.get(node.name)
    return found ? [...found] : undefined
  }
  if (node.type !== "ArrayExpression" || !node.elements) return undefined
  const out: string[] = []
  for (const el of node.elements) {
    const vals = evaluateStaticStrings(el, constStrings, constArrays)
    if (!vals || vals.length !== 1 || vals[0] === undefined) return undefined
    out.push(vals[0])
  }
  return out
}

const evaluateStaticStrings = (
  node: AstNode | null | undefined,
  constStrings: ReadonlyMap<string, readonly string[] | null>,
  constArrays: ReadonlyMap<string, readonly string[] | null>
): string[] | undefined => {
  if (!node) return undefined
  if (node.type === "JSXExpressionContainer") return evaluateStaticStrings(node.expression, constStrings, constArrays)
  if (node.type === "Literal" && typeof node.value === "string") return [node.value]
  if (node.type === "Identifier" && typeof node.name === "string") {
    const found = constStrings.get(node.name)
    return found ? [...found] : undefined
  }
  if (node.type === "TemplateLiteral" && node.quasis) {
    let variants: string[] = [""]
    const exprs = node.expressions ?? []
    for (let i = 0; i < node.quasis.length; i += 1) {
      const val = node.quasis[i]?.value as { readonly cooked?: string | null; readonly raw?: string } | undefined
      variants = variants.map((v) => v + (val?.cooked ?? val?.raw ?? ""))
      const expr = exprs[i]
      if (!expr) continue
      const part = evaluateStaticStrings(expr, constStrings, constArrays)
      if (!part) return undefined
      variants = combineVariants(variants, part)
    }
    return variants
  }
  if (node.type === "BinaryExpression" && node.operator === "+") {
    const left = evaluateStaticStrings(node.left, constStrings, constArrays)
    const right = evaluateStaticStrings(node.right, constStrings, constArrays)
    return left && right ? combineVariants(left, right) : undefined
  }
  if (node.type === "ConditionalExpression") {
    const merged = [...(evaluateStaticStrings(node.consequent, constStrings, constArrays) ?? []), ...(evaluateStaticStrings(node.alternate, constStrings, constArrays) ?? [])]
    return merged.length > 0 ? merged : undefined
  }
  if (node.type === "CallExpression" && node.callee?.type === "MemberExpression" && getStaticPropName(node.callee) === "join") {
    const sepNode = node.arguments?.[0]
    const sep = sepNode ? evaluateStaticStrings(sepNode, constStrings, constArrays)?.[0] : ","
    if (sep === undefined) return undefined
    const items = evaluateStaticArray(node.callee.object, constStrings, constArrays)
    return items ? [items.join(sep)] : undefined
  }
  return undefined
}

const hasSandboxEscape = (variants: readonly string[] | undefined): boolean =>
  variants !== undefined &&
  variants.some((value) => {
    const tokens = new Set(value.toLowerCase().split(/\s+/).filter(Boolean))
    return tokens.has("allow-scripts") && tokens.has("allow-same-origin")
  })

const buildSandboxSuggestions = (valueNode: AstNode | undefined): readonly EslintSuggestionDescriptor[] | undefined => {
  if (!valueNode || valueNode.type !== "Literal" || typeof valueNode.value !== "string") return undefined
  const quote = typeof valueNode.raw === "string" && valueNode.raw.startsWith("'") ? "'" : '"'
  const tokens = valueNode.value.split(/\s+/).filter(Boolean)
  const makeReplacement = (dropToken: string): string => {
    const kept = tokens.filter((t) => t.toLowerCase() !== dropToken).join(" ")
    return `${quote}${kept}${quote}`
  }
  return [
    { messageId: "removeSameOrigin", fix: (fixer) => fixer.replaceText(valueNode, makeReplacement("allow-same-origin")) },
    { messageId: "removeScripts", fix: (fixer) => fixer.replaceText(valueNode, makeReplacement("allow-scripts")) },
  ]
}

const noUnsafeIframeSandbox: EslintRule = {
  meta: {
    type: "problem",
    docs: {
      description: "Disallow combining allow-scripts and allow-same-origin on an iframe sandbox attribute.",
      recommended: true,
      url: `${RULE_DOC_BASE}#no-unsafe-iframe-sandbox`,
    },
    hasSuggestions: true,
    schema: [],
    messages: {
      unsafeSandbox: "Do not combine allow-scripts and allow-same-origin on <iframe> sandbox; the framed document can remove its own sandbox attribute.",
      removeSameOrigin: "Remove allow-same-origin to isolate untrusted iframe scripts.",
      removeScripts: "Remove allow-scripts to disallow script execution in the iframe.",
    },
  },
  create: (context) => {
    const constStrings = new Map<string, readonly string[] | null>()
    const constArrays = new Map<string, readonly string[] | null>()
    const recordBinding = (name: string, kind: string | undefined, init: AstNode | null | undefined): void => {
      if (constStrings.has(name) || constArrays.has(name) || kind !== "const") {
        constStrings.set(name, null)
        constArrays.set(name, null)
        return
      }
      const strVals = evaluateStaticStrings(init, constStrings, constArrays)
      if (strVals) constStrings.set(name, strVals)
      const arrVals = evaluateStaticArray(init ?? undefined, constStrings, constArrays)
      if (arrVals) constArrays.set(name, arrVals)
    }
    return {
      VariableDeclaration: (node) => {
        for (const decl of node.declarations ?? []) {
          if (decl.id?.type === "Identifier" && typeof decl.id.name === "string") recordBinding(decl.id.name, node.kind, decl.init)
        }
      },
      JSXOpeningElement: (node) => {
        const tag = node.name as AstNode | undefined
        if (tag?.type !== "JSXIdentifier" || tag.name !== "iframe") return
        const attr = node.attributes?.find((a) => a.type === "JSXAttribute" && (a.name as AstNode | undefined)?.name === "sandbox")
        const attrValue = attr?.value as AstNode | undefined
        if (attr && hasSandboxEscape(evaluateStaticStrings(attrValue, constStrings, constArrays))) {
          const suggest = buildSandboxSuggestions(attrValue)
          context.report({ node: attr, messageId: "unsafeSandbox", ...(suggest ? { suggest } : {}) })
        }
      },
      CallExpression: (node) => {
        const callee = node.callee
        const isCreate =
          (callee?.type === "Identifier" && callee.name === "createElement") || (callee?.type === "MemberExpression" && getStaticPropName(callee) === "createElement")
        if (!isCreate || node.arguments?.[0]?.type !== "Literal" || node.arguments[0].value !== "iframe" || node.arguments[1]?.type !== "ObjectExpression") return
        const prop = node.arguments[1].properties?.find(
          (p) => p.type === "Property" && ((p.key?.type === "Identifier" && p.key.name === "sandbox") || (p.key?.type === "Literal" && p.key.value === "sandbox"))
        )
        const propValue = prop?.value as AstNode | undefined
        if (prop && hasSandboxEscape(evaluateStaticStrings(propValue, constStrings, constArrays))) {
          const suggest = buildSandboxSuggestions(propValue)
          context.report({ node: prop, messageId: "unsafeSandbox", ...(suggest ? { suggest } : {}) })
        }
      },
    }
  },
}

const isEvalEscapeTarget = (node: AstNode | undefined): boolean =>
  node?.type === "Identifier" ? node.name === "eval" : node?.type === "MemberExpression" && isGlobalObject(node.object) && getStaticPropName(node) === "eval"

const getDynamicEvalKind = (node: AstNode): string | undefined => {
  const callee = node.callee
  if (!callee) return undefined
  if (node.type === "NewExpression") {
    if (
      (callee.type === "Identifier" && callee.name === "Function") ||
      (callee.type === "MemberExpression" && isGlobalObject(callee.object) && getStaticPropName(callee) === "Function")
    ) {
      return "new Function(...)"
    }
    return undefined
  }
  if (callee.type === "SequenceExpression" && callee.expressions && isEvalEscapeTarget(callee.expressions[callee.expressions.length - 1])) return "indirect eval"
  if (callee.type !== "MemberExpression") return undefined
  const prop = getStaticPropName(callee)
  if (isGlobalObject(callee.object) && prop === "eval") return "indirect eval"
  if (isDocumentObject(callee.object) && (prop === "write" || prop === "writeln")) return `document.${prop}(...)`
  if (prop === "createContextualFragment") return "Range.createContextualFragment(...)"
  if ((prop === "call" || prop === "apply") && callee.object?.type === "MemberExpression" && getStaticPropName(callee.object) === "createContextualFragment") {
    return "Range.createContextualFragment(...)"
  }
  return undefined
}

const noDynamicEvalEscape: EslintRule = {
  meta: {
    type: "problem",
    docs: {
      description: "Disallow dynamic code evaluation escapes outside explicit screenproof verified-boundary(...) markers.",
      recommended: true,
      url: `${RULE_DOC_BASE}#no-dynamic-eval-escape`,
    },
    schema: [],
    messages: {
      dynamicEvalEscape: "Avoid {{kind}} outside an explicit verified boundary. Wrap or annotate with `screenproof verified-boundary(<reason>)`.",
    },
  },
  create: (context) => {
    const checkNode = (node: AstNode): void => {
      const kind = getDynamicEvalKind(node)
      if (!kind || hasNearbyMarker(getComments(context), node.loc?.start.line, VERIFIED_BOUNDARY_RE)) return
      context.report({ node, messageId: "dynamicEvalEscape", data: { kind } })
    }
    return { NewExpression: checkNode, CallExpression: checkNode }
  },
}

const suppressesExhaustiveDeps = (commentValue: string): boolean => {
  const match = DISABLE_DIRECTIVE_RE.exec(commentValue)
  if (!match) return false
  return ((match[1] ?? "").split("--")[0] ?? "")
    .split(/[,\s]+/)
    .filter(Boolean)
    .some((t) => EXHAUSTIVE_DEPS_TOKEN_RE.test(t))
}

const requireDepsIntent: EslintRule = {
  meta: {
    type: "problem",
    docs: {
      description: "Require a screenproof deps-intent(<reason>) rationale when disabling exhaustive-deps.",
      recommended: true,
      url: `${RULE_DOC_BASE}#require-deps-intent`,
    },
    schema: [],
    messages: {
      missingDepsIntent:
        "Suppressing exhaustive-deps requires a `screenproof deps-intent(<reason>)` rationale comment (e.g. `// eslint-disable-next-line react-hooks/exhaustive-deps -- screenproof deps-intent(run once on mount)`).",
    },
  },
  create: (context) => ({
    Program: () => {
      const comments = getComments(context)
      for (const comment of comments) {
        if (!suppressesExhaustiveDeps(comment.value) || DEPS_INTENT_RE.test(comment.value) || hasNearbyMarker(comments, comment.loc?.start.line, DEPS_INTENT_RE)) continue
        context.report({ loc: comment.loc, messageId: "missingDepsIntent" })
      }
    },
  }),
}

export const rules: Readonly<Record<string, EslintRule>> = {
  "no-unsafe-iframe-sandbox": noUnsafeIframeSandbox,
  "no-dynamic-eval-escape": noDynamicEvalEscape,
  "require-deps-intent": requireDepsIntent,
}

const SCREENPROOF_RULES: Readonly<Record<string, EslintRuleEntry>> = {
  "screenproof/no-unsafe-iframe-sandbox": "error",
  "screenproof/no-dynamic-eval-escape": "error",
  "screenproof/require-deps-intent": "error",
}

const SCREENPROOF_JS_PLUGIN = { name: "screenproof", specifier: "@ontoapp/screenproof/eslint" } as const

const OXLINT_RECOMMENDED_RULES: Readonly<Record<string, EslintRuleEntry>> = {
  "no-eval": "error",
  "no-new-func": "error",
  "react/rules-of-hooks": "error",
  "react/iframe-missing-sandbox": "error",
  ...SCREENPROOF_RULES,
}

export const oxlint: Readonly<Record<"recommended" | "a11yStrict" | "securityStrict" | "typeAware", OxlintPresetConfig>> = {
  recommended: { plugins: ["react"], jsPlugins: [SCREENPROOF_JS_PLUGIN], rules: OXLINT_RECOMMENDED_RULES },
  a11yStrict: {
    plugins: ["react", "jsx-a11y"],
    jsPlugins: [SCREENPROOF_JS_PLUGIN],
    rules: {
      ...OXLINT_RECOMMENDED_RULES,
      "jsx-a11y/alt-text": "error",
      "jsx-a11y/anchor-has-content": "error",
      "jsx-a11y/aria-props": "error",
      "jsx-a11y/aria-proptypes": "error",
      "jsx-a11y/aria-role": "error",
      "jsx-a11y/aria-unsupported-elements": "error",
      "jsx-a11y/heading-has-content": "error",
      "jsx-a11y/iframe-has-title": "error",
      "jsx-a11y/label-has-associated-control": "error",
      "jsx-a11y/no-aria-hidden-on-focusable": "error",
      "jsx-a11y/role-has-required-aria-props": "error",
      "jsx-a11y/role-supports-aria-props": "error",
      "jsx-a11y/tabindex-no-positive": "error",
    },
  },
  securityStrict: {
    plugins: ["react", "unicorn"],
    jsPlugins: [SCREENPROOF_JS_PLUGIN],
    rules: {
      ...OXLINT_RECOMMENDED_RULES,
      "no-script-url": "error",
      "react/no-danger": "error",
      "react/no-danger-with-children": "error",
      "react/jsx-no-script-url": "error",
      "unicorn/require-post-message-target-origin": "error",
    },
  },
  typeAware: {
    plugins: ["typescript"],
    options: { typeAware: true },
    rules: {
      "typescript/await-thenable": "error",
      "typescript/no-floating-promises": "error",
      "typescript/no-implied-eval": "error",
      "typescript/no-misused-promises": "error",
    },
  },
}

const unionJsPlugins = (base: readonly OxlintJsPluginEntry[] | undefined, preset: readonly OxlintJsPluginEntry[] | undefined): OxlintJsPluginEntry[] => {
  const byKey = new Map<string, OxlintJsPluginEntry>()
  for (const entry of base ?? []) byKey.set(typeof entry === "string" ? entry : entry.name, entry)
  for (const entry of preset ?? []) {
    const key = typeof entry === "string" ? entry : entry.name
    if (!byKey.has(key)) byKey.set(key, entry)
  }
  return [...byKey.values()]
}

export const withScreenproof = (userConfig: OxlintPresetConfig, preset: OxlintPresetConfig = oxlint.recommended): OxlintPresetConfig => {
  const plugins = [...new Set([...(userConfig.plugins ?? []), ...(preset.plugins ?? [])])]
  const jsPlugins = unionJsPlugins(userConfig.jsPlugins, preset.jsPlugins)
  const ignorePatterns = [...new Set([...(preset.ignorePatterns ?? []), ...(userConfig.ignorePatterns ?? [])])]
  const overrides = [...(preset.overrides ?? []), ...(userConfig.overrides ?? [])]
  const exts = [...(preset.extends ?? []), ...(userConfig.extends ?? [])]
  return {
    ...preset,
    ...userConfig,
    ...(plugins.length > 0 ? { plugins } : {}),
    ...(jsPlugins.length > 0 ? { jsPlugins } : {}),
    ...(preset.categories || userConfig.categories ? { categories: { ...preset.categories, ...userConfig.categories } } : {}),
    ...(preset.options || userConfig.options ? { options: { ...preset.options, ...userConfig.options } } : {}),
    ...(preset.env || userConfig.env ? { env: { ...preset.env, ...userConfig.env } } : {}),
    ...(preset.globals || userConfig.globals ? { globals: { ...preset.globals, ...userConfig.globals } } : {}),
    ...(preset.settings || userConfig.settings ? { settings: { ...preset.settings, ...userConfig.settings } } : {}),
    ...(preset.rules || userConfig.rules ? { rules: { ...preset.rules, ...userConfig.rules } } : {}),
    ...(overrides.length > 0 ? { overrides } : {}),
    ...(ignorePatterns.length > 0 ? { ignorePatterns } : {}),
    ...(exts.length > 0 ? { extends: exts } : {}),
  }
}

export const screenproofJsxOverride = (preset: OxlintPresetConfig = oxlint.recommended, files: readonly string[] = ["**/*.{tsx,jsx}"]): OxlintPresetConfig => ({
  ...(preset.plugins ? { plugins: [...preset.plugins] } : {}),
  ...(preset.jsPlugins ? { jsPlugins: [...preset.jsPlugins] } : {}),
  overrides: [{ files: [...files], ...(preset.rules ? { rules: { ...preset.rules } } : {}) }],
})

const A11Y_STRICT_RULES: Readonly<Record<string, EslintRuleEntry>> = {
  "jsx-a11y/alt-text": "error",
  "jsx-a11y/anchor-has-content": "error",
  "jsx-a11y/aria-props": "error",
  "jsx-a11y/aria-proptypes": "error",
  "jsx-a11y/aria-role": "error",
  "jsx-a11y/aria-unsupported-elements": "error",
  "jsx-a11y/heading-has-content": "error",
  "jsx-a11y/iframe-has-title": "error",
  "jsx-a11y/label-has-associated-control": "error",
  "jsx-a11y/no-aria-hidden-on-focusable": "error",
  "jsx-a11y/role-has-required-aria-props": "error",
  "jsx-a11y/role-supports-aria-props": "error",
  "jsx-a11y/tabindex-no-positive": "error",
}

const ESLINT_SECURITY_STRICT_RULES: Readonly<Record<string, EslintRuleEntry>> = {
  "no-eval": "error",
  "no-implied-eval": "error",
  "no-new-func": "error",
  "no-script-url": "error",
  "no-proto": "error",
  "no-caller": "error",
  "no-extend-native": "error",
  "no-with": "error",
}

const mutableConfigs: Record<string, EslintFlatConfig> = {}
const plugin: EslintPlugin = { meta, rules, configs: mutableConfigs }
const recommendedConfig: EslintFlatConfig = { name: "screenproof/recommended", plugins: { screenproof: plugin }, rules: { ...SCREENPROOF_RULES } }
const a11yStrictConfig: EslintFlatConfig = {
  name: "screenproof/a11y-strict",
  plugins: { screenproof: plugin },
  rules: { ...SCREENPROOF_RULES, ...A11Y_STRICT_RULES },
}
const securityStrictConfig: EslintFlatConfig = {
  name: "screenproof/security-strict",
  plugins: { screenproof: plugin },
  rules: { ...SCREENPROOF_RULES, ...ESLINT_SECURITY_STRICT_RULES },
}

mutableConfigs.recommended = recommendedConfig
mutableConfigs.a11yStrict = a11yStrictConfig
mutableConfigs.securityStrict = securityStrictConfig

export const configs: Readonly<Record<"recommended" | "a11yStrict" | "securityStrict", EslintFlatConfig>> = {
  recommended: recommendedConfig,
  a11yStrict: a11yStrictConfig,
  securityStrict: securityStrictConfig,
}

export default plugin
