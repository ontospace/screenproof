// lemmascript-exempt(test-harness): Unit tests for ESLint 9 flat plugin contract, rule visitors, Oxlint presets, and withScreenproof merging.
import { describe, expect, test } from "bun:test"
import pkg from "../../package.json"
import plugin, {
  configs,
  meta,
  oxlint,
  rules,
  screenproofJsxOverride,
  withScreenproof,
  type AstComment,
  type AstNode,
  type EslintReportDescriptor,
  type EslintRule,
  type EslintRuleContext,
} from "../../src/eslint/index"

const runRule = (rule: EslintRule, nodes: readonly AstNode[], comments: readonly AstComment[] = []): EslintReportDescriptor[] => {
  const reports: EslintReportDescriptor[] = []
  const context: EslintRuleContext = {
    sourceCode: {
      getAllComments: () => comments,
    },
    report: (descriptor) => {
      reports.push(descriptor)
    },
  }
  const listener = rule.create(context)
  for (const node of nodes) {
    listener[node.type]?.(node)
  }
  return reports
}

const makeIframe = (value: AstNode | undefined): AstNode => ({
  type: "JSXOpeningElement",
  name: { type: "JSXIdentifier", name: "iframe" },
  attributes: [
    {
      type: "JSXAttribute",
      name: { type: "JSXIdentifier", name: "sandbox" },
      value,
    },
  ],
})

const lineLoc = (line: number) => ({
  start: { line, column: 0 },
  end: { line, column: 40 },
})

describe("plugin contract and exports", () => {
  test("default export matches ESLint 9 flat plugin shape with exact screenproof meta.name", () => {
    expect(meta).toEqual({ name: "screenproof", version: pkg.version })
    expect(plugin.meta).toBe(meta)
    expect(plugin.rules).toBe(rules)
    expect(Object.keys(rules).sort()).toEqual(["no-dynamic-eval-escape", "no-unsafe-iframe-sandbox", "require-deps-intent"])
    expect(plugin.configs.recommended).toBe(configs.recommended)
    expect(plugin.configs.a11yStrict).toBe(configs.a11yStrict)
    expect(plugin.configs.securityStrict).toBe(configs.securityStrict)
  })

  test("all ESLint flat configs reference the screenproof plugin and enable all 3 custom rules", () => {
    for (const [key, cfg] of Object.entries(configs)) {
      expect(cfg.plugins?.screenproof).toBe(plugin)
      expect(cfg.name).toBeTruthy()
      expect(cfg.rules?.["screenproof/no-unsafe-iframe-sandbox"]).toBe("error")
      expect(cfg.rules?.["screenproof/no-dynamic-eval-escape"]).toBe("error")
      expect(cfg.rules?.["screenproof/require-deps-intent"]).toBe("error")
      expect(key.length).toBeGreaterThan(0)
    }
  })

  test("oxlint presets use screenproof jsPlugins prefix and keep recommended strictly syntax-only", () => {
    for (const preset of [oxlint.recommended, oxlint.a11yStrict, oxlint.securityStrict]) {
      expect(preset.jsPlugins).toEqual([{ name: "screenproof", specifier: "@ontoapp/screenproof/eslint" }])
      expect(preset.options?.typeAware).toBeUndefined()
      expect(preset.rules?.["typescript/no-floating-promises"]).toBeUndefined()
    }
    expect(oxlint.a11yStrict.plugins).toContain("jsx-a11y")
    expect(oxlint.securityStrict.plugins).toContain("unicorn")
    expect(oxlint.typeAware.options?.typeAware).toBe(true)
    expect(oxlint.typeAware.plugins).toContain("typescript")
    expect(oxlint.typeAware.rules?.["typescript/no-floating-promises"]).toBe("error")
  })
})

describe("withScreenproof and screenproofJsxOverride", () => {
  test("unions plugins and jsPlugins without overwriting user plugins or mutating inputs", () => {
    const userConfig = {
      plugins: ["typescript", "import"],
      jsPlugins: [{ name: "custom", specifier: "./custom-plugin.ts" }],
      rules: { "no-console": "warn" as const, "screenproof/require-deps-intent": "warn" as const },
      ignorePatterns: ["dist/**"],
    }
    const merged = withScreenproof(userConfig, oxlint.recommended)
    expect(merged.plugins).toEqual(["typescript", "import", "react"])
    expect(merged.jsPlugins).toEqual([
      { name: "custom", specifier: "./custom-plugin.ts" },
      { name: "screenproof", specifier: "@ontoapp/screenproof/eslint" },
    ])
    expect(merged.rules?.["no-console"]).toBe("warn")
    expect(merged.rules?.["screenproof/require-deps-intent"]).toBe("warn")
    expect(merged.rules?.["screenproof/no-unsafe-iframe-sandbox"]).toBe("error")
    expect(userConfig.plugins).toEqual(["typescript", "import"])
  })

  test("preserves user jsPlugin specifier override on duplicate name", () => {
    const merged = withScreenproof({ plugins: ["typescript"], jsPlugins: [{ name: "screenproof", specifier: "/local/src/eslint/index.ts" }] }, oxlint.a11yStrict)
    expect(merged.plugins).toEqual(["typescript", "react", "jsx-a11y"])
    expect(merged.jsPlugins).toEqual([{ name: "screenproof", specifier: "/local/src/eslint/index.ts" }])
  })

  test("screenproofJsxOverride scopes preset rules to TSX/JSX files", () => {
    const scoped = screenproofJsxOverride(oxlint.a11yStrict)
    expect(scoped.plugins).toEqual(["react", "jsx-a11y"])
    expect(scoped.jsPlugins).toEqual([{ name: "screenproof", specifier: "@ontoapp/screenproof/eslint" }])
    expect(scoped.overrides).toHaveLength(1)
    expect(scoped.overrides?.[0]?.files).toEqual(["**/*.{tsx,jsx}"])
    expect(scoped.overrides?.[0]?.rules?.["screenproof/no-unsafe-iframe-sandbox"]).toBe("error")
  })
})

describe("rule visitors", () => {
  test("no-unsafe-iframe-sandbox flags combined tokens across literals, templates, concat, join, and const bindings", () => {
    const rule = rules["no-unsafe-iframe-sandbox"]
    expect(rule).toBeDefined()
    if (!rule) return

    const badNodes: AstNode[] = [
      makeIframe({ type: "Literal", value: "allow-scripts allow-same-origin" }),
      makeIframe({
        type: "JSXExpressionContainer",
        expression: {
          type: "BinaryExpression",
          operator: "+",
          left: { type: "Literal", value: "allow-scripts " },
          right: { type: "Literal", value: "allow-same-origin" },
        },
      }),
      makeIframe({
        type: "JSXExpressionContainer",
        expression: {
          type: "CallExpression",
          callee: {
            type: "MemberExpression",
            computed: false,
            object: {
              type: "ArrayExpression",
              elements: [
                { type: "Literal", value: "allow-scripts" },
                { type: "Literal", value: "allow-same-origin" },
              ],
            },
            property: { type: "Identifier", name: "join" },
          },
          arguments: [{ type: "Literal", value: " " }],
        },
      }),
      {
        type: "VariableDeclaration",
        kind: "const",
        declarations: [
          {
            type: "VariableDeclarator",
            id: { type: "Identifier", name: "BASE" },
            init: { type: "Literal", value: "allow-scripts" },
          },
        ],
      },
      makeIframe({
        type: "JSXExpressionContainer",
        expression: {
          type: "TemplateLiteral",
          quasis: [
            { type: "TemplateElement", value: { cooked: "", raw: "" } },
            { type: "TemplateElement", value: { cooked: " allow-same-origin", raw: " allow-same-origin" } },
          ],
          expressions: [{ type: "Identifier", name: "BASE" }],
        },
      }),
      {
        type: "CallExpression",
        callee: { type: "Identifier", name: "createElement" },
        arguments: [
          { type: "Literal", value: "iframe" },
          {
            type: "ObjectExpression",
            properties: [
              {
                type: "Property",
                key: { type: "Identifier", name: "sandbox" },
                value: { type: "Literal", value: "ALLOW-SCRIPTS ALLOW-SAME-ORIGIN" },
              },
            ],
          },
        ],
      },
    ]
    const reports = runRule(rule, badNodes)
    expect(reports).toHaveLength(5)
    for (const r of reports) expect(r.messageId).toBe("unsafeSandbox")

    const cleanNodes: AstNode[] = [
      makeIframe({ type: "Literal", value: "allow-scripts" }),
      makeIframe({ type: "Literal", value: "allow-same-origin" }),
      makeIframe({
        type: "JSXExpressionContainer",
        expression: {
          type: "ConditionalExpression",
          consequent: { type: "Literal", value: "allow-scripts" },
          alternate: { type: "Literal", value: "allow-same-origin" },
        },
      }),
      {
        type: "JSXOpeningElement",
        name: { type: "JSXIdentifier", name: "iframe" },
        attributes: [{ type: "JSXAttribute", name: { type: "JSXIdentifier", name: "src" }, value: { type: "Literal", value: "https://example.com" } }],
      },
    ]
    expect(runRule(rule, cleanNodes)).toHaveLength(0)
  })

  test("no-dynamic-eval-escape flags escapes outside verified boundaries and respects markers", () => {
    const rule = rules["no-dynamic-eval-escape"]
    expect(rule).toBeDefined()
    if (!rule) return

    const newFn: AstNode = { type: "NewExpression", callee: { type: "Identifier", name: "Function" }, loc: lineLoc(1) }
    const indirectEval: AstNode = {
      type: "CallExpression",
      callee: {
        type: "SequenceExpression",
        expressions: [
          { type: "Literal", value: 0 },
          { type: "Identifier", name: "eval" },
        ],
      },
      loc: lineLoc(4),
    }
    const docWrite: AstNode = {
      type: "CallExpression",
      callee: {
        type: "MemberExpression",
        computed: false,
        object: { type: "Identifier", name: "document" },
        property: { type: "Identifier", name: "write" },
      },
      loc: lineLoc(7),
    }
    const rangeFrag: AstNode = {
      type: "CallExpression",
      callee: {
        type: "MemberExpression",
        computed: false,
        object: { type: "Identifier", name: "range" },
        property: { type: "Identifier", name: "createContextualFragment" },
      },
      loc: lineLoc(10),
    }
    const directEval: AstNode = {
      type: "CallExpression",
      callee: { type: "Identifier", name: "eval" },
      loc: lineLoc(13),
    }

    const reports = runRule(rule, [newFn, indirectEval, docWrite, rangeFrag, directEval])
    expect(reports).toHaveLength(4)
    expect(reports.map((r) => r.data?.kind)).toEqual(["new Function(...)", "indirect eval", "document.write(...)", "Range.createContextualFragment(...)"])

    const comments: AstComment[] = [
      { type: "Line", value: " screenproof verified-boundary(trusted sandbox)", loc: lineLoc(1) },
      { type: "Line", value: " screenproof verified-boundary(empty? no, valid reason)", loc: lineLoc(3) },
      { type: "Line", value: " screenproof verified-boundary(print popup)", loc: lineLoc(6) },
      { type: "Line", value: " screenproof verified-boundary(sanitized fragment)", loc: lineLoc(9) },
    ]
    expect(runRule(rule, [newFn, indirectEval, docWrite, rangeFrag], comments)).toHaveLength(0)

    const emptyBoundary: AstComment[] = [{ type: "Line", value: " screenproof verified-boundary()", loc: lineLoc(1) }]
    expect(runRule(rule, [newFn], emptyBoundary)).toHaveLength(1)
  })

  test("require-deps-intent flags unannotated exhaustive-deps suppressions only", () => {
    const rule = rules["require-deps-intent"]
    expect(rule).toBeDefined()
    if (!rule) return

    const badComments: AstComment[] = [
      { type: "Line", value: " eslint-disable-next-line react-hooks/exhaustive-deps", loc: lineLoc(2) },
      { type: "Line", value: " oxlint-disable-next-line react/exhaustive-deps -- legacy", loc: lineLoc(5) },
      { type: "Block", value: " eslint-disable exhaustive-deps -- screenproof deps-intent() ", loc: lineLoc(8) },
    ]
    expect(runRule(rule, [{ type: "Program" }], badComments)).toHaveLength(3)

    const goodComments: AstComment[] = [
      { type: "Line", value: " eslint-disable-next-line react-hooks/exhaustive-deps -- screenproof deps-intent(run once on mount)", loc: lineLoc(2) },
      { type: "Line", value: " screenproof deps-intent(track id only)", loc: lineLoc(5) },
      { type: "Line", value: " oxlint-disable-next-line react/exhaustive-deps", loc: lineLoc(6) },
      { type: "Line", value: " eslint-disable-next-line no-console", loc: lineLoc(9) },
    ]
    expect(runRule(rule, [{ type: "Program" }], goodComments)).toHaveLength(0)
  })
})
