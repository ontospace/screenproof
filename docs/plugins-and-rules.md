# Plugins and rules

Extend Screenproof with declarative plugins and rules built on `@ontoapp/screenproof`. Built-in packs are exported from `@ontoapp/screenproof/plugins`.

## Define a rule

Use `defineRule` to declare rule metadata, required engines, option schema, applicability, and runner logic.

```ts
import { definePlugin, defineRule, presets } from "@ontoapp/screenproof"

const noTodoRule = defineRule<{ readonly allowPrefix?: string }>({
  id: "custom/no-todo-marker",
  title: "Reject unresolved TODO markers in UI modules",
  category: "policy",
  preset: presets.recommended,
  defaultSeverity: "warn",
  proofLevel: "static-ir-proved",
  trustBoundary: "Checks literal source text only.",
  needs: ["ast"],
  optionsSchema: {
    type: "object",
    properties: {
      allowPrefix: { type: "string" },
    },
    additionalProperties: false,
  },
  appliesTo: (project) => project.files.some((f) => f.endsWith(".tsx")),
  run: (ctx, options) => {
    const diags = []
    for (const file of ctx.project.files) {
      if (!file.endsWith(".tsx")) continue
      const parsed = ctx.ast(file) as { readonly source: string }
      if (parsed.source.includes("TODO") && (!options.allowPrefix || !parsed.source.includes(options.allowPrefix))) {
        diags.push({
          ruleId: ctx.ruleId,
          severity: "warn" as const,
          location: file,
          message: "Remove unresolved TODO marker before shipping.",
          proofLevel: "static-ir-proved" as const,
        })
      }
    }
    return diags
  },
})

export const customPlugin = definePlugin({
  name: "custom",
  version: "1.0.0",
  rules: [noTodoRule],
})
```

Register `customPlugin` in `screenproof.config.ts`:

```ts
import { defineConfig, presets } from "@ontoapp/screenproof"
import { customPlugin } from "./screenproof-custom-plugin"

export default defineConfig({
  extends: [presets.recommended],
  plugins: [customPlugin],
})
```

## Declared engine needs

Every rule lists its required engines in `needs`. Calling an undeclared engine method on `ctx` throws an error at runtime.

Valid `EngineNeed` values:

- `"ast"` — `ctx.ast(relPath)` (cached and shallow-frozen)
- `"hir"` — `ctx.hir(relPath)` (cached and shallow-frozen)
- `"view-ir"` — `ctx.viewIr(relPath)` (cached and shallow-frozen)
- `"smt"` — `ctx.smt.check(smt2, opts?)` (memoized by FNV-1a digest of logic, timeout, seed, solver tag, and query)
- `"bayleaf"` — `ctx.bayleaf.prove(dfySource, opts?)` (mints an unforgeable `EngineReceipt` on `verified` or `proved`)
- `"interval"` — `ctx.interval.verify(label, ok, assertionCount)`
- `"model-checker"` — `ctx.modelChecker.record(label, assertionCount, status?)`
- `"browser"` — `ctx.browser` (present only when a browser provider is supplied)

`ctx.dfa.record(label, assertionCount)` records DFA checker receipts without external solver calls.

## Option schemas

`optionsSchema` uses a zero-dependency JSON-Schema subset:

- Property types: `"boolean"`, `"number"`, `"string"`, `"array"`, `"object"`.
- Constraints: `min`, `max`, `enum`, `required`, and `additionalProperties`.

`validateRuleOptions(schema, options)` returns string errors for missing required keys, wrong types, out-of-bounds numbers, invalid enum values, and unknown keys when `additionalProperties` is `false`.

## Running rules programmatically

```ts
import { runRules } from "@ontoapp/screenproof"
import { createVerifyProviders } from "@ontoapp/screenproof/verify"

const receipt = await runRules({
  target: "web-app",
  project: {
    rootDir: process.cwd(),
    files: ["src/App.tsx"],
    readFile: (relPath) => /* read UTF-8 text */,
  },
  config: { extends: ["recommended"], plugins: [customPlugin] },
  builtInPlugins: [],
  providers: createVerifyProviders(),
})
```

See [Proof levels](./proof-levels.md) for how `runRules` enforces `EngineReceipt` tokens.
