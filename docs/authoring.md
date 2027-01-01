# Authoring plugins, kernels, and library contracts

Five ways to extend `@ontoapp/screenproof` for your own libraries, internal conventions, or frameworks:

1. Annotate exported functions with JSDoc contract tags (zero plugin code).
2. Write a custom proof rule with `defineRule` and `definePlugin`.
3. Write a Dafny kernel + `FrameworkPlugin` with `@ontoapp/screenproof/frameworks`.
4. Extend an existing built-in framework plugin under `src/frameworks/<name>/`.
5. Ship zero-config plugins via `package.json` and runtime contract helpers from `@ontoapp/screenproof/contracts`.

## 1. Zero-plugin JSDoc contracts

Add tags directly to exported TypeScript functions, hooks, or composables (also read from installed `.d.ts` files in `node_modules`):

| Tag                             | Rule emitted                      | What it verifies                                                                      |
| ------------------------------- | --------------------------------- | ------------------------------------------------------------------------------------- |
| `@screenproof-cleanup`          | `core/jsdoc-cleanup-leak`         | Call sites capture and invoke the returned disposer in cleanup, `finally`, or `using` |
| `@screenproof-no-destructure`   | `core/jsdoc-reactive-destructure` | Call sites do not destructure the reactive return value                               |
| `@screenproof-pure`             | `core/jsdoc-purity-violation`     | Body does not mutate globals or read `Date.now` / `Math.random` / `randomUUID`        |
| `@screenproof-invariant <expr>` | `core/jsdoc-invariant-violation`  | Proves supported linear/boolean invariants with Z3 (`trustBoundary` otherwise)        |

```ts
/**
 * Subscribe to workspace events.
 * @screenproof-cleanup
 */
export function watchWorkspace(id: string): () => void {
  return () => {}
}
```

## 2. Custom proof rules (`defineRule` / `definePlugin`)

Write rules in `screenproof.config.ts` using `ctx.parseAst(...)` (cached TypeScript AST with lazy query helpers, immune to comments and strings) together with `ctx.smt.check(...)` (Z3) or `ctx.bayleaf.prove(...)` (Dafny). Avoid regex or substring matching on raw source text.

`ctx.parseAst(relPath)` returns a `PluginAstFile` (or `undefined` when the file is missing) with:

- `imports` / `exports` — lazily collected top-level declarations (`specifier`, `isTypeOnly`, `defaultName`, `namespaceName`, `named`).
- `hasImportFrom(pkgOrPrefix, opts?)` — exact or `pkg/...` subpath check over real `import` statements only. Returns `false` for empty strings. Matches type-only imports by default; pass `{ includeTypeOnly: false }` to exclude them.
- `findCalls(matcher?)` — filter `CallExpression` and tagged template literal nodes by string (`"db.query"` or `"query"`, matching optional chains like `db?.query(...)`), `RegExp`, or predicate `(call) => boolean`.
- `findJsxElements(tag?)` — filter JSX opening and self-closing elements with an `attributes` map (last wins), `allAttributes` (preserves duplicates), and `hasSpread`.
- `findFunctions()` — find declarations, arrows (including variable, object property, and class field names), function expressions, methods, getters, setters, and constructors (including `isAsync`, `params`, and `body`).
- `lowerCfg(body, classifier)` — lower a function body (`Block | Expression | Statement`) into a bounded symbolic CFG for proof emission. `CfgEvent.event` uses the closed 13-member `CfgEventKind` union: `"auth-check"`, `"db-write"`, `"res-send"`, `"tx-open"`, `"tx-close"`, `"tx-query"`, `"tx-escape"`, `"signal-throw"`, `"catch-swallow"`, `"find-op"`, `"create-op"`, `"upsert-op"`, `"rethrow"`.

Standalone helpers `createPluginAst` (async) and `createPluginAstSync` are exported from `@ontoapp/screenproof`, `@ontoapp/screenproof/plugins`, and `@ontoapp/screenproof/frameworks`. The legacy `ctx.ast(relPath)` remains available for backward compatibility.

```ts
import { defineConfig, definePlugin, defineRule, presets } from "@ontoapp/screenproof"

const retryFloorRule = defineRule({
  id: "custom/retry-floor-positive",
  title: "Retry backoff base must stay strictly positive",
  category: "correctness",
  preset: presets.recommended,
  defaultSeverity: "error",
  proofLevel: "smt-proved",
  trustBoundary: "Checks literal baseMs arguments passed to configureRetry().",
  needs: ["ast", "smt"],
  appliesTo: (project) => project.files.some((f) => /\.[cm]?[jt]sx?$/.test(f)),
  run: async (ctx) => {
    const out = []
    for (const file of ctx.project.files) {
      const ast = ctx.parseAst?.(file)
      if (!ast || !ast.hasImportFrom("@acme/retry")) continue
      for (const call of ast.findCalls("configureRetry")) {
        const arg = call.args[0]
        if (!arg || !ast.ts.isObjectLiteralExpression(arg)) continue
        const prop = arg.properties.find((p) => ast.ts.isPropertyAssignment(p) && p.name.getText(ast.sourceFile) === "baseMs")
        if (!prop || !ast.ts.isPropertyAssignment(prop)) continue
        const literal = ast.textOf(ast.unwrap(prop.initializer))
        if (!/^-?\d+$/.test(literal)) continue
        const smt = `(set-logic QF_LIA)\n(declare-const base Int)\n(assert (= base ${literal}))\n(assert (not (> base 0)))\n(check-sat)`
        const res = await ctx.smt.check(smt, { logic: "QF_LIA" })
        if (res.status === "sat") {
          out.push({
            ruleId: ctx.ruleId,
            severity: "error" as const,
            location: `${file}:${call.line}`,
            message: `Retry baseMs=${literal} violates strictly positive backoff.`,
            proofLevel: "smt-proved" as const,
            ...(res.receipt ? { receipt: res.receipt } : {}),
          })
        }
      }
    }
    return out
  },
})

export default defineConfig({
  extends: [presets.recommended],
  plugins: [definePlugin({ name: "custom", version: "1.0.0", rules: [retryFloorRule] })],
})
```

## 3. Dafny kernel + `FrameworkPlugin`

Use `@ontoapp/screenproof/frameworks` to ship a custom framework plugin backed by a verified `.dfy` kernel:

1. **Write the kernel** (e.g. `specs/MyFrameworkKernel.dfy`): model states, predicates, and proved lemmas. Zero `assume`, `{:axiom}`, bodyless declarations, `requires false`, `assert false`, or trivial postconditions — `checkDafnyVacuity` rejects vacuous specs.
2. **Extract obligations** from TypeScript/SFC ASTs and compose them against the kernel using `composeWithKernel`.
3. **Define the plugin** with `defineFrameworkPlugin` and verify it with `testFrameworkPlugin`:

```ts
import { composeWithKernel, defineFrameworkPlugin, testFrameworkPlugin } from "@ontoapp/screenproof/frameworks"

export const myFrameworkPlugin = defineFrameworkPlugin({
  id: "my-framework",
  displayName: "My Framework",
  phase: "extract",
  packages: ["my-framework"],
  kernels: [{ id: "my-framework/Kernel", moduleName: "MyFrameworkKernel", specPath: "specs/MyFrameworkKernel.dfy" }],
  rules: [
    {
      id: "my-framework/leak",
      pack: "framework/my-framework",
      category: "correctness",
      severity: "error",
      proofLevel: "smt-proved",
      needs: ["ast", "bayleaf"],
      title: "Missing cleanup",
      remediation: "Return a disposer.",
    },
  ],
  cue: (ctx) => ctx.codeFiles.some((f) => ctx.parseAst?.(f)?.hasImportFrom("my-framework") ?? false),
  verify: async (ctx) => {
    for (const file of ctx.codeFiles) {
      const ast = ctx.parseAst?.(file)
      if (!ast || !ast.hasImportFrom("my-framework")) continue
      const jsx = ast.findJsxElements(/^MyWidget/)
      for (const fn of ast.findFunctions()) {
        if (!fn.body || !ast.ts.isBlock(fn.body)) continue
        const cfg = ast.lowerCfg(fn.body, {
          classifyNode: (ts, sf, node) =>
            ts.isCallExpression(node) && node.expression.getText(sf) === "openResource"
              ? [{ kind: "event", event: "tx-open", line: ast.lineOf(node), label: "openResource()" }]
              : [],
        })
        if (cfg.stmts.length === 0 && jsx.length === 0) continue
        const res = await composeWithKernel({
          kernelId: "my-framework/Kernel",
          userModuleName: "Check",
          userModuleSource: "module Check { /* emitted from cfg */ }",
          ...(ctx.cache ? { cache: ctx.cache } : {}),
        })
        if (!res.ok) return { findings: [], proved: [], trustBoundary: [] }
      }
    }
    return { findings: [], proved: [], trustBoundary: [] }
  },
})

await testFrameworkPlugin(myFrameworkPlugin, {
  positive: [{ name: "catches leak", files: [{ path: "app.ts", code: "..." }], expectedRuleIds: ["my-framework/leak"] }],
  negative: [{ name: "passes clean", files: [{ path: "clean.ts", code: "..." }] }],
})
```

`testFrameworkPlugin` checks kernel vacuity, runs the prover on every declared kernel, verifies positive fixtures fire expected rules with clean counterexamples (no `DafnyDt!`/`poly!` noise), and verifies negative fixtures produce zero findings.

## 4. Extending an existing built-in framework

To add a rule to an existing plugin (e.g. `react`, `vue`, `nextjs`, `http`, `db`, or `prisma`):

1. Add or update the obligation in `specs/frameworks/<name>/<Kernel>.dfy`.
2. Extract the check in `src/frameworks/<name>/extract.ts` and compose it in `compose.ts`.
3. Add the rule entry to `src/frameworks/<name>/plugin.ts`.
4. Add a minimal fixture under `examples/<name>/` and positive + negative tests in `test/framework-<name>.test.ts`.
5. Run `bun run verify:frameworks && bun run verify:drift --offline --run-tests`.

## 5. `package.json` auto-discovery and runtime contracts

Publish a plugin from any npm package so consumers get checks with zero config:

```json
{
  "name": "my-ui-lib",
  "screenproof": "./dist/screenproof-plugin.js",
  "exports": {
    "./screenproof": "./dist/screenproof-plugin.js"
  }
}
```

When an app runs `screenproof check`, Screenproof loads `"screenproof"` (or `exports["./screenproof"]`) from installed dependencies automatically (disable with `"autoDiscoverPlugins": false`). Path escapes and symlink escapes are rejected.

For framework-agnostic runtime conformance tests, import from `@ontoapp/screenproof/contracts` (browser-safe, zero `node:*` imports):

- `verifyStoreContract({ store, triggerUpdate })` — snapshot stability, tear freedom, subscribe/unsubscribe idempotency.
- `verifyReducerContract({ reducer, initial, messages, invariant })` — purity, determinism, invariant preservation, clone-free no-ops.
- `verifySignalContract({ createGraph, values })` — glitch-free diamond propagation and disposal completeness.
