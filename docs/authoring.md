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
  // ...
}
```

## 2. Custom proof rules (`defineRule` / `definePlugin`)

Write rules in `screenproof.config.ts` using `ctx.smt.check(...)` (Z3) or `ctx.bayleaf.prove(...)` (Dafny):

```ts
import { defineConfig, definePlugin, defineRule, presets } from "@ontoapp/screenproof"

const retryFloorRule = defineRule({
  id: "custom/retry-floor-positive",
  title: "Retry backoff base must stay strictly positive",
  category: "correctness",
  preset: presets.recommended,
  defaultSeverity: "error",
  proofLevel: "smt-proved",
  trustBoundary: "Checks literal retry baseMs assignments inside retry config files.",
  needs: ["smt"],
  appliesTo: (project) => project.files.some((f) => f.includes("retry")),
  run: async (ctx) => {
    const out = []
    for (const file of ctx.project.files) {
      if (!file.includes("retry")) continue
      const src = ctx.project.readFile(file) ?? ""
      const m = /baseMs\s*:\s*(-?\d+)/.exec(src)
      if (!m) continue
      const smt = `(set-logic QF_LIA)\n(declare-const base Int)\n(assert (= base ${m[1]}))\n(assert (not (> base 0)))\n(check-sat)`
      const res = await ctx.smt.check(smt, { logic: "QF_LIA" })
      if (res.status === "sat") {
        out.push({
          ruleId: ctx.ruleId,
          severity: "error" as const,
          location: file,
          message: `Retry baseMs=${m[1]} can violate strictly positive backoff.`,
          proofLevel: "smt-proved" as const,
          ...(res.receipt ? { receipt: res.receipt } : {}),
        })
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
  cue: (ctx) => ctx.codeFiles.some((f) => f.code.includes("my-framework")),
  verify: async (ctx) => {
    const res = await composeWithKernel({
      kernelId: "my-framework/Kernel",
      userModuleName: "Check",
      userModuleSource: "module Check { /* extracted obligation */ }",
      ...(ctx.cache ? { cache: ctx.cache } : {}),
    })
    return { findings: [], proved: [], trustBoundary: res.ok ? [] : [] }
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
4. Add a minimal fixture under `example-bugs/<name>/` and positive + negative tests in `test/framework-<name>.test.ts`.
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
