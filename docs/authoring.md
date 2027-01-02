# Authoring plugins, kernels, and library contracts

Five ways to extend `@ontoapp/screenproof` for your own libraries, internal conventions, or frameworks:

1. Annotate exported functions with JSDoc contract tags (zero plugin code).
2. Write a custom proof rule with `defineRule` and `definePlugin`.
3. Write a Dafny kernel + `FrameworkPlugin` with `@ontoapp/screenproof/frameworks`.
4. Extend an existing built-in framework plugin under `src/frameworks/<name>/`.
5. Ship zero-config plugins via `package.json` and runtime contract helpers from `@ontoapp/screenproof/contracts`.

## 1. Zero-plugin JSDoc contracts

Add tags directly to exported TypeScript or JavaScript functions, hooks, or composables (also read from installed `.d.ts` files in `node_modules`):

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

### Check the input domain of a thrown error

A `//@ ensures` clause with an implication still requires a normal return by default. When a function deliberately throws for certain inputs, state the permitted exception domain separately. For example, this function must return its input for lengths up to and including 64 UTF-16 code units.

```ts
function tooLong(): string {
  throw new RangeError("Text exceeds 64 code units")
}

export function bounded(text: string): string {
  //@ may-throw text.length > 64
  //@ ensures text.length <= 64 ==> \result === text
  if (text.length <= 64) return text
  return tooLong()
}
```

Screenproof checks that every throw satisfies `may-throw` and that every input satisfying the premise of `ensures` returns normally with the promised result. Returning normally on a longer input is permitted. Moving the throw to length 64 fails the proof. A caller must account for a possible throw before relying on the returned value.

The permission form accepts one `may-throw` and one implication in `ensures`. Both input predicates must use primitive arguments, their string lengths, comparisons and Boolean operations. The supported throw helper has a single terminal throw with a side-effect-free operand. A handler, cleanup block or unsupported value use can make verification inconclusive. The CLI prints the restriction under the file verdict and includes it in `exceptionalCompletions` in JSON.

Use `//@ throws-iff` when rejection is mandatory. This contract covers every binary64 input, including NaN and both infinities.

```ts
export function finiteScore(score: number): number {
  //@ throws-iff !Number.isFinite(score)
  //@ ensures \result === score
  //@ ensures Number.isFinite(\result)
  if (!Number.isFinite(score)) throw new RangeError("Expected a finite score")
  return score
}
```

The verifier checks the predicate on the original inputs. True requires a throw. False requires a normal return that satisfies every postcondition. Screenproof checks that the normal domain has a witness. A nullable return is a normal result. The exception contract specifies the control transfer only, so it makes no promise about the error message or class.

Use one exception clause and at least one postcondition. The exact form supports primitive inputs, null checks, string lengths, Boolean operations, comparisons and numeric predicates such as `Number.isFinite`. The direct throw above uses a standard error constructor with a literal argument. An effectful operand or cleanup handler can make the proof inconclusive. In JSON, `exceptionalCompletions[].throwsIff` records the exact predicate.

## 2. Custom proof rules (`defineRule` / `definePlugin`)

Write rules in `screenproof.config.ts` using `ctx.source(...)` (the parsed model of a file in any supported language) or `ctx.parseAst(...)` (TypeScript and JavaScript only) together with `ctx.smt.check(...)` (Z3) or `ctx.bayleaf.prove(...)` (Dafny). Avoid regex or substring matching on raw source text.

### Languages

A rule can read one language or several. Set `languages` on the rule, or on the plugin as the default for its rules:

```ts
import { definePlugin, defineRule } from "@ontoapp/screenproof/authoring"

export default definePlugin({
  name: "design-system",
  version: "1.0.0",
  languages: ["css"], // the default for each rule
  extensions: [".tokens"], // more files for the project scan
  rules: [cssOnlyRule, defineRule({ languages: ["js", "ts", "css"], ...crossLanguageRule })],
})
```

The language ids are `ts`, `js`, `css`, `scss`, `sass`, `html`, `vue`, `svelte`, `prisma` and `sql`. The final extension of a file selects its language: `.tsx` is `ts`, and `.cjs` is `js`.

- The runner calls a rule **once** for a project, not once for each file or language.
- It calls the rule when the project has a file in **at least one** of the listed languages. A rule with `["js", "css"]` also runs in a project without CSS. If the rule needs both, examine `ctx.files({ languages: ["css"] })` first.
- `ctx.files()` lists all files in the languages of the rule, in project order. `ctx.files({ languages })` lists other languages. `ctx.project.files` always has the complete project.
- If the project has no file in a listed language, the rule does not run and the receipt has no claim for it.
- `appliesTo` is optional in `defineRule`. When it is present, it must also accept the project.
- A rule without `languages` runs as `appliesTo` decides, and `ctx.files()` then lists every project file.
- An unknown id or an empty list is an error, because it would silently disable the rule.

The project scan includes the extensions of each language that an active plugin lists, and the plugin's own `extensions`. Each entry is one suffix with a dot, such as `".graphql"`. Ignored, generated and test files stay excluded. A plugin is inactive when the config turns off all its rules.

### Read a file with `ctx.source`

`await ctx.source(path)` parses a file with the parser of its language. Use `switch (source.language)` to get the model:

| `language`          | Model                                                        | Parser                      |
| ------------------- | ------------------------------------------------------------ | --------------------------- |
| `"ts"`, `"js"`      | `ast`, a `PluginAstFile`                                     | tsrs                        |
| `"css"`             | `stylesheet`, with each `@import` and the Tailwind utilities | lightningcss, css-tree      |
| `"scss"`, `"sass"`  | `stylesheet`, compiled, with authored positions              | sass-embedded               |
| `"html"`            | `tree`                                                       | parse5                      |
| `"vue"`, `"svelte"` | `sfc`, with `scripts` and `styles`                           | The compiler of the project |
| `"prisma"`          | `schema`, the complete schema that the file belongs to       | Prisma schema engine        |
| `"sql"`             | `statements` and `tokens`                                    | libpg-query                 |
| `"unavailable"`     | `reason`, and no model                                       |                             |

Each model also has `path`, `text` and `issues`. The rules of one run share each model, so do not change it. A Sass partial has the rules that other stylesheets generate from it, and the receipt states the Sass options as a trust boundary. A parser failure is not cached, and the next call tries again.

Screenproof compiles stylesheets for `ctx.source` in the same way as for its own CSS rules. `ctx.files` returns the paths of the source files, not of compiled files.

- **Tailwind.** A CSS file with Tailwind directives has the utilities for the classes in the HTML, component, JavaScript and TypeScript files of the project. The `tailwindcss` package of the project generates them, and the receipt states this as a trust boundary. If the package is not available, the file has an entry in `issues`.
- **Sass load paths.** Set the `sassLoadPaths` option of the rule to the load paths of the build, as directories below the project root. Declare the option in the `optionsSchema` of the rule, because an unknown option is an error:

```ts
const rule = defineRule({
  // ...
  languages: ["scss"],
  optionsSchema: { type: "object", properties: { sassLoadPaths: { type: "array" } }, additionalProperties: false },
})
// screenproof.config.ts
rules: { "acme/motion": ["error", { sassLoadPaths: ["src/styles"] }] }
```

```ts
for (const path of ctx.files()) {
  const source = await ctx.source(path)
  switch (source.language) {
    case "css":
      for (const { selector, declarations, file, line } of source.stylesheet.rules) lowerRule(selector, declarations, `${file}:${line}`)
      break
    case "js":
    case "ts":
      for (const call of source.ast.findCalls("classList.add")) lowerCall(call)
      break
  }
}
```

**You cannot lose an unread file.** When a source is `"unavailable"` or has `issues`, the runner adds an inconclusive finding at that location and does not record the rule as proved. Report your own inconclusive diagnostic for the file if you have a better message. Then the runner does not add one. A stylesheet that Sass cannot compile has an entry in `issues` with the reason.

A rule still needs a verdict from an engine. Lower what you read to `ctx.smt.check`, `ctx.bayleaf.prove` or an operation of `ctx.check`, and attach the receipt. The [example plugins](../examples/plugins/README.md) show one JavaScript rule, one CSS rule and one cross-language rule.

`defineSourceRule` accepts `languages` too. It gives you the compiler-backed helpers for TypeScript and JavaScript: `calls()` returns a promise, and `context` is the `RuleContext` with `source` and `files`.

To test a plugin, give `runPlugin` from `@ontoapp/screenproof/authoring` a record of paths and texts in any language:

```ts
const receipt = await runPlugin(plugin, { "menu.js": 'menu.classList.add("open")', "menu.css": ".open { display: block }" })
```

If you call `runRules` yourself, pass `source: readSource` in `providers`. Without it, `ctx.source` is always `"unavailable"`.

### Add a language to Screenproof

1. Add one entry to `src/lang/registry.ts` with the id, the extensions, the capabilities and the parser package. The scan, `languages`, `ctx.files` and the plugin fixtures then accept the language. `ctx.source` gives an inconclusive result.
2. Write an adapter over an existing parser in `src/lang/<name>/`. Do not write a parser.
3. Add the model type to `SourceModels` and the adapter to `ADAPTERS` in `src/lang/sources.ts`. `ProjectSource` then has the new case.

Each language keeps the model of its own parser. There is no common syntax tree, so a cross-language rule lowers each model to constraints.

### TypeScript syntax with `ctx.parseAst`

`ctx.parseAst(relPath)` returns a promise of a `PluginAstFile` (or `undefined` when the file is missing). `ctx.source` gives the same object as `ast`. It has:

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
  languages: ["ts", "js"],
  run: async (ctx) => {
    const out = []
    for (const file of ctx.files()) {
      const ast = await ctx.parseAst?.(file)
      if (!ast?.hasImportFrom("@acme/retry")) continue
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
  languages: ["ts", "js"],
  cue: async (ctx) => {
    const files = await Promise.all(ctx.codeFiles.map((file) => ctx.parseAst?.(file)))
    return files.some((ast) => ast?.hasImportFrom("my-framework"))
  },
  verify: async (ctx) => {
    for (const file of ctx.codeFiles) {
      const ast = await ctx.parseAst?.(file)
      if (!ast?.hasImportFrom("my-framework")) continue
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

`cue` can return a boolean or a promise. `languages` and `extensions` work as in section 2: `verify` runs once when the project has a file in at least one language of an enabled rule, and `enabledRuleIds` has only the rules whose languages are present. `defineFrameworkPlugin` gives `cue` and `verify` the same `ctx.source` and `ctx.files`. Because one call serves every rule, an unread file is inconclusive for each enabled rule that reads its language.

A fixture can have files in any language. As in the CLI, `ctx.codeFiles` has only TypeScript and JavaScript. Use `ctx.files` and `ctx.source` for the others.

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
