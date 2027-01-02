# AGENTS.md

Formal verification for the rest of us. Guide for coding agents working in this repository or running `@ontoapp/screenproof` against another project.

## Working in this repo

### Formal verification comes first

**Do the lowering.** This rule applies to every verifier, framework, plugin, adapter, and path that produces a claim or finding. A passing test, a solver call, or an existing shortcut in the codebase does not excuse an unsound result.

1. **State the property.** Identify the inputs, assumptions, reachable behaviors, and violation condition. Trace one real input from source through the model and the engine to the public result.
2. **Model the program.** Use the language's AST or parsed model (`src/lang/`) to locate candidates and lower expressions, bindings, and control flow. Resolve symbols and aliases. Preserve relevant branches, exits, side effects, mutation, and async ordering. Reuse the shared [TypeScript data flow](./src/verify/ts-dataflow/index.ts) where applicable. A matching name, a guard somewhere in the file, or a nearby cleanup call proves nothing about the path to a use.
3. **Preserve runtime semantics.** Justify each abstraction. Before modeling JavaScript `number` as mathematical integers, establish that inputs and intermediate results are safe integers and each operation agrees with JavaScript. Account for fractions, rounding, NaN, infinities, and signed zero where relevant. Preserve object identity for `===`. Two separately allocated arrays with equal contents compare unequal.
4. **Let the engine decide.** Lower the actual constraints or transitions into Dafny with Bayleaf, Z3, explicit or DPOR model checking, DBM timed automata, a CFG fixed point, or an interval or automata solver. For framework proofs, compose the extracted program with its kernel via [kernel-compose.ts](./src/verify/kernel-compose.ts). A proof of the kernel alone says nothing about a user's code.
5. **Report only what ran.** Bind evidence to the exact input, property, assumptions, and bounds. Check for contradictory preconditions and vacuous proofs. Require every necessary obligation to succeed before claiming the whole property. Distinguish a bounded search, a runtime observation, a static analysis, and a solver proof. Keep the API, CLI, receipts, catalog, and docs consistent.

### Shortcuts that block acceptance

- Keep syntax-only rules in `src/eslint/`. Never compute a verdict with AST patterns, regexes, filenames, or fixture strings and pass it to a solver as a Boolean, constant assertion, or preselected trace. Never attach a proof level from an unrelated or trivial query.
- For example, `assert(hasGuard)` with a Boolean from an AST search is a shortcut. For division safety, lower the branch conditions and all writes that can reach the division. Ask whether a feasible path allows the divisor to be zero. A write through an alias can invalidate an earlier guard.
- Never skip a difficult case, assume the conclusion, silently drop a path, or treat a missing model, timeout, unsupported construct, or zero exit code as proof. Report incomplete analysis as inconclusive with the specific reason. Keep it out of `proved`.
- An inconclusive result prevents a false claim. **It does not finish a requested implementation.** Extend the model for the requested cases. Do not replace the work with a weaker label, a narrower detector, a new ignore, a baseline, a disabled test, or a change to the advertised scope.

### Evidence required for a verifier change

- Add a failing regression through the public entry point. Pair it with a safe case that must still succeed. Change behavior while keeping similar syntax, then preserve behavior while changing names or syntax. Check the exact verdict, proof level, subject, and relevant witness. A test that accepts either a proof or an inconclusive result cannot establish support.
- Inspect the generated constraints, graph, or transitions. Show which fact changes the verdict. Replay concrete counterexamples against the original semantics in a controlled fixture. For example, a loop with a conditional increment must account for the path that skips it.
- Test an unsupported case and an interrupted or unavailable engine where applicable. Check that a successful sibling cannot hide the missing result. Run the relevant real engine with a cold cache. Mocks alone cannot establish correctness.
- In the handoff, name the lowering and decision procedure, show the paired results, and state remaining bounds or unsupported behavior. If the requested property still lacks evidence, report the gap and keep working.

### Tooling

- Package manager and runtime: `bun` (`>= 1.4.0`), Node (`>= 22.5.0`). Use `bun` and `bunx`, not `npm`, `npx`, or `pnpm`.
- Formatter: `oxfmt` (`bun run format`, `bun run format:check`).
- Linter: `oxlint` (`bun run lint`, type-aware, warnings denied).
- Type checker: `tsrs` (`bun run typecheck`).
- Run `mise install` and `bun install` to install the Git hooks in `hk.pkl`. Before a commit, hk formats staged files with oxfmt and runs type-aware oxlint with warnings denied. It also checks file sizes and source extensions. After a merge, hk runs `bun install --frozen-lockfile`.

### Commands

| Command                        | Purpose                                                                         |
| ------------------------------ | ------------------------------------------------------------------------------- |
| `bun run format`               | Format files with `oxfmt`                                                       |
| `bun run format:check`         | Check formatting without writing                                                |
| `bun run lint`                 | Run type-aware `oxlint` with warnings denied and unused directives reported     |
| `bun run typecheck`            | Run `tsrs --noEmit -p tsconfig.json`                                            |
| `bun run loc:check`            | Check that source and script files stay at or under 500 lines                   |
| `bun run check:ts-lemmascript` | Block `.js`, `.jsx`, `.mjs`, and `.cjs` files under `src/` and `scripts/`       |
| `bun run check:parsers`        | Fail when `src/` adds a hand-written custom parser outside the allow-list       |
| `bun run verify`               | Self-verify `src/` with Screenproof and prove `specs/` with Bayleaf             |
| `bun run build`                | Build `dist/` bundles and type declarations                                     |
| `bun run test`                 | Run `bun test test`                                                             |
| `bun run pack:check`           | Pack the tarball and verify exports, types, CLI, and Oxlint plugin in `/tmp`    |
| `bun run check:docs`           | Validate links in `README.md`, `AGENTS.md`, `docs/`, `skill/`, and brand assets |
| `bun run check:full`           | Run the full local pipeline (`scripts/check.ts`)                                |

### Verification and file rules

- Source and script files use TypeScript only. Do not add `.js`, `.jsx`, `.mjs`, or `.cjs` files under `src/` or `scripts/`.
- Keep every file under `src/` and `scripts/` at or under 500 lines (`bun run loc:check`).
- Screenproof verifies itself natively with `bun run verify` (zero-annotation auto-proofs, native `//@` / `@screenproof-*` contracts, and 26 Dafny kernels (1 core + 25 frameworks)). No `// lemmascript-exempt` headers or `LemmaScript-files.txt` are used.
- Prove contracts with Bayleaf only (`bun run verify` or `BAYLEAF_PATH=/path/to/bayleaf bun run verify`). Never use .NET Dafny.
- Never use `git stash` in a shared checkout.

### Key paths

- `src/lang/` — Language registry ([`registry.ts`](./src/lang/registry.ts)), lazy `ctx.source` adapters ([`sources.ts`](./src/lang/sources.ts)), and parser wrappers for TypeScript/JavaScript (`tsrs` async), CSS (`lightningcss` + `css-tree`), SCSS/Sass (`sass-embedded`), Tailwind (`tailwindcss`), HTML (`parse5`), Vue (`@vue/compiler-sfc`), Svelte (`svelte/compiler`), Prisma (`@prisma/prisma-schema-wasm`), and SQL (`libpg-query`).
- `src/plugins/` — Built-in rule packs (9 packs, including `css.ts` with 14 stylesheet-only and `css-markup.ts` with 10 markup/cross-language `css/*` rules).
- `src/check/` — Portable checkers (`statechart/`, `layout/`, `focus/`, `color/`, `i18n/`, `routing/`, `protocol/`, `sanitizer/`, `headers/`, and more). `src/check/statechart/` is canonical; `src/statechart/` only re-exports it.
- `src/verify/` — Node/Bun verifiers, AST-to-HIR lowering, Dafny emission, Bayleaf/Z3 providers, shared AST utilities ([`ast-utils.ts`](./src/verify/ast-utils.ts)), and `verifyProject`.
- `src/verify/deep/` — 5 deep verification suites (`react-tree/`, `concurrency/`, `security/`, `systems/`, `jank/`) plus live CDP CEGAR ([`cegar.ts`](./src/verify/deep/cegar.ts)).
- [`src/verify/cache.ts`](./src/verify/cache.ts) — Content-addressed VC cache stored out-of-repo under `$XDG_CACHE_HOME/screenproof/<hash>` or `os.tmpdir()/screenproof-cache/<hash>` (override with `--cache-dir` or disable with `--no-cache`).
- `src/browser/` — Pure-CDP launcher (`blood-browser` and Chromium), geometry oracle, live probes, [`jank-oracle.ts`](./src/browser/jank-oracle.ts), crawler, and HTML report emitter.
- `src/eslint/` — ESLint 9 flat plugin and Oxlint `jsPlugins` presets.
- `src/bin/` — `screenproof` CLI ([`cli-args.ts`](./src/bin/cli-args.ts), [`commands-doctor.ts`](./src/bin/commands-doctor.ts), [`commands-verify.ts`](./src/bin/commands-verify.ts), [`commands-extra.ts`](./src/bin/commands-extra.ts), [`format.ts`](./src/bin/format.ts), [`format-sarif.ts`](./src/bin/format-sarif.ts), [`catalog.ts`](./src/bin/catalog.ts), [`catalog-extra.ts`](./src/bin/catalog-extra.ts), [`skill-loader.ts`](./src/bin/skill-loader.ts)).
- `src/react/`, `src/expo/`, `src/effect/`, `src/bundler/` — Framework and bundler adapters.
- `src/frameworks/` — Modular framework plugin registry ([`types.ts`](./src/frameworks/types.ts), [`registry.ts`](./src/frameworks/registry.ts), [`index.ts`](./src/frameworks/index.ts), [`sdk.ts`](./src/frameworks/sdk.ts)) and 13 per-framework plugins (`react/`, `expo/`, `vue/`, `svelte/`, `solid/`, `angular/`, `nextjs/`, `http/`, `db/`, `prisma/`, `effect/`, `web/`, `node/`) backed by 26 Dafny kernels (1 core + 25 frameworks) under `specs/`. Adding a new framework requires one folder under `src/frameworks/<name>/` and one entry in `BUILTIN_FRAMEWORK_PLUGINS`.
- `assets/` — Brand SVGs and PNGs ([`mark.svg`](./assets/mark.svg), [`logo-light.svg`](./assets/logo-light.svg), [`logo-dark.svg`](./assets/logo-dark.svg), [`logo-light.png`](./assets/logo-light.png), [`logo-dark.png`](./assets/logo-dark.png), [`icon.png`](./assets/icon.png), [`social-card.png`](./assets/social-card.png)).
- `docs/` — User documentation ([cli.md](./docs/cli.md), [frameworks.md](./docs/frameworks.md), [engines.md](./docs/engines.md), [authoring.md](./docs/authoring.md), [integrations.md](./docs/integrations.md), [migration-2.3.md](./docs/migration-2.3.md)).
- `skill/` — Bundled agent reference loaded by `screenproof skill` (15 topics).

## Running Screenproof on a project

### Common commands

```sh
# Check TypeScript, JavaScript, CSS, SCSS/Sass, and Tailwind (uses screenproof.config.* if present, else recommended rules)
bunx screenproof check src/

# Library mode, watch loop, incremental git scope, baseline, or CI strict/SARIF
bunx screenproof check src/ --library
bunx screenproof check src/ --watch
bunx screenproof check src/ --profile fast --changed --quiet
bunx screenproof check src/ --update-baseline screenproof.baseline.json
bunx screenproof check . --profile strict --strict --baseline screenproof.baseline.json --format sarif --receipt receipt.md

# Preview or apply safe auto-fixes
bunx screenproof check src/ --fix --dry-run
bunx screenproof check src/ --fix --diff

# Verify environment (runtime, z3, bayleaf, compiler, browsers, config)
bunx screenproof doctor --json

# Crawl an explicit running dev server URL (never guess ports)
bunx screenproof crawl http://127.0.0.1:3000 --engine auto

# Prove flat-export UI machines (init/update/invariant)
bunx screenproof prove src/

# Fuzz a machine that exports messageGenerators, generateMessage, or sampleMessages
bunx screenproof fuzz src/machine.ts --runs 1000 --seed 1337 --twice

# Inspect rules, explain one rule, scaffold config/agents/CI, or read bundled guidance
bunx screenproof init
bunx screenproof init --agents
bunx screenproof init --ci
bunx screenproof rules --profile all --agent
bunx screenproof explain core/statechart
bunx screenproof skill [react|expo|vue|svelte|solid|angular|nextjs|http|db|prisma|effect|pillars|browser|prove|ci]
```

### Exit codes

- `0`: The configured checks passed. Inspect the receipt for inconclusive items and the claims that were actually proved.
- `1`: Verification failure, warnings under `--strict` or `--max-warnings`, invariant counterexample, geometry failure, or added statechart dead end.
- `2`: Usage error, invalid flag or config, unknown rule or topic, or missing Chromium under `--strict`.
- `3`: A security check that fails closed was inconclusive, or an inconclusive check, timeout, or cap triggered `--strict`.
- `130`: Cancelled by `SIGINT` or `SIGTERM`.

### Package subpaths

- `@ontoapp/screenproof` — Machine binding, config/plugin builders, `runRules`, receipts, predicates.
- `@ontoapp/screenproof/check` — Portable checkers (`statechart`, `layout`, `focus`, `color`, `i18n`, `routing`, `protocol`, `sanitizer`, `headers`, and more).
- `@ontoapp/screenproof/testing` — `fuzzUiMachine`, replay tokens, `exploreRaces`, fault doubles, matchers.
- `@ontoapp/screenproof/verify` — Node/Bun source proving, Z3/Bayleaf providers, 5 deep suites, CEGAR (`confirmWitnessInBrowser`, `refineFindingsWithBrowser`), `auditPageJank`, `verifyProject`.
- `@ontoapp/screenproof/browser` — CDP launcher, geometry/reflow/focus/CLS/header/jank oracles, crawler, HTML reports.
- `@ontoapp/screenproof/plugins` — Built-in rule packs (`ALL_BUILTIN_PLUGINS`).
- `@ontoapp/screenproof/eslint` — ESLint 9 flat configs and Oxlint `jsPlugins` presets (`withScreenproof`, `screenproofJsxOverride`).
- `@ontoapp/screenproof/frameworks` — Framework plugin builders, kernel composition, and plugin test harness (`defineFrameworkPlugin`, `composeWithKernel`, `testFrameworkPlugin`).
- `@ontoapp/screenproof/contracts` — Bounded runtime conformance helpers (`verifyStoreContract`, `verifyReducerContract`, `verifySignalContract`).
- `@ontoapp/screenproof/react`, `./expo`, `./effect`, `./bundler` — Framework and bundler adapters.
- `@ontoapp/screenproof/schema.json` — JSON Schema for `screenproof.config.json` ([`screenproof.config.schema.json`](./screenproof.config.schema.json)).
- `@ontoapp/screenproof/AGENTS.md`, `./README.md`, `./package.json` — Metadata exports.

## Docs index

- [README](./README.md)
- [CLI, configuration, and presets](./docs/cli.md)
- [Frameworks and verified kernels](./docs/frameworks.md)
- [Engines, proof levels, and browser oracle](./docs/engines.md)
- [Authoring plugins, kernels, and library contracts](./docs/authoring.md)
- [Integrations (ESLint/Oxlint, bundlers, CI)](./docs/integrations.md)
- [Migrating to 2.3.0](./docs/migration-2.3.md)
