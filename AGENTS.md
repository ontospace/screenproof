# AGENTS.md

Guide for coding agents working in this repository or running `@ontoapp/screenproof` against another project.

## Working in this repo

### Tooling

- Package manager and runtime: `bun` (`>= 1.4.0`), Node (`>= 22.5.0`). Use `bun` and `bunx`, not `npm`, `npx`, or `pnpm`.
- Formatter: `oxfmt` (`bun run format`, `bun run format:check`).
- Linter: `oxlint` (`bun run lint`, type-aware, warnings denied).
- Type checker: `tsrs` (`bun run typecheck`).
- Git hooks: `hk` (`hk.pkl`) runs `bun scripts/pre-commit.ts` on commit and `bun install --frozen-lockfile` after merge.

### Commands

| Command                        | Purpose                                                                         |
| ------------------------------ | ------------------------------------------------------------------------------- |
| `bun run format`               | Format files with `oxfmt`                                                       |
| `bun run format:check`         | Check formatting without writing                                                |
| `bun run lint`                 | Run type-aware `oxlint` with warnings denied and unused directives reported     |
| `bun run typecheck`            | Run `tsrs --noEmit -p tsconfig.json`                                            |
| `bun run loc:check`            | Check that source and script files stay at or under 500 lines                   |
| `bun run check:ts-lemmascript` | Block `.js`, `.jsx`, `.mjs`, and `.cjs` files under `src/` and `scripts/`       |
| `bun run proof:check`          | Validate `LemmaScript-files.txt` order, contracts, and exemption headers        |
| `bun run verify`               | Run Bayleaf proofs on `LemmaScript-files.txt` (requires `lsc` and `bayleaf`)    |
| `bun run proof:mutation`       | Run proof mutation checks (requires native `bayleaf`)                           |
| `bun run build`                | Build `dist/` bundles and type declarations                                     |
| `bun run test`                 | Run `bun test test`                                                             |
| `bun run pack:check`           | Pack the tarball and verify exports, types, CLI, and Oxlint plugin in `/tmp`    |
| `bun run check:docs`           | Validate links in `README.md`, `AGENTS.md`, `docs/`, `skill/`, and brand assets |
| `bun run check:full`           | Run the full local pipeline (`scripts/check.ts`)                                |

### LemmaScript and file rules

- Source and script files use TypeScript only. Do not add `.js`, `.jsx`, `.mjs`, or `.cjs` files under `src/` or `scripts/`.
- Keep every file under `src/` and `scripts/` at or under 500 lines (`bun run loc:check`).
- Every `.ts` or `.tsx` file under `src/` and `scripts/` (excluding `.d.ts` and `fixtures/`) must either:
  - Be listed in `LemmaScript-files.txt` in sorted order with `//@` contracts and no `//@ assume` or `//@ verify`, or
  - Have `// lemmascript-exempt(<category>): <reason>` in its first 10 lines. Valid categories: `ui-render`, `io-adapter`, `framework-route`, `build-script`, `test-harness`, `vendored`. Keep exempt functions at three branch points or fewer.
- Prove contracts with Bayleaf only (`bun run verify` or `BAYLEAF_PATH=/path/to/bayleaf bun run verify`). Never use .NET Dafny.
- Never use `git stash` in a shared checkout.

### Formal verification rule

- Verifiers under `src/verify/` and `src/check/` must perform real formal verification: lower user code into Bayleaf/Dafny (composed with `specs/frameworks/` kernels via `src/verify/kernel-compose.ts`), Z3 SMT, explicit/DPOR model checking, DBM timed automata, CFG fixed-point lattices, or interval/automata solvers.
- Never ship pure AST or regex matchers as formal verification in `src/verify/`. Pure syntactic checks belong exclusively in `src/eslint/`.

### Key paths (v1.2.0 layout)

- `src/plugins/` — Built-in rule packs (50 rules across 7 packs).
- `src/check/` — Portable checkers (`statechart/`, `layout/`, `focus/`, `color/`, `i18n/`, `routing/`, `protocol/`, `sanitizer/`, `headers/`, and more). `src/check/statechart/` is canonical; `src/statechart/` only re-exports it.
- `src/verify/` — Node/Bun verifiers, AST-to-HIR lowering, Dafny emission, Bayleaf/Z3 providers, shared AST utilities (`src/verify/ast-utils.ts`), and `verifyProject`.
- `src/verify/deep/` — 5 deep verification suites (`react-tree/`, `concurrency/`, `security/`, `systems/`, `jank/`) plus live CDP CEGAR (`cegar.ts`).
- `src/verify/cache.ts` — Content-addressed VC cache stored out-of-repo under `$XDG_CACHE_HOME/screenproof/<hash>` or `os.tmpdir()/screenproof-cache/<hash>` (override with `--cache-dir` or disable with `--no-cache`).
- `src/browser/` — Pure-CDP launcher (`blood-browser` and Chromium), geometry oracle, live probes, `jank-oracle.ts`, crawler, and HTML report emitter.
- `src/eslint/` — ESLint 9 flat plugin and Oxlint `jsPlugins` presets.
- `src/bin/` — `screenproof` CLI (`cli-args.ts`, `commands-doctor.ts`, `commands-verify.ts`, `commands-extra.ts`, `format.ts`, `format-sarif.ts`, `catalog.ts`, `catalog-extra.ts`).
- `src/react/`, `src/expo/`, `src/effect/`, `src/exact/`, `src/bundler/` — Framework and bundler adapters.
- `src/frameworks/` — Modular framework plugin registry (`types.ts`, `registry.ts`, `index.ts`) and per-framework plugins (`react/`, `effect/`, `expo/`, `exact/`). Adding a new framework requires one folder under `src/frameworks/<name>/` and one entry in `BUILTIN_FRAMEWORK_PLUGINS`.
- `assets/` — Brand SVGs and PNGs (`mark.svg`, `logo-light.svg`, `logo-dark.svg`, `logo-light.png`, `logo-dark.png`, `icon.png`, `social-card.png`).
- `docs/` — User documentation (including `deep-verification.md` and `bundler.md`).
- `skill/` — Bundled agent reference loaded by `screenproof skill`.

## Running Screenproof on a project

### Common commands

```sh
# Check source files (uses screenproof.config.* if present, else recommended rules)
bunx screenproof check src/

# Fast edit loop, incremental git scope, baseline, or CI strict/SARIF
bunx screenproof check src/ --profile fast --changed --quiet
bunx screenproof check src/ --update-baseline screenproof.baseline.json
bunx screenproof check . --profile strict --strict --baseline screenproof.baseline.json --format sarif --receipt receipt.md

# Preview or apply safe auto-fixes
bunx screenproof check src/ --fix --dry-run

# Verify environment (runtime, z3, bayleaf, typescript, browsers, config)
bunx screenproof doctor --json

# Crawl an explicit running dev server URL (never guess ports)
bunx screenproof crawl http://127.0.0.1:3000 --engine auto

# Prove flat-export UI machines (init/update/invariant)
bunx screenproof prove src/

# Fuzz a machine that exports messageGenerators, generateMessage, or sampleMessages
bunx screenproof fuzz src/machine.ts --runs 1000 --seed 1337 --twice

# Inspect rules, explain one rule, scaffold config, or read bundled guidance
bunx screenproof init
bunx screenproof rules --profile all --agent
bunx screenproof explain core/statechart
bunx screenproof skill [react|expo|effect|exact|pillars|browser|prove|ci]
```

### Exit codes

- `0`: Pass (or non-strict inconclusive warning recorded in receipt).
- `1`: Verification failure, warnings under `--strict` or `--max-warnings`, invariant counterexample, geometry failure, or added statechart dead end.
- `2`: Usage error, invalid flag or config, unknown rule or topic, or missing Chromium under `--strict`.
- `3`: Solver inconclusive, timeout, or `--max-files` / `--max-duration` cap hit under `--strict`.
- `130`: Cancelled by `SIGINT` or `SIGTERM`.

### Package subpaths

- `@ontoapp/screenproof` — Machine binding, config/plugin builders, `runRules`, receipts, predicates.
- `@ontoapp/screenproof/check` — Portable checkers (`statechart`, `layout`, `focus`, `color`, `i18n`, `routing`, `protocol`, `sanitizer`, `headers`, and more).
- `@ontoapp/screenproof/testing` — `fuzzUiMachine`, replay tokens, `exploreRaces`, fault doubles, matchers.
- `@ontoapp/screenproof/verify` — Node/Bun source proving, Z3/Bayleaf providers, 5 deep suites, CEGAR (`confirmWitnessInBrowser`, `refineFindingsWithBrowser`), `auditPageJank`, `verifyProject`.
- `@ontoapp/screenproof/browser` — CDP launcher, geometry/reflow/focus/CLS/header/jank oracles, crawler, HTML reports.
- `@ontoapp/screenproof/plugins` — Built-in rule packs (`ALL_BUILTIN_PLUGINS`).
- `@ontoapp/screenproof/eslint` — ESLint 9 flat configs and Oxlint `jsPlugins` presets (`withScreenproof`, `screenproofJsxOverride`).
- `@ontoapp/screenproof/react`, `./expo`, `./effect`, `./exact`, `./bundler` — Framework and bundler adapters.
- `@ontoapp/screenproof/AGENTS.md`, `./README.md`, `./package.json` — Metadata exports.

## Docs index

- [README](./README.md)
- [Getting started](./docs/getting-started.md)
- [Deep verification](./docs/deep-verification.md)
- [Bundler integration](./docs/bundler.md)
- [Config and presets](./docs/config-and-presets.md)
- [Plugins and rules](./docs/plugins-and-rules.md)
- [CLI reference](./docs/cli-reference.md)
- [Browser oracle](./docs/browser-oracle.md)
- [ESLint and Oxlint](./docs/eslint-and-oxlint.md)
- [React](./docs/react.md)
- [Expo and React Native](./docs/expo.md)
- [Effect UI](./docs/effect-ui.md)
- [Exact contracts](./docs/exact.md)
- [Proof levels](./docs/proof-levels.md)
- [CI and release](./docs/ci-and-release.md)
