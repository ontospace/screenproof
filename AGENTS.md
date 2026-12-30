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

| Command                        | Purpose                                                                      |
| ------------------------------ | ---------------------------------------------------------------------------- |
| `bun run format`               | Format files with `oxfmt`                                                    |
| `bun run format:check`         | Check formatting without writing                                             |
| `bun run lint`                 | Run type-aware `oxlint` with warnings denied and unused directives reported  |
| `bun run typecheck`            | Run `tsrs --noEmit -p tsconfig.json`                                         |
| `bun run loc:check`            | Check that source and script files stay at or under 500 lines                |
| `bun run check:ts-lemmascript` | Block `.js`, `.jsx`, `.mjs`, and `.cjs` files under `src/` and `scripts/`    |
| `bun run proof:check`          | Validate `LemmaScript-files.txt` order, contracts, and exemption headers     |
| `bun run verify`               | Run Bayleaf proofs on `LemmaScript-files.txt` (requires `lsc` and `bayleaf`) |
| `bun run proof:mutation`       | Run proof mutation checks (requires native `bayleaf`)                        |
| `bun run build`                | Build `dist/` bundles and type declarations                                  |
| `bun run test`                 | Run `bun test test`                                                          |
| `bun run pack:check`           | Pack the tarball and verify exports, types, CLI, and Oxlint plugin in `/tmp` |
| `bun run check:docs`           | Validate relative Markdown links in `README.md`, `AGENTS.md`, and `docs/`    |
| `bun run check:full`           | Run the full local pipeline (`format:check` through `test`)                  |

### LemmaScript and file rules

- Source and script files use TypeScript only. Do not add `.js`, `.jsx`, `.mjs`, or `.cjs` files under `src/` or `scripts/`.
- Keep every file under `src/` and `scripts/` at or under 500 lines (`bun run loc:check`).
- Every `.ts` or `.tsx` file under `src/` and `scripts/` (excluding `.d.ts` and `fixtures/`) must either:
  - Be listed in `LemmaScript-files.txt` in sorted order with `//@` contracts and no `//@ assume` or `//@ verify`, or
  - Have `// lemmascript-exempt(<category>): <reason>` in its first 10 lines. Valid categories: `ui-render`, `io-adapter`, `framework-route`, `build-script`, `test-harness`, `vendored`. Keep exempt functions at three branch points or fewer.
- Prove contracts with Bayleaf only (`bun run verify` or `BAYLEAF_PATH=/path/to/bayleaf bun run verify`). Never use .NET Dafny.
- Never use `git stash` in a shared checkout.

### Key paths

- `src/plugins/` — Built-in rule packs (50 rules across 7 packs).
- `src/check/` — Portable static, statechart, layout, focus, color, i18n, routing, protocol, and security checkers.
- `src/verify/` — Node/Bun verifiers, AST-to-HIR lowering, Dafny emission, Bayleaf and Z3 providers, and `verifyProject`.
- `src/browser/` — Pure-CDP launcher (`blood-browser` and Chromium), geometry oracle, crawler, and HTML report emitter.
- `src/eslint/` — ESLint 9 flat plugin and Oxlint `jsPlugins` presets.
- `src/bin/` — `screenproof` CLI entrypoint, parser, rule catalog, and commands.
- `src/react/`, `src/expo/`, `src/effect/`, `src/exact/`, `src/bundler/` — Framework and bundler adapters.
- `docs/` — User documentation.
- `skill/` — Bundled agent reference loaded by `screenproof skill`.

## Running Screenproof on a project

### Common commands

```sh
# Check source files (uses screenproof.config.* if present, else recommended rules)
bunx screenproof check src/

# Use fast profile while editing, or strict profile in CI
bunx screenproof check src/ --profile fast --agent
bunx screenproof check . --profile strict --strict --receipt receipt.md --json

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
- `1`: Verification failure, invariant counterexample, geometry failure, or added statechart dead end.
- `2`: Usage error, invalid flag or config, unknown rule or topic, or missing Chromium under `--strict`.
- `3`: Solver inconclusive, timeout, or `--max-files` / `--max-duration` cap hit under `--strict`.
- `130`: Cancelled by `SIGINT` or `SIGTERM`.

### Package subpaths

- `@ontoapp/screenproof` — Machine binding, config/plugin builders, `runRules`, receipts, predicates.
- `@ontoapp/screenproof/check` — Portable checkers (`statechart`, `layout`, `focus`, `color`, `i18n`, `routing`, `protocol`, `sanitizer`, `headers`, and more).
- `@ontoapp/screenproof/testing` — `fuzzUiMachine`, replay tokens, `exploreRaces`, fault doubles, matchers.
- `@ontoapp/screenproof/verify` — Node/Bun source proving, Z3/Bayleaf providers, React/security/bundle audits, `verifyProject`.
- `@ontoapp/screenproof/browser` — CDP launcher, geometry/reflow/focus/CLS/header audits, crawler, HTML reports.
- `@ontoapp/screenproof/plugins` — Built-in rule packs (`ALL_BUILTIN_PLUGINS`).
- `@ontoapp/screenproof/eslint` — ESLint 9 flat configs and Oxlint `jsPlugins` presets (`withScreenproof`, `screenproofJsxOverride`).
- `@ontoapp/screenproof/react`, `./expo`, `./effect`, `./exact`, `./bundler` — Framework and bundler adapters.
- `@ontoapp/screenproof/AGENTS.md`, `./README.md`, `./package.json` — Metadata exports.

## Docs index

- [README](./README.md)
- [Getting started](./docs/getting-started.md)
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
