---
name: screenproof
description: Read-only agent guidance for verifying TypeScript UIs with @ontoapp/screenproof (CLI, plugin kernel, 5 deep suites, proofs, ESLint/Oxlint, bundler hooks, and dual-engine CDP browser oracle).
---

# Screenproof

Use `@ontoapp/screenproof` to verify TypeScript UIs with explicit proof levels and trust boundaries.
This skill is read-only. Do not run commands that download browsers or guess localhost ports.

## Agent loop

1. **Discover.** Run `screenproof doctor --agent` and `screenproof rules --agent`; inspect `screenproof.config.{json,jsonc,mjs,ts,mts,cts}` (or pass `--no-config`).
2. **Check everything in one pass.** Run `screenproof check [PATH] --agent` (or shorthand `screenproof [PATH] --agent`). It runs static JSX audits, formal verifiers, auto-extract, the 5 deep suites, Bayleaf UI machine/lens proving, regex-gated auto-fuzzing, and built-in plugins together. Use `--skip <step>` (`static|formal|extract|deep|smt|prove|fuzz|plugins|crawl`), `--no-deep`, `--no-smt`, `--no-prove`, `--no-fuzz`, `--no-extract`, `--no-plugins`, `--profile fast`, `--changed`, `--staged`, `--rule <pattern>`, or `--quiet` while editing.
3. **Include live browser checks when needed.** Pass `--crawl <url> --engine auto` (or `screenproof --crawl <url>`) only against an explicit `http://` or `https://` URL. Pass `--strict-layout` when Blink parity is required. Use `confirmWitnessInBrowser` / `refineFindingsWithBrowser` to confirm static witnesses over CDP.
4. **Fix and replay.** Read counterexamples, code frames, and `sp1_...` tokens. Preview safe edits with `--fix --dry-run`. Verify a token with `screenproof replay <token>`. Keep changes minimal and re-run only the affected command.
5. **Standalone step aliases.** Use `screenproof prove [PATH]`, `screenproof fuzz <file> --runs 1000 --seed 1337 --twice`, or `screenproof crawl <url>` only when isolating a single step.

## ProofLevel table

Every finding and receipt claim carries one exact `ProofLevel`. Never promote a lower level to `smt-proved`.

| Level                   | Engine / Source                                           | What it proves                                                          |
| ----------------------- | --------------------------------------------------------- | ----------------------------------------------------------------------- |
| `smt-proved`            | Bayleaf (`lsc`-free HIR) or Z3 (`EngineReceipt` required) | Universal claim over all inputs inside the modeled subset.              |
| `interval-proved`       | Integer-hundredths interval engine                        | Numeric bounds such as WCAG AA ratios and touch-target minimums.        |
| `model-checked`         | Exhaustive Harel/graph/protocol checker                   | Finite statechart, focus graph, or TaggedEnum properties.               |
| `bounded-model-checked` | Depth-bounded explorer                                    | Absence of violations up to the stated bound only.                      |
| `static-ir-proved`      | AST / HIR structural pass                                 | Dominance, origin-guard, sandbox, deep suite, or budget checks.         |
| `ast-pattern`           | Pattern-based AST/JSX/HTML check                          | Concrete syntax match only (e.g. JSX audits); not full data-flow proof. |
| `certifying-runtime`    | Runtime witness check                                     | Specific executed transition satisfied the check.                       |
| `property-checked`      | Seeded fuzzer + delta-shrinker                            | No failure across the reported `runs` and `seed`.                       |
| `runtime-monitored`     | `bindUiMachine` invariant hook                            | Active state stayed valid on observed dispatches.                       |
| `oracle-checked`        | Live DOM geometry / jank oracle                           | Observed snapshot or browser telemetry met the oracle checks.           |

Missing or invalid solver receipts are downgraded to `static-ir-proved` and recorded in `trustBoundary`. Missing solvers, timeouts, or caps emit findings with `severity: "inconclusive"` (exit `3` under `--strict`).

## Presets: `recommended` vs opt-in policy

Zero-config runs `presets.recommended`, which enables `correctness` rules and skips `policy` rules.

| Category      | Presets                                                                | Behavior                                                                                                         |
| ------------- | ---------------------------------------------------------------------- | ---------------------------------------------------------------------------------------------------------------- |
| `correctness` | `recommended`                                                          | On by default. Catches broken statecharts, bad invariants, focus cliffs, missing origin guards, and parity bugs. |
| `policy`      | `a11yStrict`, `securityStrict`, `compliance`, `agentic`, `performance` | Opt-in via `extends` or `--profile all`. Enforces team policy budgets and strict hardening.                      |

## Configuration (`screenproof.config.{json,jsonc,mjs,ts,mts,cts}`)

Run `screenproof init` to generate a zero-execution `screenproof.config.json` with `$schema`:

```json
{
  "$schema": "https://unpkg.com/@ontoapp/screenproof@latest/screenproof.config.schema.json",
  "extends": ["recommended"],
  "overrides": [],
  "ignore": [],
  "engines": {
    "z3TimeoutMs": 5000,
    "maxStates": 50000,
    "maxZones": 10000,
    "browserEngine": "auto"
  }
}
```

Use `.mjs` or `.ts` when custom plugins or `defineConfig(...)` helpers are required. Pass `--no-config` to ignore local config files.

## Deep verification and bundler hooks

- On `standard`, `strict`, and `all` profiles, `screenproof check` runs 5 multi-file deep suites from `@ontoapp/screenproof/verify`: `deep/react/*`, `deep/concurrency/*`, `deep/security/*`, `deep/systems/*`, and `deep/jank/*`.
- `@ontoapp/screenproof/bundler` exports `viteScreenproof`, `nextScreenproof`, and `withExpoScreenproof` (`skipSmt` defaults to `true`, zero runtime overlays, honors `config.overrides`).

## Companion ESLint and Oxlint rules

Screenproof works best when paired with `@ontoapp/screenproof/eslint`, which catches edit-time escapes (`no-unsafe-iframe-sandbox`, `no-dynamic-eval-escape`, `require-deps-intent`). It does **not** replace `screenproof check`, `screenproof prove`, or `screenproof crawl`.

```ts
import { oxlint, withScreenproof } from "@ontoapp/screenproof/eslint"

export default withScreenproof({ rules: {} }, oxlint.recommended)
```

Oxlint presets: `recommended`, `a11yStrict`, `securityStrict`, `typeAware`.
ESLint 9 configs: `recommended`, `a11yStrict` (requires `eslint-plugin-jsx-a11y`), `securityStrict` (standalone core ESLint rules).

## Browser routing: `blood-browser` vs Chromium

`--engine auto` prefers `blood-browser` when available and routes unsupported browser features to Chromium:

- `page-scale-factor` (`#1085`)
- `layout-shift` (`#1086`)
- `vision-deficiency` (`#1087`)
- `dom-snapshot` (`#1088`)
- `scrolled-node-location` (`#1077`)
- `cross-tab-broadcast` (`#965`)
- `strict-layout` (`--strict-layout`)

If Chromium is required but missing, Screenproof reports `skipped-needs-chromium` and never silently passes. Under `--strict`, `--strict-layout`, or `--engine chromium`, exit code is `2`.

## Reference docs

Run `screenproof skill <topic>` for details:

- `react` — React 18/19 hooks, StrictMode, SSR snapshots, projection oracle
- `expo` — Expo / React Native `AppState`, `44pt`/`48dp` geometry, `idb`/Maestro drivers
- `effect` — Effect 3.x and 4.2 `effect/ui`, `TaggedEnum`, `TestHostBridge`
- `exact` — Exact `0.x` `.contract` compilation and `unmodeled` diagnostics
- `pillars` — Verification domains across `@ontoapp/screenproof/check`
- `browser` — Dual-engine CDP oracle, live probes, jank oracle, crawler rollback, HTML reports
- `prove` — TypeScript-to-HIR-to-Dafny-to-Bayleaf proving without `lsc`, plus vacuity checks
- `ci` — Exit codes, `--format`, `--baseline`, `--changed`, `--max-warnings`, and receipts

## Done means

- The targeted command exits `0` (or `130` only when cancelled by the user).
- No `error` findings remain, and no `inconclusive` item is hidden under `--strict`.
- Any `trustBoundary` item outside formal proof is stated clearly in the summary.
- Replay tokens (`sp1_...`) reproduce cleanly or are resolved with minimal edits.
