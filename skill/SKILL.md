---
name: screenproof
description: Read-only agent guidance for verifying TypeScript UIs with @ontoapp/screenproof (CLI, plugin kernel, proofs, ESLint/Oxlint, and dual-engine CDP browser oracle).
---

# Screenproof

Use `@ontoapp/screenproof` to verify TypeScript UIs with explicit proof levels and trust boundaries.
This skill is read-only. Do not run commands that download browsers or guess localhost ports.

## 5-step agent loop

1. **Discover.** Run `screenproof rules --agent` and inspect `screenproof.config.{json,mjs,ts}` (or pass `--no-config`).
2. **Check.** Run `screenproof check [PATH] --agent` for static, statechart, and JSX checks. Use `--profile fast` while editing.
3. **Prove or fuzz.** Run `screenproof prove [PATH] --agent` on flat-export UI machines (`init`, `update`, `invariant`). When a construct falls outside the HIR subset, run `screenproof fuzz <file> --runs 1000 --seed 1337 --twice`.
4. **Fix and replay.** Read counterexamples and `sp1_...` tokens. Verify a token with `screenproof replay <token>`. Keep changes minimal and re-run only the affected command.
5. **Confirm live layout when needed.** Run `screenproof crawl <url> --engine auto` only against an explicit `http://` or `https://` URL. Pass `--strict-layout` when Blink parity is required.

## ProofLevel table

Every finding and receipt claim carries one exact `ProofLevel`. Never promote a lower level to `smt-proved`.

| Level                   | Engine / Source                                           | What it proves                                                        |
| ----------------------- | --------------------------------------------------------- | --------------------------------------------------------------------- |
| `smt-proved`            | Bayleaf (`lsc`-free HIR) or Z3 (`EngineReceipt` required) | Universal claim over all inputs inside the modeled subset.            |
| `interval-proved`       | Integer-hundredths interval engine                        | Numeric bounds such as WCAG AA ratios and touch-target minimums.      |
| `model-checked`         | Exhaustive Harel/graph/protocol checker                   | Finite statechart, focus graph, or TaggedEnum properties.             |
| `bounded-model-checked` | Depth-bounded explorer                                    | Absence of violations up to the stated bound only.                    |
| `static-ir-proved`      | AST / HIR structural pass                                 | Dominance, origin-guard, sandbox, or budget checks on inspected code. |
| `certifying-runtime`    | Runtime witness check                                     | Specific executed transition satisfied the check.                     |
| `property-checked`      | Seeded fuzzer + delta-shrinker                            | No failure across the reported `runs` and `seed`.                     |
| `runtime-monitored`     | `bindUiMachine` invariant hook                            | Active state stayed valid on observed dispatches.                     |
| `oracle-checked`        | Static JSX / DOM geometry oracle                          | Observed snapshot met the oracle checks.                              |

Forged or missing solver receipts are downgraded to `static-ir-proved` and recorded in `trustBoundary`.

## Presets: `recommended` vs opt-in policy

Zero-config runs `presets.recommended`, which enables `correctness` rules and skips `policy` rules.

| Category      | Presets                                                                | Behavior                                                                                                         |
| ------------- | ---------------------------------------------------------------------- | ---------------------------------------------------------------------------------------------------------------- |
| `correctness` | `recommended`                                                          | On by default. Catches broken statecharts, bad invariants, focus cliffs, missing origin guards, and parity bugs. |
| `policy`      | `a11yStrict`, `securityStrict`, `compliance`, `agentic`, `performance` | Opt-in via `extends` or `--profile all`. Enforces team policy budgets and strict hardening.                      |

## Configuration (`screenproof.config.{json,mjs,ts}`)

Run `screenproof init` to generate a zero-execution `screenproof.config.json`:

```json
{
  "extends": ["recommended"],
  "engines": {
    "z3TimeoutMs": 5000,
    "maxStates": 50000,
    "maxZones": 10000,
    "browserEngine": "auto"
  }
}
```

Use `.mjs` or `.ts` only when custom plugins or `defineConfig(...)` helpers are required.
Pass `--no-config` to ignore local config files.

## Companion ESLint and Oxlint rules

Add `@ontoapp/screenproof/eslint` to catch edit-time escapes (`no-unsafe-iframe-sandbox`, `no-dynamic-eval-escape`, `require-deps-intent`):

```ts
import { oxlint, withScreenproof } from "@ontoapp/screenproof/eslint"

export default withScreenproof({ rules: {} }, oxlint.recommended)
```

Available presets: `recommended`, `a11yStrict`, `securityStrict`, and `typeAware` (Oxlint).
`screenproof check` detects whether the lint preset is configured and records it under `trustBoundary`. Run ESLint or Oxlint separately.

## Browser routing: `blood-browser` vs Chromium

`--engine auto` prefers `blood-browser` when available and routes unsupported browser features to Chromium:

- `page-scale-factor` (`#1085`)
- `layout-shift` (`#1086`)
- `vision-deficiency` (`#1087`)
- `dom-snapshot` (`#1088`)
- `scrolled-node-location` (`#1077`)
- `cross-tab-broadcast` (`#965`)
- `strict-layout` (`--strict-layout`)

If Chromium is required but missing, Screenproof reports `skipped-needs-chromium` and never silently passes. Under `--strict` (or `--strict-layout` / `--engine chromium`), exit code is `2`.

## Reference docs

Run `screenproof skill <topic>` for details:

- `react` — React 18/19 hooks, StrictMode, SSR snapshots, projection oracle
- `expo` — Expo / React Native `AppState`, `44pt`/`48dp` geometry, `idb`/Maestro drivers
- `effect` — Effect 3.x and 4.2 `effect/ui`, `TaggedEnum`, `TestHostBridge`
- `exact` — Exact `0.x` `.contract` compilation and `unmodeled` diagnostics
- `pillars` — Verification domains across `@ontoapp/screenproof/check`
- `browser` — Dual-engine CDP oracle, crawler rollback, HTML replay reports
- `prove` — TypeScript-to-HIR-to-Dafny-to-Bayleaf proving without `lsc`, plus vacuity checks
- `ci` — Exit codes, `--profile`, `--max-files`, `--max-duration`, and receipt artifacts

## Done means

- The targeted command exits `0` (or `130` only when cancelled by the user).
- No `error` findings remain, and no `inconclusive` item is hidden under `--strict`.
- Any `trustBoundary` item outside formal proof is stated clearly in the summary.
- Replay tokens (`sp1_...`) reproduce cleanly or are resolved with minimal edits.
