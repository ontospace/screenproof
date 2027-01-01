# CI Integration Reference

Run `@ontoapp/screenproof` deterministically in CI with explicit caps, clear receipts, and strict exit codes. Zero extra solver installs: `@ontoapp/bayleaf` runs Dafny and statically linked Z3 in-process via a SHA-256-verified native addon (auto-downloaded on first run, with WASM fallback). Optional overrides: `BAYLEAF_PATH`, `Z3_PATH`, `BAYLEAF_NATIVE_ADDON_PATH`, `BAYLEAF_MODE=wasm`.

## Exit codes

| Code  | Meaning                                                                                                          |
| ----- | ---------------------------------------------------------------------------------------------------------------- |
| `0`   | Pass / verified (or non-strict inconclusive warning recorded in receipt).                                        |
| `1`   | Verification failure, warnings under `--strict`, warning count > `--max-warnings`, or added statechart dead end. |
| `2`   | Usage error, invalid flag, bad/missing `--config`, unknown rule/topic, or missing Chromium under `--strict`.     |
| `3`   | Inconclusive solver result, timeout, or `--max-files`/`--max-duration` cap hit under `--strict`.                 |
| `130` | Cancelled by `SIGINT` or `SIGTERM`.                                                                              |

## Recommended CI commands

```sh
screenproof doctor --json
screenproof check . --profile strict --strict --format sarif --receipt receipt.md > screenproof.sarif
screenproof check . --baseline screenproof.baseline.json --strict --max-warnings 0
screenproof check . --changed --format github
screenproof prove src/machines --strict --max-duration 30000 --receipt prove-receipt.json
screenproof diff origin/main statechart.json --json
```

## Caching (local and CI)

Screenproof maintains two cache tiers under one base directory (default `$XDG_CACHE_HOME/screenproof/<repo-hash>` or `<tmpdir>/screenproof-cache/<repo-hash>`, override with `--cache-dir <dir>`, disable with `--no-cache`):

1. **Content-addressed proof (VC) cache (`<cacheDir>/*.json`):** Keyed by solver version, logic, timeout, seed, rlimit, and query digest. Survives fresh CI checkouts even when `git checkout` resets mtimes and inodes.
2. **Whole-snapshot analysis cache (`<cacheDir>/analysis/*.json`):** Keyed by config, solver version, file list, and `stat` metadata (plus bytes for recently modified files). Speeds up local and `--watch` reruns; bypassed by `--skip`, `--crawl`, or custom `config.plugins` (the VC cache still applies).

In CI, pass `--cache-dir .screenproof-cache`, add `.screenproof-cache/` to `.gitignore`, cache `~/.cache/bayleaf` alongside `.screenproof-cache`, and avoid `--no-cache`.

## GitHub Actions CI template

Run `screenproof init --ci` to generate `.github/workflows/screenproof.yml`:

```yaml
name: Screenproof

on:
  pull_request:
  push:
    branches: [main]

jobs:
  verify:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v7
      - uses: oven-sh/setup-bun@v2
      - run: bun install --frozen-lockfile
      - name: Cache Screenproof verification results
        uses: actions/cache@v4
        with:
          path: |
            .screenproof-cache
            ~/.cache/bayleaf
          key: screenproof-${{ runner.os }}-${{ hashFiles('**/bun.lock', '**/bun.lockb', '**/pnpm-lock.yaml', '**/yarn.lock', '**/package-lock.json', '**/screenproof.config.*') }}-${{ github.sha }}
          restore-keys: |
            screenproof-${{ runner.os }}-${{ hashFiles('**/bun.lock', '**/bun.lockb', '**/pnpm-lock.yaml', '**/yarn.lock', '**/package-lock.json', '**/screenproof.config.*') }}-
            screenproof-${{ runner.os }}-
      - name: Verify with Screenproof
        run: bunx --bun @ontoapp/screenproof check . --cache-dir .screenproof-cache --format github
```

## Output formats and baselines

- `--format pretty|compact|json|sarif|github` controls stdout (`--json` aliases `--format json`; `--quiet` shows errors only; `--verbose` lists proved claims in `pretty`).
- `--baseline <file>` suppresses known finding fingerprints; `--update-baseline <file>` writes the current finding set.
- `--changed` checks files modified vs `HEAD`; `--staged` checks staged git index files; `--rule <pattern>` filters rule IDs (repeatable).

## Caps and determinism

- `--profile fast` skips SMT/Bayleaf checks and the 5 deep suites for quick inner-loop feedback.
- `--profile standard` runs correctness rules and deep suites (default when no config is present).
- `--profile strict` enables strict presets and treats warnings, caps, timeouts, and inconclusive results as failures (`exit 1`/`3`).
- `--profile all` enables all opt-in policy presets without forcing `--strict` exit behavior.
- `--max-files <n>` and `--max-duration <ms>` bound CI runtime and emit `cap/max-files` or `cap/max-duration` inconclusive findings.
- `--seed <n>` and `--twice` make fuzz runs deterministic and verifiable.
- Run ESLint or Oxlint with `@ontoapp/screenproof/eslint` as a separate CI step alongside `screenproof check`.
