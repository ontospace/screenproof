# CI Integration Reference

Run `@ontoapp/screenproof` deterministically in CI with explicit caps, clear receipts, and strict exit codes.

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

## Output formats, baselines, and caching

- `--format pretty|compact|json|sarif|github` controls stdout (`--json` aliases `--format json`; `--quiet` shows errors only; `--verbose` lists proved claims in `pretty`).
- `--baseline <file>` suppresses known finding fingerprints; `--update-baseline <file>` writes the current finding set.
- `--changed` checks files modified vs `HEAD`; `--staged` checks staged git index files; `--rule <pattern>` filters rule IDs (repeatable).
- `--cache-dir <dir>` overrides the default out-of-repo VC disk cache (`$XDG_CACHE_HOME/screenproof/<hash>` or `<tmpdir>/screenproof-cache/<hash>`); `--no-cache` disables it.

## Caps and determinism

- `--profile fast` skips SMT/Bayleaf checks and the 5 deep suites for quick inner-loop feedback.
- `--profile standard` runs correctness rules and deep suites (default when no config is present).
- `--profile strict` enables strict presets and treats warnings, caps, timeouts, and inconclusive results as failures (`exit 1`/`3`).
- `--profile all` enables all opt-in policy presets without forcing `--strict` exit behavior.
- `--max-files <n>` and `--max-duration <ms>` bound CI runtime and emit `cap/max-files` or `cap/max-duration` inconclusive findings.
- `--seed <n>` and `--twice` make fuzz runs deterministic and verifiable.
- Run ESLint or Oxlint with `@ontoapp/screenproof/eslint` as a separate CI step alongside `screenproof check`.
