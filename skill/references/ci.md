# CI Integration Reference

Run `@ontoapp/screenproof` deterministically in CI with explicit caps, honest receipts, and strict exit codes.

## Exit codes

| Code  | Meaning                                                                                                      |
| ----- | ------------------------------------------------------------------------------------------------------------ |
| `0`   | Pass / verified (or non-strict inconclusive warning recorded in receipt).                                    |
| `1`   | Verification failure, invariant counterexample, geometry failure, or added statechart dead end.              |
| `2`   | Usage error, invalid flag, bad/missing `--config`, unknown rule/topic, or missing Chromium under `--strict`. |
| `3`   | Inconclusive solver result, timeout, or `--max-files`/`--max-duration` cap hit under `--strict`.             |
| `130` | Cancelled by `SIGINT` or `SIGTERM`.                                                                          |

## Recommended CI commands

```sh
screenproof check . --profile strict --strict --receipt receipt.md --json
screenproof prove src/machines --strict --max-duration 30000 --receipt prove-receipt.json
screenproof diff origin/main statechart.json --json
```

## Caps and determinism

- `--profile fast` skips SMT/Bayleaf checks for quick inner-loop feedback.
- `--profile standard` runs correctness rules (default zero-config).
- `--profile strict` enables all rules and treats warnings, caps, timeouts, and inconclusive results as failures (`exit 1`/`3`).
- `--profile all` enables all opt-in policy presets without forcing `--strict` exit behavior.
- `--max-files <n>` and `--max-duration <ms>` bound CI runtime and emit `cap/max-files` or `cap/max-duration` inconclusive findings.
- `--seed <n>` and `--twice` make fuzz runs deterministic and verifiable.
- Store `receipt.md` or `receipt.json` as build artifacts so reviewers see both `proved` claims and `trustBoundary` disclosures.
- Run ESLint or Oxlint with `@ontoapp/screenproof/eslint` as a separate CI step alongside `screenproof check`.
