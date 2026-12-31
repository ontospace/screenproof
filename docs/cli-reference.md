# CLI reference

The `screenproof` binary runs on Node `>= 22.5.0` and Bun `>= 1.4.0`.

```sh
screenproof check [PATH] [options]
screenproof prove [PATH] [options]
screenproof fuzz [PATH] [--runs N] [--seed N] [--twice] [options]
screenproof diff <git-ref> [PATH] [--statechart FILE] [--since REF] [options]
screenproof statechart [PATH] [--mermaid] [options]
screenproof crawl <url> [--engine auto|blood|chromium] [--strict-layout] [--html FILE] [options]
screenproof doctor [--json]
screenproof replay <token> [--json | --agent]
screenproof rules [--profile fast|standard|strict|all] [--json | --agent]
screenproof explain <rule-id> [--json | --agent]
screenproof init [PATH] [--dry-run]
screenproof skill [react|expo|effect|exact|pillars|browser|prove|ci] [--json]
screenproof --help | --version
```

## Commands

| Command                 | Description                                                                                                                                                          |
| ----------------------- | -------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `check [PATH]`          | Check a project directory (defaults to `.`) and emit a `VerificationReceipt`.                                                                                        |
| `prove [PATH]`          | Prove top-level UI machines (`init`, `update`, `invariant`) through the TypeScript -> HIR -> Dafny -> Bayleaf pipeline.                                              |
| `fuzz [PATH]`           | Run seeded fuzzing on a UI machine module exporting `messageGenerators`, `generateMessage`, or `sampleMessages`.                                                     |
| `diff <git-ref> [PATH]` | List files changed since `<git-ref>`, or compare a statechart JSON file against `<git-ref>`.                                                                         |
| `statechart [PATH]`     | Verify a statechart JSON file or print a Mermaid state diagram (`--mermaid`).                                                                                        |
| `crawl <url>`           | Audit live geometry, focus, reflow, CLS, security headers, jank, and an optional statechart against an explicit `http://` or `https://` URL.                         |
| `doctor`                | Diagnose runtime, `z3`, `bayleaf`, `typescript`, Chromium / `blood-browser`, and local configuration readiness (`--config`, `--no-config`, `--json`, `--agent`).     |
| `replay <token>`        | Decode and validate a fuzz or race replay token (`sp1_...`).                                                                                                         |
| `rules`                 | List built-in and catalog rules filtered by `--profile` (`fast`, `standard`, `strict`, or `all`).                                                                    |
| `explain <rule-id>`     | Print metadata, proof level, required engines, trust boundary, and remediation for one rule ID.                                                                      |
| `init [PATH]`           | Create a starter `screenproof.config.json` with `$schema` (supports `--dry-run`).                                                                                    |
| `skill [topic]`         | Print the bundled `skill/SKILL.md` overview or `skill/references/<topic>.md`. Valid topics: `react`, `expo`, `effect`, `exact`, `pillars`, `browser`, `prove`, `ci`. |

## Options

| Flag                       | Short | Type                | Description                                                                         |
| -------------------------- | ----- | ------------------- | ----------------------------------------------------------------------------------- |
| `--config <file>`          |       | string              | Path to `screenproof.config.{json,jsonc,mjs,ts,mts,cts}`                            |
| `--no-config`              |       | boolean             | Ignore local config and use recommended defaults                                    |
| `--profile <name>`         |       | string              | `fast` \| `standard` \| `strict` \| `all` (default: `standard`)                     |
| `--format <name>`          |       | string              | `pretty` \| `compact` \| `json` \| `sarif` \| `github` (default: `pretty`)          |
| `--json`                   |       | boolean             | Emit machine-readable JSON output (alias for `--format json`)                       |
| `--agent`                  |       | boolean             | Emit compact structured agent output                                                |
| `--quiet`                  | `-q`  | boolean             | Show errors only                                                                    |
| `--verbose`                |       | boolean             | List all proved claims in `pretty` output                                           |
| `--changed`                |       | boolean             | Check only files modified relative to `HEAD`                                        |
| `--staged`                 |       | boolean             | Check only staged files in the git index                                            |
| `--rule <pattern>`         |       | string (repeatable) | Filter findings by rule ID glob or substring                                        |
| `--baseline <file>`        |       | string              | Suppress findings matching fingerprints in baseline JSON                            |
| `--update-baseline <file>` |       | string              | Write current findings to baseline JSON                                             |
| `--max-warnings <n>`       |       | integer `>= 0`      | Exit `1` if warning count exceeds `<n>`                                             |
| `--no-cache`               |       | boolean             | Disable persistent VC disk cache                                                    |
| `--cache-dir <dir>`        |       | string              | Override VC cache directory                                                         |
| `--receipt <file>`         |       | string              | Write `VerificationReceipt` to disk (`.md` writes Markdown; otherwise JSON)         |
| `--html <file>`            |       | string              | Write a self-contained HTML replay report                                           |
| `--strict`                 |       | boolean             | Fail on warnings; exit `2` if Chromium is missing; exit `3` on inconclusive or caps |
| `--fix`                    |       | boolean             | Apply safe auto-fixes when available                                                |
| `--dry-run`                |       | boolean             | Preview changes without modifying files                                             |
| `--unsafe-fixes`           |       | boolean             | Allow unsafe auto-fixes with `--fix`                                                |
| `--engine <mode>`          |       | string              | `auto` \| `blood` \| `chromium` (default: `auto`)                                   |
| `--strict-layout`          |       | boolean             | Require Chromium Blink layout parity                                                |
| `--allow-remote-blood`     |       | boolean             | Allow non-loopback `blood-browser` CDP endpoint                                     |
| `--max-files <n>`          |       | positive int        | Cap scanned source files                                                            |
| `--max-duration <ms>`      |       | positive int        | Cap wall-clock run duration in milliseconds                                         |
| `--runs <n>`               |       | positive int        | Number of fuzz runs (default: `1000`)                                               |
| `--seed <n>`               |       | int                 | Deterministic PRNG seed (default: `1337`)                                           |
| `--twice`                  |       | boolean             | Execute twice and check deterministic reproducibility                               |
| `--mermaid`                |       | boolean             | Export statechart as a Mermaid diagram                                              |
| `--since <ref>`            |       | string              | Baseline git ref for diff scoping                                                   |
| `--statechart <file>`      |       | string              | Statechart JSON file for `check`, `diff`, or `crawl`                                |
| `--entry <file>`           |       | string              | Entry HTML/JSX file for JSX audit                                                   |
| `--machine <file>`         |       | string (repeatable) | Explicit UI machine file                                                            |
| `--help`                   | `-h`  | boolean             | Show help text (or command-specific help) and exit `0`                              |
| `--version`                | `-v`  | boolean             | Print CLI version and exit `0`                                                      |

`pretty` output respects `NO_COLOR`, `FORCE_COLOR`, and TTY detection. `--format sarif` emits SARIF `2.1.0`; `--format github` emits GitHub Actions annotations (`::error`, `::warning`, `::notice`); `--format compact` prints one line per finding.

By default, the persistent VC disk cache is stored outside the repo under `$XDG_CACHE_HOME/screenproof/<hash>` or `<tmpdir>/screenproof-cache/<hash>`.

## Exit codes

| Code  | Meaning                                                                              |
| ----- | ------------------------------------------------------------------------------------ |
| `0`   | Pass / verified                                                                      |
| `1`   | Verification failure, warnings under `--strict`, or warning count > `--max-warnings` |
| `2`   | Usage error, invalid flag/config, or missing Chromium under `--strict`               |
| `3`   | Inconclusive solver, timeout, or cap reached under `--strict`                        |
| `130` | Cancelled (`SIGINT` / `SIGTERM`)                                                     |

See [Getting started](./getting-started.md), [Config and presets](./config-and-presets.md), and [Plugins and rules](./plugins-and-rules.md).
