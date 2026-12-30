# CLI reference

The `screenproof` binary runs on Node `>= 22.5.0` and Bun `>= 1.4.0`.

## Usage

```sh
screenproof check [PATH] [options]
screenproof prove [PATH] [options]
screenproof fuzz [PATH] [--runs N] [--seed N] [--twice] [options]
screenproof diff <git-ref> [PATH] [--statechart FILE] [--since REF] [options]
screenproof statechart [PATH] [--mermaid] [options]
screenproof crawl <url> [--engine auto|blood|chromium] [--strict-layout] [--html FILE] [options]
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
| `check [PATH]`          | Run project verification on `PATH` (defaults to `.`) and emit a `VerificationReceipt`.                                                                               |
| `prove [PATH]`          | Prove flat-export UI machines (`init`/`update`/`invariant`) through the TypeScript -> HIR -> Dafny -> Bayleaf pipeline.                                              |
| `fuzz [PATH]`           | Run seeded invariant fuzzing on a UI machine module exporting `messageGenerators`, `generateMessage`, or `sampleMessages`.                                           |
| `diff <git-ref> [PATH]` | Diff changed files since `<git-ref>`, or compare a statechart JSON file against `<git-ref>`.                                                                         |
| `statechart [PATH]`     | Verify a statechart JSON file or export a Mermaid state diagram (`--mermaid`).                                                                                       |
| `crawl <url>`           | Run the live DOM geometry oracle and optional statechart crawl against an explicit `http(s)://` URL.                                                                 |
| `replay <token>`        | Decode and validate a fuzz/race replay token.                                                                                                                        |
| `rules`                 | List built-in rules filtered by `--profile` (`fast`, `standard`, `strict`, or `all`).                                                                                |
| `explain <rule-id>`     | Print metadata, proof level, required engines, trust boundary, and remediation for one rule ID.                                                                      |
| `init [PATH]`           | Create a starter `screenproof.config.json` (supports `--dry-run`).                                                                                                   |
| `skill [topic]`         | Print the bundled `skill/SKILL.md` overview or `skill/references/<topic>.md`. Valid topics: `react`, `expo`, `effect`, `exact`, `pillars`, `browser`, `prove`, `ci`. |

## Options

| Flag                   | Short | Type                | Description                                                                         |
| ---------------------- | ----- | ------------------- | ----------------------------------------------------------------------------------- |
| `--config <file>`      |       | string              | Path to `screenproof.config.{json,mjs,ts}`                                          |
| `--no-config`          |       | boolean             | Ignore local config and use recommended defaults                                    |
| `--profile <name>`     |       | string              | `fast` \| `standard` \| `strict` \| `all` (default: `standard`)                     |
| `--json`               |       | boolean             | Emit machine-readable JSON output                                                   |
| `--agent`              |       | boolean             | Emit compact structured agent output                                                |
| `--receipt <file>`     |       | string              | Write `VerificationReceipt` to disk (`.md` writes Markdown; otherwise JSON)         |
| `--html <file>`        |       | string              | Write self-contained HTML replay report                                             |
| `--strict`             |       | boolean             | Fail on warnings; exit `2` if Chromium is missing; exit `3` on inconclusive or caps |
| `--fix`                |       | boolean             | Apply safe auto-fixes when available                                                |
| `--dry-run`            |       | boolean             | Preview changes without modifying files                                             |
| `--unsafe-fixes`       |       | boolean             | Allow unsafe auto-fixes with `--fix`                                                |
| `--engine <mode>`      |       | string              | `auto` \| `blood` \| `chromium` (default: `auto`)                                   |
| `--strict-layout`      |       | boolean             | Require Chromium Blink layout parity                                                |
| `--allow-remote-blood` |       | boolean             | Allow non-loopback `blood-browser` CDP endpoint                                     |
| `--max-files <n>`      |       | positive int        | Cap scanned source files                                                            |
| `--max-duration <ms>`  |       | positive int        | Cap wall-clock run duration in milliseconds                                         |
| `--runs <n>`           |       | positive int        | Number of fuzz runs (default: `1000`)                                               |
| `--seed <n>`           |       | int                 | Deterministic PRNG seed (default: `1337`)                                           |
| `--twice`              |       | boolean             | Execute twice and verify deterministic reproducibility                              |
| `--mermaid`            |       | boolean             | Export statechart as Mermaid diagram                                                |
| `--since <ref>`        |       | string              | Baseline git ref for diff scoping                                                   |
| `--statechart <file>`  |       | string              | Statechart JSON file for `check`, `diff`, or `crawl`                                |
| `--entry <file>`       |       | string              | Entry HTML/JSX file for JSX audit                                                   |
| `--machine <file>`     |       | string (repeatable) | Explicit UI machine file                                                            |
| `--help`               | `-h`  | boolean             | Show help text and exit `0`                                                         |
| `--version`            | `-v`  | boolean             | Print CLI version and exit `0`                                                      |

## Exit codes

| Code  | Meaning                                                                |
| ----- | ---------------------------------------------------------------------- |
| `0`   | Pass / verified                                                        |
| `1`   | Verification or check failure                                          |
| `2`   | Usage error, invalid flag/config, or missing Chromium under `--strict` |
| `3`   | Inconclusive solver, timeout, or cap reached under `--strict`          |
| `130` | Cancelled (`SIGINT` / `SIGTERM`)                                       |

See [Getting started](./getting-started.md), [Config and presets](./config-and-presets.md), and [Plugins and rules](./plugins-and-rules.md).
