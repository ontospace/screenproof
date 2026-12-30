# CLI reference

The `screenproof` binary runs on Node `>= 22.5.0` and Bun `>= 1.4.0`.

## Usage

```sh
screenproof check [DIR] [--statechart FILE] [--entry FILE] [--machine FILE]... [--receipt PATH] [--strict] [--json]
screenproof statechart FILE [--mermaid] [--json]
screenproof --help | --version
```

## Commands

### `screenproof check [DIR]`

Runs project verification on `DIR` (defaults to `.`) and prints a terminal receipt summary.

| Flag                | Type                | Description                                                                             |
| ------------------- | ------------------- | --------------------------------------------------------------------------------------- |
| `--statechart FILE` | string              | Path to a statechart JSON file to verify alongside the project                          |
| `--entry FILE`      | string              | Entry file for JSX import-reachability auditing                                         |
| `--machine FILE`    | string (repeatable) | Flat-export UI machine file to check on the verification ladder                         |
| `--receipt PATH`    | string              | Write receipt to disk. Paths ending in `.md` write Markdown; all other paths write JSON |
| `--strict`          | boolean             | Treat JSX audit warnings as errors                                                      |
| `--json`            | boolean             | Print the `VerificationReceipt` JSON to stdout instead of terminal text                 |

Example:

```sh
screenproof check web/ \
  --statechart web/statechart.json \
  --entry web/src/main.tsx \
  --machine web/src/counter.ts \
  --receipt receipt.md \
  --strict
```

### `screenproof statechart FILE`

Verifies a statechart JSON file or exports a Mermaid diagram.

| Flag        | Type    | Description                                          |
| ----------- | ------- | ---------------------------------------------------- |
| `--mermaid` | boolean | Print a Mermaid state diagram to stdout and exit `0` |
| `--json`    | boolean | Print the full `StatechartReport` JSON to stdout     |

Example:

```sh
screenproof statechart machine.json --mermaid
screenproof statechart machine.json --json
```

### Global flags

| Flag        | Short | Description                    |
| ----------- | ----- | ------------------------------ |
| `--help`    | `-h`  | Print help text and exit `0`   |
| `--version` | `-v`  | Print CLI version and exit `0` |

## Exit codes

| Code | Meaning                          |
| ---- | -------------------------------- |
| `0`  | Verified / clean                 |
| `1`  | Verification or audit failure    |
| `2`  | Usage or input error             |
| `3`  | Solver inconclusive or timed out |

See [Getting started](./getting-started.md) and [Config and presets](./config-and-presets.md).
