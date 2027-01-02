# Verify TypeScript and JavaScript contracts

Use `screenproof contracts` to require proof for specific TypeScript or JavaScript files in local development or CI. Screenproof parses the files and local imports as source, lowers the relevant bodies and contracts, and checks their obligations with Bayleaf or the supported SMT model. The command runs without loading project code as executable modules.

```sh
bunx screenproof contracts src/window.ts src/policy.js
bunx screenproof contracts --manifest screenproof-files.txt --jobs 4 --json
```

`contracts` accepts TypeScript and JavaScript implementation files ending in `.ts`, `.tsx`, `.mts`, `.cts`, `.js`, `.jsx`, `.mjs`, or `.cjs`. Explicit file paths are relative to the current directory. Each selected file must produce a nonempty engine receipt. Unread annotations, unsupported obligations, skipped or external contracts, and solver timeouts make the command fail even if other files verify.

To verify a subset, pass the paths relative to your working directory after `--manifest FILE`. Screenproof checks the full manifest for invalid targets and uses every entry for coverage. Only listed paths are eligible. A shard further restricts the subset. Use `--seed N` to set the unsigned 32-bit solver seed for a run. Different seeds use separate solver cache entries.

```sh
bunx screenproof contracts --manifest screenproof-files.txt src/window.ts --seed 3 --coverage src
```

## Create a manifest

Put one file per line in `screenproof-files.txt`. Paths are relative to the manifest directory. A line can end with a positive timeout in seconds followed by `--isolate-assertions`. Use JSON double quotes around paths with spaces. Blank lines and lines that start with `#` are allowed.

```text
# TypeScript proof targets
src/window.ts
src/policy.ts --isolate-assertions
"src/route policy.ts" 60 --isolate-assertions
```

An existing `LemmaScript-files.txt` with this syntax can serve as the starting manifest. Keep its relative path layout. The command reports duplicate, missing, and invalid entries. Each listed file is a proof target. Local helper files can be resolved and lowered when a proof needs their bodies.

Use `--coverage` to check that annotated files in a specified tree are listed. Repeat `--coverage` for each directory or file. Coverage checks the full manifest, including when verification runs on a shard. It examines TypeScript and JavaScript comments, skips `.git` and `node_modules`, and walks source directories without following nested directory symlinks. Scope paths are relative to the manifest directory.

```sh
bunx screenproof contracts --manifest screenproof-files.txt --coverage src --coverage packages/shared/src
```

The legacy source directives `//@ backend dafny`, `//@ option string-semantics javascript-utf16`, `//@ option dafny-library local`, and `//@ option unread-annotations error` are accepted. The native compiler generates its own support library, uses the JavaScript string model, and requires readable annotations. Other source backend and option directives make a target incomplete.

## Run larger manifests

`--jobs N` bounds the number of files that verify concurrently. It defaults to `SCREENPROOF_JOBS`, `ONTO_JOBS`, or two jobs, in that order. `--shard INDEX/TOTAL` assigns files by normalized path using a one-based index. Run every shard to verify the whole manifest. An empty shard exits with an incomplete result.

`--timeout 60s` sets the timeout for solver queries. A manifest entry can set its own timeout. `--max-duration 120000` sets a deadline for the run in milliseconds. Active synchronous parsing and lowering return control before the command can report cancellation. `--isolate-assertions` applies assertion isolation to every selected file. Bayleaf splits verification conditions for lowered TypeScript declarations in this mode. The floating-point model also checks each obligation separately.

The command shares parsed source and verification results during a run. Verification conditions use the project VC cache, with the default location under `$XDG_CACHE_HOME/screenproof` or the temporary directory. Use `--cache-dir DIR` to set the location, or `--no-cache` to bypass the proof cache.

## Read the result

The text report gives a result for every selected file. `--json` or `--format json` includes each selected file's status, verified functions, source digest, solver receipt if the file passed, findings, and any source-replayed counterexamples. Reports include invalid file entries outside the selected shard so a bad manifest cannot pass validation. Counts describe the emitted report and include partial function proofs where the engine returned them. Only a `verified` file with a receipt passed as a whole.

| Exit code | Meaning                                                                                               |
| --------- | ----------------------------------------------------------------------------------------------------- |
| `0`       | Each selected file passed and coverage succeeded.                                                     |
| `1`       | A verified obligation failed, the listed source has an error, or coverage found unlisted annotations. |
| `2`       | Invalid arguments, manifest entries, or coverage scopes.                                              |
| `3`       | Incomplete proof, unavailable engine, timeout, or empty shard.                                        |
| `130`     | Cancelled by `SIGINT` or `SIGTERM`.                                                                   |

The `prove` command also supports UI-machine proofs. See the [CLI reference](./cli.md) and [engine documentation](./engines.md).
