# CLI, configuration, and presets

Point `@ontoapp/screenproof` at any TypeScript, JavaScript, CSS, SCSS/Sass, or Tailwind project on Node `>= 22.5.0` or Bun `>= 1.4.0`. Zero extra solver installs: `@ontoapp/bayleaf` runs Dafny and statically linked Z3 in-process via a SHA-256-verified native addon (auto-downloaded on first run, with WASM fallback). Optional overrides: `BAYLEAF_PATH`, `Z3_PATH`, `BAYLEAF_NATIVE_ADDON_PATH`, `BAYLEAF_MODE=wasm`.

```sh
bunx screenproof check src/                              # run static, formal, deep, prove, fuzz & plugin checks
bunx screenproof check src/ --crawl http://127.0.0.1:3000  # also run live browser checks
bunx screenproof check src/ --watch                      # re-run incrementally on file changes
bunx screenproof check src/ --library                    # treat exported modules as public entry points
bunx screenproof check src/ --fix --diff                 # apply safe AST fixes and print unified diff
bunx screenproof doctor                                  # inspect runtime, solvers, browser & config
```

Shorthand `screenproof src/` omits `check`. With npm, replace `bunx` with `npx`.

## Commands

| Command                               | Purpose                                                                                     |
| ------------------------------------- | ------------------------------------------------------------------------------------------- |
| `check [PATH]`                        | Unified pass over all enabled engines and optional `--crawl` URL                            |
| `init [PATH]`                         | Detect stack/mode and write `screenproof.config.json`                                       |
| `guard [PATH]`                        | Emit zero-dep `*.guarded.ts` runtime precondition validators (`--out`, `--mode throw\|log`) |
| `rules [--profile P] [--preset NAME]` | List all 325 catalog rule IDs, optionally filtered by profile or preset                     |
| `explain <rule-id>`                   | Print proof level, severity, summary, and remediation                                       |
| `skill [topic]`                       | Print read-only agent guidance (`screenproof skill prisma`, etc.)                           |
| `replay <token>`                      | Validate and decode an `sp1_...` counterexample replay token                                |
| `doctor`                              | Check Node/Bun version, Z3, Bayleaf, `tsrs` compiler, browser, config                       |
| `prove [PATH]`                        | Run only UI machine / lens proving (pass `--strict` to exit non-zero on `inconclusive`)     |
| `fuzz <file>`                         | Run deterministic seeded fuzzing (`--runs`, `--seed`, `--twice`)                            |
| `crawl <url>`                         | Run only the live browser oracle (`--engine auto\|blood\|chromium`)                         |
| `diff <git-ref> [PATH]`               | Compare checks against a base git ref                                                       |
| `statechart [PATH] [--mermaid]`       | Verify a statechart JSON file or render Mermaid                                             |

## Common flags

| Flag                                                                               | Behavior                                                                           |
| ---------------------------------------------------------------------------------- | ---------------------------------------------------------------------------------- |
| `--profile fast\|standard\|strict\|all`                                            | Select verification depth (`fast` skips SMT/deep/prove)                            |
| `--skip <steps>`                                                                   | Comma-separated opt-out: `static,formal,extract,deep,smt,prove,fuzz,plugins,crawl` |
| `--no-smt`, `--no-deep`, `--no-prove`, `--no-fuzz`, `--no-extract`, `--no-plugins` | Shorthand step disables                                                            |
| `--changed`, `--staged`, `--since <ref>`                                           | Scope findings to git-modified files while keeping full cross-file graph           |
| `--baseline <file>`, `--update-baseline`                                           | Suppress known backlog and fail only on new findings                               |
| `--rule <glob>`                                                                    | Filter output by glob (repeatable, e.g. `--rule 'deep/concurrency/*'`)             |
| `--library`                                                                        | Enable library mode (`dead-component` and app-root route checks suppressed)        |
| `--watch`                                                                          | Watch files and re-run reusing the verification cache                              |
| `--fix`, `--dry-run`, `--diff`                                                     | Apply or preview safe AST auto-fixes (unified diff with `--diff`)                  |
| `--agent`                                                                          | Enriched JSON with `summaryByRule`, `remediation`, `codeFrame`, `nextCommands`     |
| `--format pretty\|compact\|json\|sarif\|github`                                    | Output format (`--receipt <file>` saves JSON or Markdown receipt)                  |
| `--agents`, `--ci` (on `init`)                                                     | Emit `AGENTS.md` snippet or `.github/workflows/screenproof.yml`                    |
| `--strict`, `--max-warnings <n>`                                                   | Treat inconclusive checks as exit `3` or cap warning count                         |
| `--max-files <n>`, `--max-duration <ms>`                                           | Bound scan size and wall-clock time                                                |
| `--timeout <ms\|Ns>`                                                               | Per-query solver timeout (default: `40s`, defined by `DEFAULT_SOLVER_TIMEOUT_MS`)  |
| `--no-cache`, `--cache-dir <dir>`                                                  | Control verification and analysis cache                                            |
| `--config <file>`, `--no-config`                                                   | Load an explicit config file or ignore local config                                |

## File selection

`check --format json` reports the number of source files in scope as `scannedFiles`. A selected file can have no applicable rules. The count says nothing about how many obligations were proved.

- `scan.discoveredFiles` counts eligible files seen before config and change filters. If a cap stops the walk, it covers only the part visited.
- `scan.configExcludedFiles` counts config exclusions. `scan.outsideScopeFiles` counts context files outside the Git selection. `scan.selectedFiles` is the difference.
- `scan.skippedDirectories` lists each directory omitted from the walk and its reason. `scan.skippedFiles` counts individual test, generated and ignored files encountered. It does not estimate the contents of skipped directories.
- `scan.unreadable` lists input failures, including files that exceed the 2 MiB snapshot limit when read. They produce an inconclusive result.

Directories named `build`, `dist`, `out`, `vendor`, `coverage` or `storybook-static` can contain source. Screenproof walks them unless excluded. In a Git checkout it includes indexed files even under an ignored path. Use the config `ignore` list to exclude tracked output. Source archives without a Git index use the available `.gitignore` files.

## Exit codes

| Code  | Meaning                                           |
| ----- | ------------------------------------------------- |
| `0`   | Pass (no error findings)                          |
| `1`   | One or more `error` findings (or warning cap hit) |
| `2`   | Usage/config error, or required Chromium missing  |
| `3`   | Inconclusive result under `--strict`              |
| `130` | Cancelled by `SIGINT`                             |

## Configuration

`screenproof init` creates `screenproof.config.json` (also supports `.jsonc`, `.mjs`, `.ts`, `.mts`, `.cts`):

```json
{
  "$schema": "https://unpkg.com/@ontoapp/screenproof@latest/screenproof.config.schema.json",
  "schemaVersion": 1,
  "extends": ["recommended"],
  "mode": "auto",
  "autoDiscoverPlugins": true,
  "rules": {
    "a11y/motion-flash": "warn"
  },
  "overrides": [
    {
      "files": ["src/legacy/**"],
      "rules": { "core/proto-clobber": "warn" }
    }
  ],
  "ignore": ["**/generated/**"],
  "engines": {
    "smtTimeoutMs": 40000,
    "maxStates": 50000,
    "maxZones": 10000,
    "browserEngine": "auto"
  }
}
```

Use `defineConfig(...)` in `.ts` or `.mjs` when passing custom `plugins`. Set `"mode": "library"` for component/UI packages so exported modules are treated as public entry points.

## Presets

| Preset           | Default | Focus                                                                                                 |
| ---------------- | ------- | ----------------------------------------------------------------------------------------------------- |
| `recommended`    | On      | Core correctness + auto-detected framework/backend/auth/jank bugs (all 13)                            |
| `strict`         | Off     | `recommended` + `a11yStrict` + `securityStrict` + `performance` (excludes `compliance` and `agentic`) |
| `backend`        | Off     | Server/API/DB/Prisma/Next.js, Effect, pure TS/JS contracts & security bugs                            |
| `frontend`       | Off     | UI frameworks, React/Vue/Svelte/Solid/Angular/Expo, browser, CSS & core jank                          |
| `contracts`      | Off     | Formal proofs only (`auto-proof`, `ts-dafny`, JSDoc, fuzz, statechart)                                |
| `a11yStrict`     | Off     | Text expansion, reflow, focus clearance, contrast, motion, RTL                                        |
| `securityStrict` | Off     | Clickjacking, PII taint, headers, Trusted Types, oCap, CSS exfil, XS-Leaks                            |
| `compliance`     | Off     | Consent symmetry, prominence parity, pricing, legal text                                              |
| `agentic`        | Off     | Dual-lattice IFC, approval binding, monotonic privilege, grounding                                    |
| `performance`    | Off     | Layout shift, monotonic streaming, DOM cardinality, all `deep/jank/*` rules                           |
| `all`            | Off     | Every rule in the catalog across all built-in plugins and deep suites                                 |

`screenproof init` picks `extends: ["backend"]` with `browserEngine: "off"` for pure backend repos and `extends: ["recommended"]` for frontend/full-stack apps and libraries.

Run `bunx screenproof rules --preset backend --json` or `bunx screenproof rules --profile all --json` to inspect rule IDs, presets, proof levels, and remediation.
