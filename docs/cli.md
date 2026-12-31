# CLI, configuration, and presets

Formal verification for the rest of us. Point `@ontoapp/screenproof` at any TypeScript project on Node `>= 22.5.0` or Bun `>= 1.4.0`. Solvers and TypeScript parsing are bundled.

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

| Command                         | Purpose                                                                                     |
| ------------------------------- | ------------------------------------------------------------------------------------------- |
| `check [PATH]`                  | Unified pass over all enabled engines and optional `--crawl` URL                            |
| `init [PATH]`                   | Detect stack/mode and write `screenproof.config.json`                                       |
| `guard [PATH]`                  | Emit zero-dep `*.guarded.ts` runtime precondition validators (`--out`, `--mode throw\|log`) |
| `rules [--profile ...]`         | List all 243 total rule IDs in the live **243-entry catalog**                               |
| `explain <rule-id>`             | Print proof level, severity, summary, and remediation                                       |
| `skill [topic]`                 | Print read-only agent guidance (`screenproof skill prisma`, etc.)                           |
| `replay <token>`                | Validate and decode an `sp1_...` counterexample replay token                                |
| `doctor`                        | Check Node/Bun version, Z3, Bayleaf, TypeScript, browser, config                            |
| `prove [PATH]`                  | Run only UI machine / lens proving                                                          |
| `fuzz <file>`                   | Run deterministic seeded fuzzing (`--runs`, `--seed`, `--twice`)                            |
| `crawl <url>`                   | Run only the live browser oracle (`--engine auto\|blood\|chromium`)                         |
| `diff <git-ref> [PATH]`         | Compare checks against a base git ref                                                       |
| `statechart [PATH] [--mermaid]` | Verify a statechart JSON file or render Mermaid                                             |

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
| `--no-cache`, `--cache-dir <dir>`                                                  | Control verification and analysis cache                                            |
| `--config <file>`, `--no-config`                                                   | Load an explicit config file or ignore local config                                |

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
    "smtTimeoutMs": 5000,
    "maxStates": 50000,
    "maxZones": 10000,
    "browserEngine": "auto"
  }
}
```

Use `defineConfig(...)` in `.ts` or `.mjs` when passing custom `plugins`. Set `"mode": "library"` for component/UI packages so exported modules are treated as public entry points.

## Presets

| Preset           | Default | Focus                                                                  |
| ---------------- | ------- | ---------------------------------------------------------------------- |
| `recommended`    | On      | Core correctness + auto-detected framework and server kernels (all 12) |
| `a11yStrict`     | Off     | Text expansion, reflow, focus clearance, contrast, motion, RTL         |
| `securityStrict` | Off     | Clickjacking, PII taint, headers, Trusted Types, oCap, CSS exfil       |
| `compliance`     | Off     | Consent symmetry, prominence parity, pricing, legal text               |
| `agentic`        | Off     | Dual-lattice IFC, approval binding, monotonic privilege, grounding     |
| `performance`    | Off     | Layout shift, monotonic streaming, DOM cardinality                     |
| `all`            | Off     | All 50 built-in plugin rules plus all framework and deep suites        |

Run `bunx screenproof rules --profile all --json` to inspect every rule ID, preset, proof level, and remediation.
