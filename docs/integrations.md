# Integrations: ESLint/Oxlint, bundlers, and CI

## ESLint and Oxlint

Screenproof works best when paired with `@ontoapp/screenproof/eslint`. Installing `@ontoapp/screenproof/eslint` does **not** replace `screenproof check`, `screenproof prove`, or `screenproof crawl`; it adds fast syntax-level checks in your editor while the CLI runs proofs, model checking, data-flow, and browser engines.

```ts
// oxlint.config.ts
import { oxlint, withScreenproof } from "@ontoapp/screenproof/eslint"

export default withScreenproof({ rules: {} }, oxlint.recommended)
```

Available presets:

- **Oxlint:** `recommended`, `a11yStrict`, `securityStrict`, `typeAware`
- **ESLint 9 flat configs:** `recommended`, `a11yStrict` (requires `eslint-plugin-jsx-a11y`), `securityStrict`

## Bundler hooks

`@ontoapp/screenproof/bundler` provides build-time hooks without runtime overlays (`injectsRuntimeOverlay: false`, `skipSmt: true` by default):

```ts
// vite.config.ts
import { viteScreenproof } from "@ontoapp/screenproof/bundler"
export default { plugins: [viteScreenproof()] }
```

```ts
// next.config.ts
import { nextScreenproof } from "@ontoapp/screenproof/bundler"
export default nextScreenproof({/* Next config */})
```

```ts
// metro.config.js (Expo)
import { withExpoScreenproof } from "@ontoapp/screenproof/bundler"
export default withExpoScreenproof(config)
```

Each hook honors `screenproof.config.*` and `overrides`.

## Caching (local and CI)

Screenproof uses two cache tiers under a single base directory (`$XDG_CACHE_HOME/screenproof/<repo-hash>` or `<tmpdir>/screenproof-cache/<repo-hash>`). Override the base directory with `--cache-dir <dir>` or bypass both with `--no-cache`.

1. **Content-addressed proof (VC) cache (`<cacheDir>/*.json`):** Keyed by solver version tag, logic, timeout, seed, rlimit, and query digest. Because it never depends on file mtimes or inodes, it stays warm across fresh CI checkouts.
2. **Whole-snapshot analysis cache (`<cacheDir>/analysis/*.json`):** Keyed by config, solver tag, file list, and `stat` metadata (`size`, `mtime`, `ctime`, `ino`, plus bytes for recently touched files). It makes repeated local and `--watch` runs return in ~2s. Passing `--skip`, `--crawl`, or custom `config.plugins` bypasses the snapshot cache while keeping the per-VC proof cache active.

For fast CI runs:

- Pass `--cache-dir .screenproof-cache` and persist `.screenproof-cache` with `actions/cache@v4` using rolling `restore-keys` so pull requests inherit `main`'s warm proof cache.
- Add `.screenproof-cache/` to `.gitignore`.
- Avoid `--no-cache` in normal CI runs, and keep the installed `z3` version consistent so solver-version cache keys continue to match.

## GitHub Actions CI template

Generate this workflow directly with:

```sh
bunx screenproof init --ci
```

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
      - uses: actions/checkout@v4
      - uses: oven-sh/setup-bun@v2
      - name: Install Z3 solver
        run: sudo apt-get update && sudo apt-get install -y z3
      - run: bun install --frozen-lockfile
      - name: Cache Screenproof verification results
        uses: actions/cache@v4
        with:
          path: .screenproof-cache
          key: screenproof-${{ runner.os }}-${{ hashFiles('**/bun.lock', '**/package-lock.json', '**/screenproof.config.*') }}-${{ github.sha }}
          restore-keys: |
            screenproof-${{ runner.os }}-${{ hashFiles('**/bun.lock', '**/package-lock.json', '**/screenproof.config.*') }}-
            screenproof-${{ runner.os }}-
      - name: Verify with Screenproof
        run: bunx --bun @ontoapp/screenproof check . --cache-dir .screenproof-cache --format github
      # Optional Code Scanning upload:
      # - run: bunx --bun @ontoapp/screenproof check . --cache-dir .screenproof-cache --format sarif > screenproof.sarif
      # - uses: github/codeql-action/upload-sarif@v3
      #   with:
      #     sarif_file: screenproof.sarif
```

Add `--baseline screenproof.baseline.json` when adopting on an existing repo, or `--changed` for fast PR-scoped checks.

## Release and trusted publishing

This repository publishes `@ontoapp/screenproof` from GitHub Actions using npm OIDC trusted publishing (`.github/workflows/publish.yml`) when a `vX.Y.Z` tag is pushed. Local release verification runs:

```sh
bun run format:check && bun run lint && bun run typecheck && bun run loc:check
bun run check:ts-lemmascript && bun run proof:check && bun run check:docs
bun run verify:frameworks && bun run verify:drift --offline
bun run build && bun run pack:check && bun run test
```
