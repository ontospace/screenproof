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

### `no-unsafe-iframe-sandbox`

Flags `<iframe>` elements (JSX or `createElement("iframe", { sandbox })`) that combine `allow-scripts` and `allow-same-origin`, which lets the framed document remove its own sandbox attribute. Remove either token based on whether the iframe needs scripting or same-origin access.

### `no-dynamic-eval-escape`

Flags indirect `eval`, `new Function(...)`, `document.write`/`writeln`, and `Range.createContextualFragment(...)` outside an explicit `// screenproof verified-boundary(<reason>)` comment.

### `require-deps-intent`

Requires a `screenproof deps-intent(<reason>)` comment alongside any `eslint-disable` / `oxlint-disable` directive that suppresses `react-hooks/exhaustive-deps`.

## Bundler hooks

`@ontoapp/screenproof/bundler` provides build-time hooks without runtime overlays (`injectsRuntimeOverlay: false`, `skipSmt: true` by default). Each hook loads `screenproof.config.*` from `rootDir` when `options.config` is omitted and honors `overrides`. Bundler hooks run static, formal, and built-in plugin checks only — they do not run the deep verification suites (`deep/react`, `deep/concurrency`, `deep/security`, `deep/systems`, `deep/jank`).

```ts
// vite.config.ts
import { viteScreenproof } from "@ontoapp/screenproof/bundler"
export default { plugins: [viteScreenproof()] }
```

```ts
// next.config.ts (webpack hook only; does not hook Turbopack)
import { nextScreenproof } from "@ontoapp/screenproof/bundler"
export default nextScreenproof()({/* Next config */})
```

```ts
// app.config.ts (Expo) — call screenproofBuildHook.run() from your build/CI script
import { withExpoScreenproof } from "@ontoapp/screenproof/bundler"
const config = withExpoScreenproof({ name: "my-app" })
await config.screenproofBuildHook.run()
export default config
```

Expo and Metro do not invoke `screenproofBuildHook.run()` automatically; call it explicitly in your build or CI script.

## Caching (local and CI)

Screenproof uses two cache tiers under a single base directory (`$XDG_CACHE_HOME/screenproof/<repo-hash>` or `<tmpdir>/screenproof-cache/<repo-hash>`). Override the base directory with `--cache-dir <dir>` or bypass both with `--no-cache`.

1. **Content-addressed proof (VC) cache (`<cacheDir>/*.json`):** Keyed by solver version tag, logic, timeout, seed, rlimit, and query digest. Because it never depends on file mtimes or inodes, it stays warm across fresh CI checkouts.
2. **Whole-snapshot analysis cache (`<cacheDir>/analysis/*.json`):** Keyed by config, solver tag, file list, and `stat` metadata (`size`, `mtime`, `ctime`, `ino`, plus bytes for recently touched files). It makes repeated local and `--watch` runs return in ~2s. Passing `--skip`, `--crawl`, or custom `config.plugins` bypasses the snapshot cache while keeping the per-VC proof cache active.

For fast CI runs:

- Pass `--cache-dir .screenproof-cache` and persist `.screenproof-cache` with `actions/cache@v4` using rolling `restore-keys` so pull requests inherit `main`'s warm proof cache.
- Add `.screenproof-cache/` to `.gitignore`.
- Avoid `--no-cache` in normal CI runs, and cache `~/.cache/bayleaf` alongside `.screenproof-cache` so solver binaries and proof caches stay warm.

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
bun run check:ts-lemmascript && bun run check:parsers && bun run verify && bun run check:docs
bun run verify:frameworks && bun run verify:drift --offline
bun run build && bun run pack:check && bun run test
```
