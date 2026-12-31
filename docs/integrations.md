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

## GitHub Actions CI

Generate a starter workflow with:

```sh
bunx screenproof init --ci
```

Or add the step directly:

```yaml
- name: Verify with Screenproof
  run: bunx screenproof check . --format github --baseline screenproof.baseline.json
```

Use `--format sarif > screenproof.sarif` with `github/codeql-action/upload-sarif` for Code Scanning, and `--changed` on pull requests for fast scoped runs.

## Release and trusted publishing

This repository publishes `@ontoapp/screenproof` from GitHub Actions using npm OIDC trusted publishing (`.github/workflows/publish.yml`) when a `vX.Y.Z` tag is pushed. Local release verification runs:

```sh
bun run format:check && bun run lint && bun run typecheck && bun run loc:check
bun run check:ts-lemmascript && bun run proof:check && bun run check:docs
bun run verify:frameworks && bun run verify:drift --offline
bun run build && bun run pack:check && bun run test
```
