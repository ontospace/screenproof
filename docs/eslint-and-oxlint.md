# ESLint and Oxlint

`@ontoapp/screenproof/eslint` ships a drop-in ESLint 9 flat plugin and Oxlint `jsPlugins` presets with zero hard imports from `eslint` or `oxlint`.

## Rules included

| Rule ID                                | Purpose                                                                                                                                                                                             |
| -------------------------------------- | --------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `screenproof/no-unsafe-iframe-sandbox` | Blocks combining `allow-scripts` and `allow-same-origin` on `<iframe>` `sandbox` attributes (including static strings, templates, and array `.join()` calls)                                        |
| `screenproof/no-dynamic-eval-escape`   | Blocks indirect `eval`, `new Function(...)`, `document.write(...)`, `document.writeln(...)`, and `Range.createContextualFragment(...)` unless marked with `screenproof verified-boundary(<reason>)` |
| `screenproof/require-deps-intent`      | Requires a `screenproof deps-intent(<reason>)` rationale comment whenever `eslint-disable` or `oxlint-disable` suppresses `exhaustive-deps`                                                         |

## ESLint 9 flat config

Three flat configs are exported under `configs`:

- `configs.recommended`
- `configs.a11yStrict`
- `configs.securityStrict`

```ts
// eslint.config.mjs
import screenproof from "@ontoapp/screenproof/eslint"

export default [screenproof.configs.recommended]
```

## Oxlint `jsPlugins` presets

Four Oxlint presets are exported under `oxlint`:

- `oxlint.recommended` — Enables `react` plugin, `screenproof` jsPlugin, `no-eval`, `no-new-func`, `react/rules-of-hooks`, `react/iframe-missing-sandbox`, and all three Screenproof rules.
- `oxlint.a11yStrict` — Extends `recommended` with `jsx-a11y` rules (`alt-text`, `aria-props`, `label-has-associated-control`, `tabindex-no-positive`, and more).
- `oxlint.securityStrict` — Extends `recommended` with `no-script-url`, `react/no-danger`, `react/no-danger-with-children`, `react/jsx-no-script-url`, and `unicorn/require-post-message-target-origin`.
- `oxlint.typeAware` — Enables `typescript` type-aware checks (`await-thenable`, `no-floating-promises`, `no-implied-eval`, `no-misused-promises`).

Merge a preset into your existing config with `withScreenproof`:

```ts
// oxlint.config.ts
import { oxlint, withScreenproof } from "@ontoapp/screenproof/eslint"

export default withScreenproof(
  {
    ignorePatterns: ["dist/**"],
  },
  oxlint.securityStrict
)
```

To apply rules only to JSX/TSX files, use `screenproofJsxOverride(oxlint.a11yStrict, ["**/*.{tsx,jsx}"])`.

## Relationship to `screenproof check`

`runRules` does not execute ESLint or Oxlint internally. It records the companion lint preset status in `receipt.trustBoundary`. Run `eslint` or `oxlint` alongside `screenproof check` in CI.

See [CI and release](./ci-and-release.md) and [Proof levels](./proof-levels.md).
