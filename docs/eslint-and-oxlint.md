# ESLint and Oxlint

Use `@ontoapp/screenproof/eslint` to run Screenproof lint rules inside your existing ESLint 9 flat config or Oxlint setup. It doesn't import `eslint` or `oxlint` at runtime, so install only the linter you use.

## Oxlint setup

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

Four Oxlint presets are exported under `oxlint`:

- `oxlint.recommended` — Enables `react`, the `screenproof` jsPlugin, `no-eval`, `no-new-func`, `react/rules-of-hooks`, `react/iframe-missing-sandbox`, and all three Screenproof rules.
- `oxlint.a11yStrict` — Extends `recommended` with `jsx-a11y` rules (`alt-text`, `aria-props`, `label-has-associated-control`, `tabindex-no-positive`, and more).
- `oxlint.securityStrict` — Extends `recommended` with `no-script-url`, `react/no-danger`, `react/no-danger-with-children`, `react/jsx-no-script-url`, and `unicorn/require-post-message-target-origin`.
- `oxlint.typeAware` — Enables `typescript` type-aware checks (`await-thenable`, `no-floating-promises`, `no-implied-eval`, `no-misused-promises`).

## ESLint 9 setup

```js
// eslint.config.mjs
import screenproof from "@ontoapp/screenproof/eslint"

export default [screenproof.configs.recommended]
```

Three flat configs are exported under `configs`:

- `configs.recommended`
- `configs.a11yStrict`
- `configs.securityStrict`

## Included rules

| Rule ID                                | What it catches                                                                                                                                                                              |
| -------------------------------------- | -------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `screenproof/no-unsafe-iframe-sandbox` | Combining `allow-scripts` and `allow-same-origin` on `<iframe>` `sandbox` attributes (static strings, templates, and array `.join()` calls)                                                  |
| `screenproof/no-dynamic-eval-escape`   | Indirect `eval`, `new Function(...)`, `document.write(...)`, `document.writeln(...)`, and `Range.createContextualFragment(...)` unless marked with `screenproof verified-boundary(<reason>)` |
| `screenproof/require-deps-intent`      | Disabling `exhaustive-deps` via `eslint-disable` or `oxlint-disable` without a `screenproof deps-intent(<reason>)` comment                                                                   |

## Running with `screenproof check`

`screenproof check` doesn't run ESLint or Oxlint internally. It notes whether the lint preset is configured under `receipt.trustBoundary`. Run `eslint` or `oxlint` as a separate step in CI alongside `screenproof check`.

See [CI and release](./ci-and-release.md) and [Proof levels](./proof-levels.md).
