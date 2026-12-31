# ESLint and Oxlint

Screenproof works best when paired with `@ontoapp/screenproof/eslint`. Installing `@ontoapp/screenproof/eslint` alone does **not** run Screenproof's formal verification engines (`screenproof check`, `screenproof prove`, or `screenproof crawl`). It runs fast, syntax-local rules inside your existing ESLint 9 flat config or Oxlint setup so you get immediate editor feedback. It doesn't import `eslint` or `oxlint` at runtime, so install only the linter you use.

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

`screenproof check` doesn't run ESLint or Oxlint internally, and ESLint/Oxlint doesn't run `screenproof check`, `screenproof prove`, or `screenproof crawl`. Pair them in CI so you get both fast syntax hygiene and solver/automata/model-checking proofs. `screenproof check` notes whether `@ontoapp/screenproof/eslint` is configured under `receipt.trustBoundary`.

See [CI and release](./ci-and-release.md) and [Proof levels](./proof-levels.md).
