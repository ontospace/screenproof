# ESLint and Oxlint

Screenproof works best when paired with `@ontoapp/screenproof/eslint`. Installing `@ontoapp/screenproof/eslint` does **not** replace `screenproof check`, `screenproof prove`, or `screenproof crawl` — it adds fast syntax-level rules inside your existing ESLint 9 flat config or Oxlint setup for immediate editor feedback while the CLI runs the solver, model-checking, automata, data-flow, and browser engines.

`@ontoapp/screenproof/eslint` has no runtime imports from `eslint` or `oxlint`, so install only the linter you use.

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

- `oxlint.recommended` — Enables `react`, the `screenproof` `jsPlugins` entry (`@ontoapp/screenproof/eslint`), `no-eval`, `no-new-func`, `react/rules-of-hooks`, `react/iframe-missing-sandbox`, and all three Screenproof rules.
- `oxlint.a11yStrict` — Extends `recommended` with `jsx-a11y` rules (`alt-text`, `anchor-has-content`, `aria-props`, `aria-proptypes`, `aria-role`, `aria-unsupported-elements`, `heading-has-content`, `iframe-has-title`, `label-has-associated-control`, `no-aria-hidden-on-focusable`, `role-has-required-aria-props`, `role-supports-aria-props`, `tabindex-no-positive`).
- `oxlint.securityStrict` — Extends `recommended` with `unicorn`, `no-script-url`, `react/no-danger`, `react/no-danger-with-children`, `react/jsx-no-script-url`, and `unicorn/require-post-message-target-origin`.
- `oxlint.typeAware` — Enables `typescript` type-aware checks (`await-thenable`, `no-floating-promises`, `no-implied-eval`, `no-misused-promises`).

## ESLint 9 setup

```js
// eslint.config.mjs
import screenproof from "@ontoapp/screenproof/eslint"

export default [screenproof.configs.recommended]
```

Three flat configs are exported under `configs`:

- `configs.recommended` — Registers the `screenproof` plugin and enables all three Screenproof rules.
- `configs.a11yStrict` — Adds 13 `jsx-a11y/*` rules. **Requires `eslint-plugin-jsx-a11y`** installed and registered as the `jsx-a11y` plugin in your ESLint flat config.
- `configs.securityStrict` — Uses standalone core ESLint rules only (`no-eval`, `no-implied-eval`, `no-new-func`, `no-script-url`, `no-proto`, `no-caller`, `no-extend-native`, `no-with`) plus the three Screenproof rules. No extra ESLint plugin peer is required.

Example using `configs.a11yStrict` with `eslint-plugin-jsx-a11y`:

```js
// eslint.config.mjs
import jsxA11y from "eslint-plugin-jsx-a11y"
import screenproof from "@ontoapp/screenproof/eslint"

export default [{ plugins: { "jsx-a11y": jsxA11y } }, screenproof.configs.a11yStrict]
```

## Included rules

### `no-unsafe-iframe-sandbox`

`screenproof/no-unsafe-iframe-sandbox` — Flags `<iframe>` elements (JSX or `createElement("iframe", ...)`) whose `sandbox` attribute combines `allow-scripts` and `allow-same-origin` via static strings, `const` bindings, templates, conditionals, or array `.join()` calls. Provides two editor suggestions: remove `allow-same-origin` or remove `allow-scripts`.

### `no-dynamic-eval-escape`

`screenproof/no-dynamic-eval-escape` — Flags indirect `eval`, `new Function(...)`, `globalThis.Function(...)`, `document.write(...)`, `document.writeln(...)`, and `Range.createContextualFragment(...)` unless annotated on the same or preceding line with a `screenproof verified-boundary(<reason>)` comment.

### `require-deps-intent`

`screenproof/require-deps-intent` — Flags `eslint-disable` or `oxlint-disable` comments that suppress `exhaustive-deps` without a `screenproof deps-intent(<reason>)` comment explaining why the dependency is omitted (for example, `// eslint-disable-next-line react-hooks/exhaustive-deps -- screenproof deps-intent(run once on mount)`).

## Running with `screenproof check`

`screenproof check` does not run ESLint or Oxlint internally, and ESLint/Oxlint does not run `screenproof check`, `screenproof prove`, or `screenproof crawl`. Pair them in CI so you get both fast syntax checks and formal verification. `screenproof check` notes whether `@ontoapp/screenproof/eslint` is configured under `receipt.trustBoundary`.

See [CI and release](./ci-and-release.md) and [Proof levels](./proof-levels.md).
