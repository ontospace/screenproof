# Config and presets

Create a starter config in your project root with `bunx screenproof init`, or write one directly. Screenproof looks for config files in this order:

1. `screenproof.config.json`
2. `screenproof.config.jsonc` (supports `//`, `/* */`, and trailing commas)
3. `screenproof.config.mjs`
4. `screenproof.config.ts`
5. `screenproof.config.mts`
6. `screenproof.config.cts`

On Bun and Node `>= 22.18.0`, TypeScript configs (including relative imports) load natively. On older Node 22 versions, Screenproof transpiles `.ts`/`.mts`/`.cts` using the optional `typescript` peer dependency into a temporary module alongside the config file and removes it afterward. If `typescript` is not installed, use `screenproof.config.json`, `screenproof.config.jsonc`, or `screenproof.config.mjs`.

## JSON / JSONC config with `$schema`

Add `$schema` for editor autocomplete and validation (matches `screenproof.config.schema.json`):

```jsonc
{
  "$schema": "https://onto.space/schemas/screenproof.config.schema.json",
  "extends": ["recommended", "a11yStrict"],
  "rules": {
    "a11y/motion-flash": "warn",
    "react/ref-purity": "off",
  },
  "overrides": [
    {
      "files": ["src/legacy/**"],
      "rules": {
        "react/ref-purity": "off",
      },
    },
  ],
  "ignore": ["**/generated/**"],
  "engines": {
    "z3TimeoutMs": 5000,
    "smtTimeoutMs": 5000,
    "maxStates": 50000,
    "maxZones": 10000,
    "concurrency": 4,
    "browserEngine": "auto",
  },
}
```

`screenproof init` writes `"$schema": "https://unpkg.com/@ontoapp/screenproof@latest/screenproof.config.schema.json"` so JSON editors resolve the schema directly from the published package.

## TypeScript config

Use `defineConfig` and `presets` from `@ontoapp/screenproof` for typed configs, relative imports, and custom plugins:

```ts
import { defineConfig, presets } from "@ontoapp/screenproof"
import { customPlugin } from "./screenproof-custom-plugin"

export default defineConfig({
  extends: [presets.recommended, presets.a11yStrict, presets.securityStrict],
  plugins: [customPlugin],
  rules: {
    "a11y/contrast": ["error", { algorithm: "wcag" }],
    "react/ref-purity": "off",
  },
  overrides: [
    {
      files: ["src/legacy/**"],
      extends: [presets.recommended],
      rules: {
        "react/ref-purity": "off",
      },
    },
  ],
  ignore: ["dist/**", "src/generated/**"],
  engines: {
    z3TimeoutMs: 5000,
    maxStates: 50_000,
    maxZones: 10_000,
    browserEngine: "auto",
  },
})
```

## Schema keys and validation warnings

Top-level keys accepted by `screenproof.config.schema.json` (`additionalProperties: false`):

| Key         | Type     | Description                                                                                                 |
| ----------- | -------- | ----------------------------------------------------------------------------------------------------------- |
| `$schema`   | string   | URL or path to `screenproof.config.schema.json`                                                             |
| `extends`   | array    | Preset names (`recommended`, `a11yStrict`, `securityStrict`, `compliance`, `agentic`, `performance`, `all`) |
| `rules`     | object   | Map of rule ID to `"off" \| "warn" \| "error"` or `[severity, options]`                                     |
| `overrides` | array    | File-scoped `{ files: string[], extends?, rules? }` objects applied in order                                |
| `ignore`    | string[] | Glob patterns excluded from verification                                                                    |
| `engines`   | object   | `maxStates`, `maxZones`, `smtTimeoutMs`, `z3TimeoutMs`, `concurrency`, `browserEngine`                      |
| `plugins`   | array    | Custom plugin definitions or string names (used in `.ts`/`.mjs` configs)                                    |

`validateScreenproofConfig` checks loaded configs and returns structured warnings (with Levenshtein "did you mean ...?" hints) for:

- Unknown top-level keys, preset names, rule IDs (when `knownRuleIds` is passed), and `engines` keys.
- Invalid severities or malformed `[severity, options]` tuples.
- Invalid `overrides` entries (missing `files: string[]`).
- Invalid `engines.browserEngine` values (must be `"auto"`, `"blood"`, `"chromium"`, or `"off"`).
- Non-object config exports throw an error (`exit 2`).

## Overrides

Overrides are evaluated in array order; later matching entries override earlier ones and top-level `rules`:

- Matching uses `files` globs relative to the project root.
- Both `screenproof check` and `@ontoapp/screenproof/bundler` resolve per-file severities with `resolveFileRuleSeverities`.
- Setting a rule to `"off"` in an override suppresses findings for matching files; `"warn"` and `"error"` adjust severity.

## Presets

When no config file exists (or when you pass `--no-config`), Screenproof runs `recommended`.

| Preset                   | Category    | Default | What it covers                                                                 |
| ------------------------ | ----------- | ------- | ------------------------------------------------------------------------------ |
| `presets.recommended`    | Correctness | On      | Core correctness and React rules (every rule with `category: "correctness"`)   |
| `presets.a11yStrict`     | Policy      | Off     | Text expansion, zoom reflow, focus clearance, contrast, motion, and RTL        |
| `presets.securityStrict` | Policy      | Off     | Clickjacking, PII taint, response headers, Trusted Types, globals, CSS exfil   |
| `presets.compliance`     | Policy      | Off     | Consent symmetry, button prominence, pre-consent tracking, pricing, legal text |
| `presets.agentic`        | Policy      | Off     | Model output isolation, approval binding, privilege limits, citations          |
| `presets.performance`    | Policy      | Off     | Layout shift, monotonic streaming, and DOM node count budgets                  |
| `presets.all`            | Combined    | Off     | Enables every built-in plugin rule                                             |

## Engine options

| Field           | Default               | Values / notes                                     |
| --------------- | --------------------- | -------------------------------------------------- |
| `maxStates`     | `50000`               | Maximum explicit states for model-checking rules   |
| `maxZones`      | `10000`               | Maximum timed-automata zones explored              |
| `smtTimeoutMs`  | —                     | Timeout in milliseconds for SMT solver checks      |
| `z3TimeoutMs`   | `5000`                | Timeout in milliseconds for Z3 and Bayleaf queries |
| `concurrency`   | —                     | Maximum parallel verification workers              |
| `browserEngine` | `"off"` in `runRules` | `"auto" \| "blood" \| "chromium" \| "off"`         |

See [Plugins and rules](./plugins-and-rules.md) to browse every rule or write a custom plugin.
