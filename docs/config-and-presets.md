# Config and presets

Create a config file in your project root with `bunx screenproof init`, or write one directly. Screenproof looks for config files in this order:

1. `screenproof.config.json` (no code execution)
2. `screenproof.config.mjs`
3. `screenproof.config.ts`

On Node `>= 22.18.0`, TypeScript configs load natively. On older Node 22 versions, Screenproof falls back to the optional `typescript` package to transpile the file. If `typescript` isn't installed, use `screenproof.config.json` or `screenproof.config.mjs`.

## JSON config

```json
{
  "extends": ["recommended", "a11yStrict"],
  "rules": {
    "a11y/motion-flash": "warn",
    "react/ref-purity": "off"
  },
  "engines": {
    "z3TimeoutMs": 5000,
    "maxStates": 50000,
    "maxZones": 10000,
    "browserEngine": "auto"
  }
}
```

## TypeScript config

Use `defineConfig` and `presets` from `@ontoapp/screenproof` for typed config and custom plugins:

```ts
import { defineConfig, presets } from "@ontoapp/screenproof"

export default defineConfig({
  extends: [presets.recommended, presets.a11yStrict, presets.securityStrict],
  rules: {
    "a11y/contrast": ["error", { algorithm: "wcag" }],
    "react/ref-purity": "off",
  },
  overrides: [
    {
      files: ["src/legacy/**"],
      rules: {
        "react/ref-purity": "off",
      },
    },
  ],
  engines: {
    z3TimeoutMs: 5000,
    maxStates: 50_000,
    maxZones: 10_000,
    browserEngine: "auto",
  },
})
```

## Presets

Screenproof separates universal correctness rules from opt-in policy packs. When no config file exists (or when you pass `--no-config`), Screenproof runs `recommended`.

| Preset                   | Category    | Default | What it covers                                                                 |
| ------------------------ | ----------- | ------- | ------------------------------------------------------------------------------ |
| `presets.recommended`    | Correctness | On      | Core correctness and React rules (every rule with `category: "correctness"`)   |
| `presets.a11yStrict`     | Policy      | Off     | Text expansion, zoom reflow, focus clearance, contrast, motion, and RTL        |
| `presets.securityStrict` | Policy      | Off     | Clickjacking, PII taint, response headers, Trusted Types, globals, CSS exfil   |
| `presets.compliance`     | Policy      | Off     | Consent symmetry, button prominence, pre-consent tracking, pricing, legal text |
| `presets.agentic`        | Policy      | Off     | Model output isolation, approval binding, privilege limits, citations          |
| `presets.performance`    | Policy      | Off     | Layout shift, monotonic streaming, and DOM node count budgets                  |
| `presets.all`            | Combined    | Off     | Enables every rule across all presets                                          |

## Rule entry formats

Each entry in `config.rules` accepts either:

- A severity string: `"off"`, `"warn"`, or `"error"`.
- A tuple with rule options: `["error", { threshold: 4.5 }]`.

Options are validated against the rule's `optionsSchema` before running. Invalid options emit `<ruleId>/invalid-options` as an error and skip that rule.

## Engine options

| Field           | Default               | Values / notes                                       |
| --------------- | --------------------- | ---------------------------------------------------- |
| `z3TimeoutMs`   | `5000`                | Per-query timeout in milliseconds for Z3 and Bayleaf |
| `maxStates`     | `50000`               | State limit for finite model checking                |
| `maxZones`      | `10000`               | Zone limit for timed automata checks                 |
| `browserEngine` | `"off"` in `runRules` | `"auto" \| "blood" \| "chromium" \| "off"`           |

See [Plugins and rules](./plugins-and-rules.md) to browse every rule or write a custom plugin.
