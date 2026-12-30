# Config and presets

Configure Screenproof with one of three config files in your project root. The loader checks them in this order:

1. `screenproof.config.json` (zero code execution)
2. `screenproof.config.mjs`
3. `screenproof.config.ts`

On Node `>= 22.18.0`, TypeScript configs load natively. On older Node 22 versions, Screenproof falls back to optional `typescript` transpilation. If `typescript` is not installed, use `screenproof.config.json` or `screenproof.config.mjs`.

## Minimal JSON config

```json
{
  "extends": ["recommended"],
  "rules": {
    "screenproof/example-rule": "error"
  },
  "engines": {
    "z3TimeoutMs": 5000,
    "maxStates": 50000,
    "maxZones": 10000,
    "browserEngine": "auto"
  }
}
```

## Typed TypeScript config

Use `defineConfig` and `presets` from `@ontoapp/screenproof`:

```ts
import { defineConfig, presets } from "@ontoapp/screenproof"

export default defineConfig({
  extends: [presets.recommended, presets.a11yStrict, presets.securityStrict],
  rules: {
    "screenproof/example-rule": ["warn", { maxItems: 50 }],
  },
  overrides: [
    {
      files: ["src/legacy/**"],
      rules: {
        "screenproof/example-rule": "off",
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

## Presets: correctness vs policy

Screenproof separates universal correctness rules from opt-in policy packs.

| Preset                   | Category    | Default without config | Purpose                                                                |
| ------------------------ | ----------- | ---------------------- | ---------------------------------------------------------------------- |
| `presets.recommended`    | Correctness | On                     | Universal correctness bugs (every rule with `category: "correctness"`) |
| `presets.a11yStrict`     | Policy      | Off                    | Accessibility contrast, focus, motion, and aria-live policies          |
| `presets.securityStrict` | Policy      | Off                    | Taint, postMessage, sanitizer, header, CSS exfil, and oCap policies    |
| `presets.compliance`     | Policy      | Off                    | Anti-dark-pattern symmetry and consent checks                          |
| `presets.agentic`        | Policy      | Off                    | Dual-lattice IFC, HITL precedence, and AI tool-call boundaries         |
| `presets.performance`    | Policy      | Off                    | DOM cardinality and render-cost budgets                                |
| `presets.all`            | Combined    | Off                    | Enables every rule across all presets                                  |

When no config file exists (or `noConfig: true` is passed to `loadScreenproofConfig`), the default config is `{ extends: ["recommended"] }`.

## Rule entry formats

Each entry in `config.rules` accepts either:

- A severity string: `"off"`, `"warn"`, or `"error"`.
- A tuple with rule options: `["error", { threshold: 4.5 }]`.

Options are validated at runtime against the rule's `optionsSchema`. Invalid options emit `<ruleId>/invalid-options` as an error finding and skip executing that rule.

## Engine options

| Field           | Default               | Values / notes                                       |
| --------------- | --------------------- | ---------------------------------------------------- |
| `z3TimeoutMs`   | `5000`                | Per-query timeout in milliseconds for Z3 and Bayleaf |
| `maxStates`     | `50000`               | State limit for finite model checking                |
| `maxZones`      | `10000`               | DBM zone limit for timed automata                    |
| `browserEngine` | `"off"` in `runRules` | `"auto" \| "blood" \| "chromium" \| "off"`           |

See [Plugins and rules](./plugins-and-rules.md) to write custom plugins and rules.
