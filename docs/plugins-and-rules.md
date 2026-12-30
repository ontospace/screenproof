# Plugins and rules

Screenproof ships 50 built-in rules across 7 plugin packs (exported as `ALL_BUILTIN_PLUGINS` from `@ontoapp/screenproof/plugins`). You can inspect them from the CLI:

```sh
bunx screenproof rules --profile all
bunx screenproof explain core/statechart
```

## Write a custom rule

Use `defineRule` and `definePlugin` from `@ontoapp/screenproof`:

```ts
import { definePlugin, defineRule, presets } from "@ontoapp/screenproof"

const noTodoRule = defineRule<{ readonly allowPrefix?: string }>({
  id: "custom/no-todo-marker",
  title: "Reject unresolved TODO markers in UI modules",
  category: "policy",
  preset: presets.recommended,
  defaultSeverity: "warn",
  proofLevel: "static-ir-proved",
  trustBoundary: "Checks literal source text only.",
  needs: ["ast"],
  optionsSchema: {
    type: "object",
    properties: {
      allowPrefix: { type: "string" },
    },
    additionalProperties: false,
  },
  appliesTo: (project) => project.files.some((f) => f.endsWith(".tsx")),
  run: (ctx, options) => {
    const diags = []
    for (const file of ctx.project.files) {
      if (!file.endsWith(".tsx")) continue
      const parsed = ctx.ast(file) as { readonly source: string }
      if (parsed.source.includes("TODO") && (!options.allowPrefix || !parsed.source.includes(options.allowPrefix))) {
        diags.push({
          ruleId: ctx.ruleId,
          severity: "warn" as const,
          location: file,
          message: "Remove unresolved TODO marker before shipping.",
          proofLevel: "static-ir-proved" as const,
        })
      }
    }
    return diags
  },
})

export const customPlugin = definePlugin({
  name: "custom",
  version: "1.0.0",
  rules: [noTodoRule],
})
```

Register it in `screenproof.config.ts`:

```ts
import { defineConfig, presets } from "@ontoapp/screenproof"
import { customPlugin } from "./screenproof-custom-plugin"

export default defineConfig({
  extends: [presets.recommended],
  plugins: [customPlugin],
})
```

## Run rules programmatically

```ts
import { readFileSync } from "node:fs"
import { join } from "node:path"
import { runRules } from "@ontoapp/screenproof"
import { createVerifyProviders } from "@ontoapp/screenproof/verify"
import { customPlugin } from "./screenproof-custom-plugin"

const rootDir = process.cwd()
const receipt = await runRules({
  target: "web-app",
  project: {
    rootDir,
    files: ["src/App.tsx"],
    readFile: (relPath) => readFileSync(join(rootDir, relPath), "utf8"),
  },
  config: { extends: ["recommended"], plugins: [customPlugin] },
  builtInPlugins: [],
  providers: createVerifyProviders(),
})
```

## Built-in rule catalog

### `@ontoapp/screenproof/core` (17 rules, preset: `recommended`)

| Rule ID                     | Default | Check level        | Needs | What it catches                                                                          |
| --------------------------- | ------- | ------------------ | ----- | ---------------------------------------------------------------------------------------- |
| `core/statechart`           | `error` | `model-checked`    | none  | Unreachable states, ambiguous transitions, dead ends, and unrecoverable error states     |
| `core/layout-overlap`       | `error` | `interval-proved`  | `smt` | Overlapping boxes and elements that escape their container bounds                        |
| `core/view-soundness`       | `error` | `static-ir-proved` | none  | Views that omit reachable states or reference impossible states                          |
| `core/focus-trap`           | `error` | `model-checked`    | none  | Keyboard traps, missing focus restoration, and focus lost after unmount                  |
| `core/algebra-laws`         | `error` | `property-checked` | none  | Broken idempotence, undo/redo, CRDT merge, filter/sort/page, and currency math laws      |
| `core/session-types`        | `error` | `model-checked`    | none  | Deadlocks, orphaned messages, and role mismatches in client/server protocols             |
| `core/routing`              | `error` | `static-ir-proved` | none  | Duplicate or shadowed routes, broken route round-trips, and missing auth guards          |
| `core/i18n-cldr`            | `error` | `static-ir-proved` | none  | Missing translation keys, CLDR plurals, placeholder mismatches, raw HTML, BiDi overrides |
| `core/timing-dbm`           | `error` | `model-checked`    | none  | Deadlocks and missed deadlines in debounces, timeouts, and retry loops                   |
| `core/plasticity`           | `error` | `model-checked`    | none  | Behavior differences across web and mobile versions of the same flow                     |
| `core/postmessage-sandbox`  | `error` | `static-ir-proved` | none  | Missing `event.origin` checks, unsafe `iframe` sandboxes, and OAuth redirect flaws       |
| `core/proto-clobber`        | `error` | `static-ir-proved` | none  | Prototype pollution writes and DOM clobbering globals                                    |
| `core/sanitizer-safety`     | `error` | `static-ir-proved` | none  | HTML and URL sinks reached without passing through a sanitizer                           |
| `core/hydration-proof`      | `error` | `static-ir-proved` | none  | SSR/CSR hydration mismatches and invalid HTML element nesting                            |
| `core/signal-proof`         | `error` | `static-ir-proved` | none  | Dependency cycles, update glitches, and side effects inside computed signals             |
| `core/streaming-crash-free` | `error` | `model-checked`    | none  | Unsafe reads of partial streamed JSON and SSE aborts that keep mutating state            |
| `core/storage-lenses`       | `error` | `property-checked` | none  | Round-trip failures in `localStorage` and IndexedDB schema migrations                    |

### `@ontoapp/screenproof/react` (7 rules, preset: `recommended`)

| Rule ID                               | Default | Check level        | What it catches                                                              |
| ------------------------------------- | ------- | ------------------ | ---------------------------------------------------------------------------- |
| `react/lost-updates`                  | `error` | `static-ir-proved` | Batched `setState` calls that read stale state instead of using an updater   |
| `react/async-unmount-race`            | `error` | `static-ir-proved` | Async `useEffect` callbacks that update state without unmount or abort guard |
| `react/strict-mode-idempotency`       | `error` | `static-ir-proved` | Effect setups that leak timers, listeners, or subscriptions on double-mount  |
| `react/effect-termination`            | `error` | `static-ir-proved` | `useEffect` hooks that trigger their own dependencies in a loop              |
| `react/ref-purity`                    | `warn`  | `static-ir-proved` | Reading or writing `useRef.current` directly during render                   |
| `react/sync-external-store-stability` | `error` | `static-ir-proved` | Unstable `useSyncExternalStore` snapshots and missing SSR snapshot functions |
| `react/provider-key-composition`      | `error` | `static-ir-proved` | Unstable list keys and components missing required Context providers         |

### `@ontoapp/screenproof/a11y-strict` (8 rules, preset: `a11yStrict`)

| Rule ID                     | Default | Check level        | What it catches                                                            |
| --------------------------- | ------- | ------------------ | -------------------------------------------------------------------------- |
| `a11y/text-expansion`       | `error` | `static-ir-proved` | Clipping or overflow when translated text expands by 40%                   |
| `a11y/reflow`               | `error` | `static-ir-proved` | Horizontal scroll or broken layout at 320px width and 400% zoom            |
| `a11y/focus-not-obscured`   | `error` | `interval-proved`  | Focused controls hidden behind sticky headers, footers, or floating bars   |
| `a11y/contrast`             | `error` | `interval-proved`  | WCAG 2.1/2.2 contrast (default), opt-in APCA, and color-only status cues   |
| `a11y/reading-flow`         | `error` | `static-ir-proved` | Mismatches between visual reading order, DOM order, and keyboard tab order |
| `a11y/aria-live-anti-storm` | `error` | `model-checked`    | Unmounted live regions and rapid repeated announcements that flood readers |
| `a11y/motion-flash`         | `error` | `static-ir-proved` | Flashes above 3 Hz and animations that ignore `prefers-reduced-motion`     |
| `a11y/rtl-bidi`             | `error` | `interval-proved`  | Directional CSS properties that break mirroring under `dir="rtl"`          |

### `@ontoapp/screenproof/security-strict` (6 rules, preset: `securityStrict`)

| Rule ID                           | Default | Check level        | What it catches                                                                |
| --------------------------------- | ------- | ------------------ | ------------------------------------------------------------------------------ |
| `security/incontext-clickjacking` | `error` | `interval-proved`  | Transparent overlays and click targets vulnerable to clickjacking              |
| `security/pii-taint`              | `error` | `static-ir-proved` | PII or secrets flowing into logs, URLs, analytics, or unguarded storage        |
| `security/xs-leak-headers`        | `error` | `static-ir-proved` | Missing `COOP`, `CORP`, `frame-ancestors`, or `nosniff` response headers       |
| `security/trusted-types`          | `error` | `static-ir-proved` | Missing Trusted Types CSP directives and raw DOM injection sinks               |
| `security/ocap`                   | `error` | `static-ir-proved` | Untrusted modules accessing ambient browser globals like `fetch` or `document` |
| `security/css-exfil`              | `error` | `static-ir-proved` | CSS attribute selectors paired with external `url()` or `@import` calls        |

### `@ontoapp/screenproof/compliance` (5 rules, preset: `compliance`)

| Rule ID                                  | Default | Check level        | What it catches                                                                 |
| ---------------------------------------- | ------- | ------------------ | ------------------------------------------------------------------------------- |
| `compliance/consent-cancel-symmetry`     | `error` | `model-checked`    | Cancellation or opt-out paths that take more steps than signup or consent       |
| `compliance/prominence-parity`           | `error` | `interval-proved`  | Accept buttons made more prominent in size or contrast than reject buttons      |
| `compliance/pre-consent-silence`         | `error` | `static-ir-proved` | Tracking requests or non-essential cookies fired before the user grants consent |
| `compliance/zero-drip-pricing`           | `error` | `interval-proved`  | Mandatory fees added late in checkout instead of shown upfront                  |
| `compliance/critical-field-non-clipping` | `error` | `interval-proved`  | Prices, fees, legal terms, or consent text clipped or truncated on screen       |

### `@ontoapp/screenproof/agentic` (4 rules, preset: `agentic`)

| Rule ID                       | Default | Check level        | What it catches                                                              |
| ----------------------------- | ------- | ------------------ | ---------------------------------------------------------------------------- |
| `agentic/dual-lattice-ifc`    | `error` | `static-ir-proved` | Untrusted model or tool output flowing directly into sensitive actions       |
| `agentic/hitl-toctou`         | `error` | `static-ir-proved` | Approved tool calls whose arguments change between approval and execution    |
| `agentic/monotonic-privilege` | `error` | `static-ir-proved` | Agent flows that gain permissions without an explicit user grant             |
| `agentic/citation-grounding`  | `error` | `static-ir-proved` | Claims or citations shown to users without matching retrieved source records |

### `@ontoapp/screenproof/performance` (3 rules, preset: `performance`)

| Rule ID                              | Default | Check level        | What it catches                                                         |
| ------------------------------------ | ------- | ------------------ | ----------------------------------------------------------------------- |
| `performance/cls-zero`               | `error` | `interval-proved`  | Layout shifts and images or embeds without explicit width and height    |
| `performance/streaming-monotonicity` | `error` | `property-checked` | Streamed output that reorders or removes previously rendered items      |
| `performance/dom-cardinality`        | `error` | `static-ir-proved` | Unvirtualized lists and nested render loops that blow up DOM node count |

## Declared engine needs

List every engine a custom rule uses in `needs`. Calling an undeclared method on `ctx` throws at runtime.

Valid values for `needs`:

- `"ast"` — `ctx.ast(relPath)` (cached and shallow-frozen)
- `"hir"` — `ctx.hir(relPath)` (cached and shallow-frozen)
- `"view-ir"` — `ctx.viewIr(relPath)` (cached and shallow-frozen)
- `"smt"` — `ctx.smt.check(smt2, opts?)` (memoized by digest of logic, timeout, seed, solver tag, and query)
- `"bayleaf"` — `ctx.bayleaf.prove(dfySource, opts?)` (records a solver result when `verified` or `proved`)
- `"interval"` — `ctx.interval.verify(label, ok, assertionCount)`
- `"model-checker"` — `ctx.modelChecker.record(label, assertionCount, status?)`
- `"browser"` — `ctx.browser` (present only when a browser provider is supplied)

`ctx.dfa.record(label, assertionCount)` records finite-automaton check results without calling an external solver.

## Option schemas

`optionsSchema` supports a small JSON-Schema subset without extra packages:

- Property types: `"boolean"`, `"number"`, `"string"`, `"array"`, `"object"`.
- Constraints: `min`, `max`, `enum`, `required`, and `additionalProperties`.

`validateRuleOptions(schema, options)` returns string errors for missing required keys, wrong types, out-of-range numbers, invalid enum values, and unknown keys when `additionalProperties` is `false`.

See [Proof levels](./proof-levels.md) for how solver checks back `smt-proved` claims, and [CLI reference](./cli-reference.md) for `screenproof rules` and `screenproof explain`.
