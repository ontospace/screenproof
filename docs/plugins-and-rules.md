# Plugins and rules

Extend Screenproof with declarative plugins and rules built on `@ontoapp/screenproof`. Built-in packs are exported from `@ontoapp/screenproof/plugins` (`ALL_BUILTIN_PLUGINS`), exposing **50 live rules across 7 packs**.

## Built-in rule catalog (50 rules, 7 packs)

### `@ontoapp/screenproof/core` (17 rules, preset: `recommended`)

| Rule ID                     | Category      | Default | Proof level        | Needs | Title                                                                  |
| --------------------------- | ------------- | ------- | ------------------ | ----- | ---------------------------------------------------------------------- |
| `core/statechart`           | `correctness` | `error` | `model-checked`    | —     | P1 statechart reachability, determinism, and dead-end freedom          |
| `core/layout-overlap`       | `correctness` | `error` | `interval-proved`  | `smt` | P2 layout non-overlap and containment                                  |
| `core/view-soundness`       | `correctness` | `error` | `static-ir-proved` | —     | P3 ViewIR state-coverage and soundness                                 |
| `core/focus-trap`           | `correctness` | `error` | `model-checked`    | —     | P4/P16a focus graph trap and Focus-Cliff freedom                       |
| `core/algebra-laws`         | `correctness` | `error` | `property-checked` | —     | P5 algebraic laws (idempotence, undo/redo, CRDT, collection, currency) |
| `core/session-types`        | `correctness` | `error` | `model-checked`    | —     | P6 session type duality and deadlock freedom                           |
| `core/routing`              | `correctness` | `error` | `static-ir-proved` | —     | P7 route round-trip, uniqueness, and auth guard coverage               |
| `core/i18n-cldr`            | `correctness` | `error` | `static-ir-proved` | —     | P8a dynamic i18n keys, CLDR plurals, placeholders, and BiDi safety     |
| `core/timing-dbm`           | `correctness` | `error` | `model-checked`    | —     | P9 DBM continuous-time automaton safety and deadlock freedom           |
| `core/plasticity`           | `correctness` | `error` | `model-checked`    | —     | P10 multi-surface behavioral plasticity equivalence                    |
| `core/postmessage-sandbox`  | `correctness` | `error` | `static-ir-proved` | —     | P21 postMessage origin checks, iframe sandbox, and OAuth safety        |
| `core/proto-clobber`        | `correctness` | `error` | `static-ir-proved` | —     | P23 prototype pollution and DOM clobbering hygiene                     |
| `core/sanitizer-safety`     | `correctness` | `error` | `static-ir-proved` | —     | P24a sanitizer transducer soundness and XSS sink guards                |
| `core/hydration-proof`      | `correctness` | `error` | `static-ir-proved` | —     | P28 HydrationProof SSR/CSR determinism and valid HTML nesting          |
| `core/signal-proof`         | `correctness` | `error` | `static-ir-proved` | —     | P29 SignalProof acyclicity, glitch freedom, and pure computed signals  |
| `core/streaming-crash-free` | `correctness` | `error` | `model-checked`    | —     | P30a streaming partial-schema safety and SSE abort FSM                 |
| `core/storage-lenses`       | `correctness` | `error` | `property-checked` | —     | P31 storage lens GetPut/PutGet/PutPut round-trip safety                |

### `@ontoapp/screenproof/react` (7 rules, preset: `recommended`)

| Rule ID                               | Category      | Default | Proof level        | Needs | Title                                                                      |
| ------------------------------------- | ------------- | ------- | ------------------ | ----- | -------------------------------------------------------------------------- |
| `react/lost-updates`                  | `correctness` | `error` | `static-ir-proved` | —     | P11 avoid batched lost updates with non-functional setState(state + delta) |
| `react/async-unmount-race`            | `correctness` | `error` | `static-ir-proved` | —     | P11 guard async useEffect callbacks against post-unmount state updates     |
| `react/strict-mode-idempotency`       | `correctness` | `error` | `static-ir-proved` | —     | P11 StrictMode double-mount effect cleanup idempotency                     |
| `react/effect-termination`            | `correctness` | `error` | `static-ir-proved` | —     | P11 prevent unconditional useEffect self-triggering update loops           |
| `react/ref-purity`                    | `correctness` | `warn`  | `static-ir-proved` | —     | P11 keep useRef.current reads/writes out of pure render bodies             |
| `react/sync-external-store-stability` | `correctness` | `error` | `static-ir-proved` | —     | P11 useSyncExternalStore snapshot referential stability and SSR snapshot   |
| `react/provider-key-composition`      | `correctness` | `error` | `static-ir-proved` | —     | P11 list key stability and provider composition hygiene                    |

### `@ontoapp/screenproof/a11y-strict` (8 rules, preset: `a11yStrict`)

| Rule ID                     | Category | Default | Proof level        | Needs | Title                                                                    |
| --------------------------- | -------- | ------- | ------------------ | ----- | ------------------------------------------------------------------------ |
| `a11y/text-expansion`       | `policy` | `error` | `static-ir-proved` | —     | P8b 40% text expansion non-clipping policy                               |
| `a11y/reflow`               | `policy` | `error` | `static-ir-proved` | —     | P12 320px / 400% zoom reflow safety                                      |
| `a11y/focus-not-obscured`   | `policy` | `error` | `interval-proved`  | —     | P13a Focus-Not-Obscured sticky/fixed overlay clearance                   |
| `a11y/contrast`             | `policy` | `error` | `interval-proved`  | —     | P14 WCAG 2.1/2.2 contrast (default), opt-in APCA, and CVD non-dependence |
| `a11y/reading-flow`         | `policy` | `error` | `static-ir-proved` | —     | P15 visual/DOM reading-flow and tab order alignment                      |
| `a11y/aria-live-anti-storm` | `policy` | `error` | `model-checked`    | —     | P16b aria-live pre-mount persistence and anti-storm throttling           |
| `a11y/motion-flash`         | `policy` | `error` | `static-ir-proved` | —     | P18a <= 3Hz photosensitivity flash limit and prefers-reduced-motion      |
| `a11y/rtl-bidi`             | `policy` | `error` | `interval-proved`  | —     | P18c dir="rtl" mirroring and BiDi logical CSS properties                 |

### `@ontoapp/screenproof/security-strict` (6 rules, preset: `securityStrict`)

| Rule ID                           | Category | Default | Proof level        | Needs | Title                                                                      |
| --------------------------------- | -------- | ------- | ------------------ | ----- | -------------------------------------------------------------------------- |
| `security/incontext-clickjacking` | `policy` | `error` | `interval-proved`  | —     | P13b InContext anti-clickjacking overlay and opacity checks                |
| `security/pii-taint`              | `policy` | `error` | `static-ir-proved` | —     | P19 PII/secret taint-to-sink hygiene and pre-submit barrier                |
| `security/xs-leak-headers`        | `policy` | `error` | `static-ir-proved` | —     | P22 XS-Leak multi-header isolation (COOP, CORP, frame-ancestors, nosniff)  |
| `security/trusted-types`          | `policy` | `error` | `static-ir-proved` | —     | P24b Trusted Types CSP directive and raw DOM sink avoidance                |
| `security/ocap`                   | `policy` | `error` | `static-ir-proved` | —     | P25 object-capability confinement for ambient host globals                 |
| `security/css-exfil`              | `policy` | `error` | `static-ir-proved` | —     | P26 CSS attribute-selector exfiltration and external url()/@import surface |

### `@ontoapp/screenproof/compliance` (5 rules, preset: `compliance`)

| Rule ID                                  | Category | Default | Proof level        | Needs | Title                                                               |
| ---------------------------------------- | -------- | ------- | ------------------ | ----- | ------------------------------------------------------------------- |
| `compliance/consent-cancel-symmetry`     | `policy` | `error` | `model-checked`    | —     | P20 consent and subscription cancellation path symmetry             |
| `compliance/prominence-parity`           | `policy` | `error` | `interval-proved`  | —     | P20 accept/reject visual prominence parity                          |
| `compliance/pre-consent-silence`         | `policy` | `error` | `static-ir-proved` | —     | P20 zero non-essential tracking or cookies before user consent      |
| `compliance/zero-drip-pricing`           | `policy` | `error` | `interval-proved`  | —     | P20 zero hidden fees or drip-pricing mismatches at checkout         |
| `compliance/critical-field-non-clipping` | `policy` | `error` | `interval-proved`  | —     | P18b critical price, fee, legal, and consent fields must never clip |

### `@ontoapp/screenproof/agentic` (4 rules, preset: `agentic`)

| Rule ID                       | Category | Default | Proof level        | Needs | Title                                                           |
| ----------------------------- | -------- | ------- | ------------------ | ----- | --------------------------------------------------------------- |
| `agentic/dual-lattice-ifc`    | `policy` | `error` | `static-ir-proved` | —     | P27 dual-lattice integrity and confidentiality IFC enforcement  |
| `agentic/hitl-toctou`         | `policy` | `error` | `static-ir-proved` | —     | P27 HITL single-use nonce and canonical argument digest binding |
| `agentic/monotonic-privilege` | `policy` | `error` | `static-ir-proved` | —     | P27 monotonic privilege attenuation without explicit user grant |
| `agentic/citation-grounding`  | `policy` | `error` | `static-ir-proved` | —     | P27 citation grounding against retrieved source documents       |

### `@ontoapp/screenproof/performance` (3 rules, preset: `performance`)

| Rule ID                              | Category | Default | Proof level        | Needs | Title                                                                    |
| ------------------------------------ | -------- | ------- | ------------------ | ----- | ------------------------------------------------------------------------ |
| `performance/cls-zero`               | `policy` | `error` | `interval-proved`  | —     | P17 zero Cumulative Layout Shift (CLS = 0) and explicit media dimensions |
| `performance/streaming-monotonicity` | `policy` | `error` | `property-checked` | —     | P30b zero-flicker monotonic streaming prefix refinement                  |
| `performance/dom-cardinality`        | `policy` | `error` | `static-ir-proved` | —     | P32 DOM cardinality and O(N^2) nested render fan-out guard               |

## Define a rule

Use `defineRule` to declare rule metadata, required engines, option schema, applicability, and runner logic.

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

Register `customPlugin` in `screenproof.config.ts`:

```ts
import { defineConfig, presets } from "@ontoapp/screenproof"
import { customPlugin } from "./screenproof-custom-plugin"

export default defineConfig({
  extends: [presets.recommended],
  plugins: [customPlugin],
})
```

## Declared engine needs

Every rule lists its required engines in `needs`. Calling an undeclared engine method on `ctx` throws an error at runtime.

Valid `EngineNeed` values:

- `"ast"` — `ctx.ast(relPath)` (cached and shallow-frozen)
- `"hir"` — `ctx.hir(relPath)` (cached and shallow-frozen)
- `"view-ir"` — `ctx.viewIr(relPath)` (cached and shallow-frozen)
- `"smt"` — `ctx.smt.check(smt2, opts?)` (memoized by FNV-1a digest of logic, timeout, seed, solver tag, and query)
- `"bayleaf"` — `ctx.bayleaf.prove(dfySource, opts?)` (mints an unforgeable `EngineReceipt` on `verified` or `proved`)
- `"interval"` — `ctx.interval.verify(label, ok, assertionCount)`
- `"model-checker"` — `ctx.modelChecker.record(label, assertionCount, status?)`
- `"browser"` — `ctx.browser` (present only when a browser provider is supplied)

`ctx.dfa.record(label, assertionCount)` records DFA checker receipts without external solver calls.

## Option schemas

`optionsSchema` uses a zero-dependency JSON-Schema subset:

- Property types: `"boolean"`, `"number"`, `"string"`, `"array"`, `"object"`.
- Constraints: `min`, `max`, `enum`, `required`, and `additionalProperties`.

`validateRuleOptions(schema, options)` returns string errors for missing required keys, wrong types, out-of-bounds numbers, invalid enum values, and unknown keys when `additionalProperties` is `false`.

## Running rules programmatically

```ts
import { runRules } from "@ontoapp/screenproof"
import { createVerifyProviders } from "@ontoapp/screenproof/verify"

const receipt = await runRules({
  target: "web-app",
  project: {
    rootDir: process.cwd(),
    files: ["src/App.tsx"],
    readFile: (relPath) => /* read UTF-8 text */,
  },
  config: { extends: ["recommended"], plugins: [customPlugin] },
  builtInPlugins: [],
  providers: createVerifyProviders(),
})
```

See [Proof levels](./proof-levels.md) for how `runRules` enforces `EngineReceipt` tokens and [CLI reference](./cli-reference.md) for `screenproof rules` and `screenproof explain`.
