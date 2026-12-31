<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="./assets/logo-dark.png" />
    <source media="(prefers-color-scheme: light)" srcset="./assets/logo-light.png" />
    <img alt="@ontoapp/screenproof" src="./assets/logo-light.png" width="276" height="72" />
  </picture>
</p>

<h3 align="center">Formal verification for TypeScript UIs, powered by Bayleaf.</h3>

<p align="center">
  Prove UI invariants with <a href="https://github.com/ontospace/bayleaf">Bayleaf</a>, model checking, and static analysis across React, Expo, Effect UI, Exact, and plain TypeScript.
</p>

## Why Bayleaf

Screenproof runs its formal UI machine proofs on **Bayleaf**, our fast Rust-native Dafny verification engine (with `@ontoapp/bayleaf` WASM support when a native binary isn't installed). Flat-export UI machines (`init`, `update`, `invariant`) compile straight from TypeScript AST to SSA-HIR to Dafny and prove inside Bayleaf with zero `.NET` runtime and zero `lsc` setup. Every proof emits a verifiable receipt, and every violation returns a concrete counterexample.

## Install

```sh
bun add -d @ontoapp/screenproof
```

Or with npm:

```sh
npm install -D @ontoapp/screenproof
```

Requires Node `>= 22.5.0` or Bun `>= 1.4.0`. Framework and solver packages (`@ontoapp/bayleaf`, `react`, `react-native`, `effect`, `eslint`, `typescript`, `@anomaly/tear`) are optional peer dependencies. Install only the ones you use.

## Quick start

```sh
# One command: run static, formal, extract, deep, prove, fuzz, and plugins in a single pass
bunx screenproof check src/

# Shorthand: omit `check` when passing a path
bunx screenproof src/

# Include live browser verification (geometry, focus, reflow, CLS, headers, jank)
bunx screenproof check src/ --crawl http://127.0.0.1:3000

# Skip individual steps when iterating fast
bunx screenproof check src/ --skip deep,fuzz
bunx screenproof check src/ --no-smt --no-fuzz

# Check your environment (runtime, Bayleaf, TypeScript, browser binaries, config)
bunx screenproof doctor
```

Standalone step aliases (`screenproof prove`, `screenproof fuzz`, `screenproof crawl`, `screenproof diff`, `screenproof statechart`) remain available when you want to run one stage by itself.

With npm, replace `bunx` with `npx`.

## Heisenbugs linters miss (caught by formal verification)

TypeScript and standard linters pass every snippet below. Run `bunx screenproof check example-bugs/` to reproduce every finding and counterexample against the curated suite in [example-bugs/README.md](./example-bugs/README.md).

**React (`react/EffectLoop.tsx`)** passes `react-hooks/exhaustive-deps`, then re-renders forever:

```tsx
useEffect(() => {
  setCount(count + 1)
}, [count])
```

```text
react/EffectLoop.tsx
  error [react/effect-termination]:11 Effect updates dependency "count" unconditionally, creating a non-terminating re-render cycle (count -> count).
    ┌─ trace
    │ counterexample: k=8: count=0 -> count=1 -> count=2 -> count=3 -> count=4 -> count=5 -> count=6 -> count=7
    └─
```

**Expo / React Native (`expo/FeedRefresh.tsx`)** sets state after an unmounted fetch and leaks duplicate requests in StrictMode:

```tsx
useEffect(() => {
  fetch(`https://api.example.com/feed/${encodeURIComponent(topic)}`)
    .then((res) => res.json() as Promise<readonly FeedItem[]>)
    .then((rows) => {
      setItems(rows)
    })
}, [topic])
```

```text
expo/FeedRefresh.tsx
  error [react/strict-mode-idempotency]:17 Effect acquires inFlightFetches (fetch) without matching teardown; StrictMode double-mount leaks duplicate resources.
    ┌─ trace
    │ counterexample: StrictMode: mount(1) -> unmount(leak=1) -> mount(2): active=fetch x2
    └─
  error [react/async-unmount-race]:20 Setter "setItems" after then at line 17 is not guarded by a cancelled/AbortController check with effect cleanup.
    ┌─ trace
    │ counterexample: mount -> start then@17 -> unmount -> resolve -> setItems(...) executes on unmounted component
    └─
```

**Effect UI (`effect/PaymentRuntime.ts`)** drops a `Layer` wiring and skips in-flight cancellation for `switch` commands:

```ts
export const saveProfile = Command.Service({ id: "save-profile", concurrency: "switch" })

export const runCheckout = (cents: number): Promise<void> =>
  Effect.runPromise(
    Effect.gen(function* () {
      const gateway = yield* PaymentGateway
      yield* gateway.charge(cents)
    })
  )
```

```text
effect/PaymentRuntime.ts
  warn [effect/missing-layer-dependency]:24 Effect service "PaymentGateway" is yielded before a run boundary with no matching Layer/provideService in "effect/PaymentRuntime.ts".

effect/PaymentRuntime.ts:save-profile
  error [screenproof/effect-command-switch-race] Command.Service "save-profile" (switch) violated concurrency invariant: Invariant violated after "http:cmd1_commit"..
```

**Exact (`exact/TabSelection.ts`)** looks clean until `open` -> `selectNext` -> `close` leaves `selected >= count`. **Bayleaf** refutes the invariant directly:

```ts
if (msg.kind === "close") {
  const nextCount = state.count > 1 ? state.count - 1 : 1
  return { state: { count: nextCount, selected: state.selected } }
}
export const invariant = (state: State): boolean => state.count >= 1 && state.selected >= 0 && state.selected < state.count
```

```text
exact/TabSelection.ts
  error [prove/refuted] Counterexample:
  _module.Msg.Msg_close = DafnyDt!val!1
  v_10__0 = DafnyDt!val!1
  _module.Msg.Msg_selectNext = DafnyDt!val!2
  v_9__0 = DafnyDt!val!4
  _module.Msg.Msg_open = DafnyDt!val!0
  poly!5 = true
```

**Plain TypeScript (`typescript/OriginBridge.ts`, `ProtoMerge.ts`, `ScrollJank.ts`, `CheckoutMath.ts`)** catches spoofable `postMessage` origin guards via NFA-to-DFA compilation, incomplete prototype-pollution guards, loop-carried forced reflow exceeding the 16.67ms frame budget, and negative checkout totals:

```text
typescript/OriginBridge.ts
  error [core/postmessage-sandbox]:6 Origin guard accepts unauthorized origin "https://app.example.com.attacker.test".
    ┌─ trace
    │ counterexample: Spoofable origin: https://app.example.com.attacker.test
    └─

typescript/ProtoMerge.ts
  error [core/proto-clobber]:8 Dynamic write "target[key] = ..." lacks dominating guard excluding constructor, prototype.

typescript/ScrollJank.ts
  error [deep/jank/frame-budget-exceeded]:17 Frame budget exceeded in "scroll:onScroll": at N=47 items, projected frame = 16.95ms > 16.67ms (script=0.5ms, reflow=16.45ms, paint=0ms).

typescript/CheckoutMath.ts
  error [deep/systems/financial-negative-total]:7 Pricing function 'calculateTotal' can produce a negative total under valid discounts.
    ┌─ trace
    │ counterexample: subtotal=0.0, couponAmount=1.0, discountPct=0.0
    └─
```

### Pair with ESLint or Oxlint

Screenproof works best when paired with `@ontoapp/screenproof/eslint`. Installing `@ontoapp/screenproof/eslint` does **not** replace `screenproof check`, `screenproof prove`, or `screenproof crawl`; it adds fast syntax-level checks in your editor and linter while the CLI runs Bayleaf, model-checking, automata, data-flow, and browser engines.

```ts
import { withScreenproof } from "@ontoapp/screenproof/eslint"

export default withScreenproof({
  // your existing Oxlint config
})
```

See [ESLint and Oxlint](./docs/eslint-and-oxlint.md) for ESLint 9 flat configs, Oxlint presets, and peer requirements.

## How formal verification of UI works

Linters inspect one syntax pattern at a time. Unit and E2E tests check a small sample of paths, viewports, and timings. Screenproof extracts a model from your TypeScript/TSX ASTs, reducers, routes, CSS, locale catalogs, and optional JSON specs, checks every reachable state or range inside that model, and emits a concrete counterexample when a property fails.

Every claim in a `VerificationReceipt` carries an exact proof level (and `inconclusive` appears as a finding severity when a solver times out, is missing, or hits a cap):

| Level                   | What it guarantees                                                                   | What it does not cover                                               |
| ----------------------- | ------------------------------------------------------------------------------------ | -------------------------------------------------------------------- |
| `smt-proved`            | Holds for all inputs in the modeled subset, verified by Bayleaf                      | Unmodeled code, native browser rendering, external APIs              |
| `interval-proved`       | Numeric bounds hold over full intervals (contrast, touch targets, viewport ranges)   | Rendered pixels outside the supplied snapshot or CSS model           |
| `model-checked`         | Holds across every reachable state in the modeled statechart, graph, or protocol     | States or transitions omitted from the model                         |
| `bounded-model-checked` | Holds up to the configured step, depth, or interleaving bound                        | Failures needing longer sequences or more concurrent events          |
| `static-ir-proved`      | Verified structurally over parsed AST, HIR, or ViewIR                                | Dynamic behavior hidden behind runtime indirection or remote imports |
| `ast-pattern`           | Matched a concrete syntax pattern in source, HTML, or JSX (for example JSX audits)   | Full data-flow or semantic equivalence                               |
| `property-checked`      | No failure found across the reported fuzz `runs` and `seed`                          | Unsampled message sequences or states                                |
| `certifying-runtime`    | The executed output passed a runtime predicate check                                 | Unexecuted inputs or branches                                        |
| `runtime-monitored`     | Observed dispatches preserved `invariant` at runtime                                 | Transitions that did not execute                                     |
| `oracle-checked`        | Inspected live DOM snapshots or browser telemetry passed the oracle check            | Unvisited routes, dynamic states, or unseen viewport sizes           |
| `inconclusive` (status) | Finding severity emitted when a solver is missing, times out, or hits a resource cap | Not a pass; fails with exit code `3` when `--strict` is set          |

Internal note: Bayleaf handles Dafny UI machine proofs directly (via native binary or `@ontoapp/bayleaf` WASM). Standalone Z3 is used only under the hood for linear arithmetic, frame-budget, and financial bounded model checks.

Static proofs do not execute Blink, WebKit, or Gecko layout engines, remote APIs, or product copy. Every receipt lists those gaps in `receipt.trustBoundary`. Pair `screenproof check` and `screenproof prove` with `screenproof crawl` for live browser pixels and telemetry. See [Proof levels](./docs/proof-levels.md) and [Deep verification](./docs/deep-verification.md).

## Common recipes

### Check environment readiness

```sh
bunx screenproof doctor
bunx screenproof doctor --json
```

Reports runtime version, `bayleaf`, `typescript`, Chromium / `blood-browser`, local config, and optional fallback solver status.

### Upload SARIF to GitHub Code Scanning

```sh
bunx screenproof check src/ --format sarif > screenproof.sarif
```

See [CI and release](./docs/ci-and-release.md) for the reusable action, GitHub annotations (`--format github`), and upload workflow.

### Adopt incrementally with a baseline

```sh
# Record existing findings once
bunx screenproof check src/ --update-baseline screenproof.baseline.json

# Suppress baselined fingerprints and fail only on new findings
bunx screenproof check src/ --baseline screenproof.baseline.json
```

### Scope checks to changed or staged files

```sh
# Modified relative to HEAD (good for PR loops)
bunx screenproof check . --changed

# Staged files in the git index (good for pre-commit hooks)
bunx screenproof check . --staged

# Filter by rule ID glob or substring
bunx screenproof check src/ --rule 'react/*' --rule 'deep/security/*'
```

### Preview and apply safe auto-fixes

```sh
bunx screenproof check src/ --fix --dry-run
bunx screenproof check src/ --fix
```

### Configure with `$schema` and file `overrides`

Create `screenproof.config.json` (or `.jsonc`, `.mjs`, `.ts`, `.mts`, `.cts`) with `bunx screenproof init`:

```json
{
  "$schema": "https://onto.space/schemas/screenproof.config.schema.json",
  "extends": ["recommended", "a11yStrict", "securityStrict"],
  "rules": {
    "a11y/motion-flash": "warn"
  },
  "overrides": [
    {
      "files": ["src/legacy/**"],
      "rules": {
        "react/ref-purity": "off"
      }
    }
  ],
  "ignore": ["**/generated/**"],
  "engines": {
    "maxStates": 50000,
    "maxZones": 10000,
    "browserEngine": "auto"
  }
}
```

See [Config and presets](./docs/config-and-presets.md).

### Run build-time checks in Vite, Next.js, or Expo

`@ontoapp/screenproof/bundler` adds build-time verification hooks that do not inject runtime overlays:

```ts
// vite.config.ts
import { defineConfig } from "vite"
import { viteScreenproof } from "@ontoapp/screenproof/bundler"

export default defineConfig({
  plugins: [viteScreenproof({ skipSmt: true })],
})
```

See [Bundler integration](./docs/bundler.md) for `viteScreenproof`, `nextScreenproof`, and `withExpoScreenproof`.

## Presets

Screenproof enables `recommended` by default and keeps stricter policy packs opt-in:

| Preset           | Default | Focus                                                      |
| ---------------- | ------- | ---------------------------------------------------------- |
| `recommended`    | On      | Core correctness and React rules (17 core + 7 React)       |
| `a11yStrict`     | Off     | Text expansion, reflow, focus clearance, contrast, motion  |
| `securityStrict` | Off     | Clickjacking, PII taint, headers, Trusted Types, oCap, CSS |
| `compliance`     | Off     | Consent symmetry, prominence parity, pricing, legal text   |
| `agentic`        | Off     | Dual-lattice IFC, approval binding, privilege, grounding   |
| `performance`    | Off     | Layout shift, monotonic streaming, DOM cardinality         |
| `all`            | Off     | Enables all 50 built-in plugin rules                       |

In addition to the 50 plugin rules, `screenproof rules --profile all` lists all 167 catalog IDs including `jsx-audit`, `deep/*`, `effect/*`, `prove/*`, and `browser/*`.

## Docs

- [Getting started](./docs/getting-started.md)
- [Deep verification](./docs/deep-verification.md)
- [Bundler integration](./docs/bundler.md)
- [Config and presets](./docs/config-and-presets.md)
- [Plugins and rules](./docs/plugins-and-rules.md)
- [CLI reference](./docs/cli-reference.md)
- [Browser oracle](./docs/browser-oracle.md)
- [ESLint and Oxlint](./docs/eslint-and-oxlint.md)
- [React](./docs/react.md)
- [Expo and React Native](./docs/expo.md)
- [Effect UI](./docs/effect-ui.md)
- [Exact contracts](./docs/exact.md)
- [Proof levels](./docs/proof-levels.md)
- [CI and release](./docs/ci-and-release.md)
- [AGENTS.md](./AGENTS.md)

## License

MIT. See [LICENSE](./LICENSE).
