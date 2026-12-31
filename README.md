<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="./assets/logo-dark.png" />
    <source media="(prefers-color-scheme: light)" srcset="./assets/logo-light.png" />
    <img alt="@ontoapp/screenproof" src="./assets/logo-light.png" width="276" height="72" />
  </picture>
</p>

<h3 align="center">Formal verification for TypeScript UIs.</h3>

<p align="center">
  Prove UI invariants with SMT solving, model checking, and static analysis across React, Expo, Effect UI, Exact, and plain TypeScript.
</p>

## Install

```sh
bun add -d @ontoapp/screenproof
```

Or with npm:

```sh
npm install -D @ontoapp/screenproof
```

Requires Node `>= 22.5.0` or Bun `>= 1.4.0`. Framework and solver packages (`react`, `react-native`, `effect`, `eslint`, `@ontoapp/bayleaf`, `typescript`, `@anomaly/tear`) are optional peer dependencies. Install only the ones you use.

## Quick start

```sh
# Check source files without a config file
bunx screenproof check src/

# Crawl a running dev server for geometry, focus, reflow, CLS, headers, and jank
bunx screenproof crawl http://127.0.0.1:3000

# Prove pure UI state machines with Bayleaf and Z3
bunx screenproof prove src/

# Fuzz a UI machine with deterministic seeds
bunx screenproof fuzz src/machine.ts

# Check your environment (runtime, Z3, Bayleaf, TypeScript, browser binaries, config)
bunx screenproof doctor
```

With npm, replace `bunx` with `npx`.

Default `pretty` output shows source code frames, underlined spans, counterexample traces, a collapsed proof count, and timing:

```text
src/components/EffectLoop.buggy.tsx
  error [react/effect-termination]:4 Effect updates dependency "count" unconditionally, creating a non-terminating re-render cycle (count -> count).
    3 │   useEffect(() => {
  > 4 │     setCount(count + 1)
      │     ^~~~~~~~~~~~~~~~~~~
    5 │   }, [count])
    ┌─ trace
    │ counterexample: k=8: count=0 -> count=1 -> count=2 -> count=3 -> count=4 -> count=5 -> count=6 -> count=7
    └─
    help: Remove self-updating dependencies from `useEffect` or derive the state during render instead.

src/components/Poller.buggy.tsx
  error [react/strict-mode-idempotency]:3 Effect acquires subscriptions (window.addEventListener) without matching teardown; StrictMode double-mount leaks duplicate resources.
    2 │   useEffect(() => {
  > 3 │     window.addEventListener("resize", () => {})
      │     ^~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
    4 │     setInterval(() => {}, 1000)
    ┌─ trace
    │ counterexample: StrictMode: mount(1) -> unmount(leak=1) -> mount(2): active=window.addEventListener x2
    └─
    help: Return a cleanup function from `useEffect` that removes listeners, timers, or subscriptions registered inside.

Proved: 3 claim(s) (run with --verbose to list)
10 error(s), 1 warning(s), 3 proved across 6 file(s) in 0.67s
```

### Pair with ESLint or Oxlint

Screenproof works best when paired with `@ontoapp/screenproof/eslint`. Installing `@ontoapp/screenproof/eslint` does **not** replace `screenproof check`, `screenproof prove`, or `screenproof crawl`; it adds fast syntax-level checks in your editor and linter while the CLI runs the solver, model-checking, automata, data-flow, and browser engines.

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
| `smt-proved`            | Holds for all inputs in the modeled subset, verified by Bayleaf or Z3                | Unmodeled code, native browser rendering, external APIs              |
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

Static proofs do not execute Blink, WebKit, or Gecko layout engines, remote APIs, or product copy. Every receipt lists those gaps in `receipt.trustBoundary`. Pair `screenproof check` and `screenproof prove` with `screenproof crawl` for live browser pixels and telemetry. See [Proof levels](./docs/proof-levels.md) and [Deep verification](./docs/deep-verification.md).

## Common recipes

### Check environment readiness

```sh
bunx screenproof doctor
bunx screenproof doctor --json
```

Reports runtime version, `z3`, `bayleaf`, `typescript`, Chromium / `blood-browser`, and local config status.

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
    "z3TimeoutMs": 5000,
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
