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

## How it works

Linters check one syntax pattern at a time. Unit and E2E tests sample a handful of paths and viewports. Screenproof extracts models from your TypeScript/TSX code, state machines, routes, CSS, and async flows, then checks every reachable state or range inside those models and emits a concrete, human- and agent-readable counterexample when a property fails.

For UI state machines and framework contracts, Screenproof compiles TypeScript straight to Dafny and verifies it with **Bayleaf**, our super-fast Dafny prover. It ships Bayleaf-verified contract kernels for **React**, **Expo**, **Effect UI**, and **Exact** (kept current by weekly release-conformance CI), plus zero-config React 19 contract verifiers covering `useSyncExternalStore`, `useReducer` `Object.is` bailout, `startTransition` async scopes, `useOptimistic`, refs, hydration, `<Activity>`, and Server/Client boundaries. Across the rest of your frontend, Screenproof runs inter-component cycle analysis, bounded model checking, symbolic CSS checks, data-flow analysis, and optional live browser verification.

Every finding includes a clear explanation, source location, and actionable fix. See [Proof levels](./docs/proof-levels.md), [Deep verification](./docs/deep-verification.md), and [Framework kernels](./docs/framework-kernels.md) for what each engine proves and what stays outside its trust boundary.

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

## Heisenbugs linters miss

Every file below compiles cleanly with TypeScript and passes standard lint rules (`react-hooks/exhaustive-deps` included). Run `bunx screenproof check example-bugs/` to reproduce every finding against the curated suite in [example-bugs/README.md](./example-bugs/README.md).

**React (`react/SearchPage.tsx` + `react/FilterBar.tsx`)** looks clean in each file separately, yet `setFilters({ ...next })` breaks `Object.is` bailout across components and loops forever:

```text
react/FilterBar.tsx
  error [deep/react/react-tree-ping-pong-divergence]:18 Inter-component render/effect ping-pong cycle detected across [SearchPage -> FilterBar]: fresh object/array/closure allocation breaks Object.is bailout every commit.
    help: Derive the synchronized value during render instead of bouncing updates via `useEffect`.
```

**React 19 (`react/ConcurrentFeed.tsx`)** uses an index-based `useOptimistic` reducer that clobbers the wrong item when a concurrent delete shifts array positions:

```text
react/ConcurrentFeed.tsx
  error [deep/react/concurrent-optimistic-rollback-clobber]:19 useOptimistic reducer uses index-based updates that do not commute with concurrent deletion/insertion (rollback clobber risk).
    ┌─ trace
    │ counterexample: deleteAt(0) before replaceAt(1) shifts target index 1 -> 0; replaceAt(1) clobbers wrong/missing item
    └─
    help: Use `useOptimistic` or key rollbacks by mutation ID instead of overwriting full state.
```

**Expo / React Native (`expo/OfflineCartSync.tsx` + `expo/AccountSheet.tsx`)** catches an optimistic wholesale `ctx.prev` rollback that erases a concurrent committed mutation, plus a cross-component `useState` leak across `selectedUserId` changes:

```text
expo/AccountSheet.tsx
  error [deep/react/identity-leak-missing-key]:14 Missing key={selectedUserId} along [AccountSheet -> MemberTabs -> NotesDraft]: NotesDraft.useState(initialNote) retains stale "draft" state across identity changes.
    ┌─ trace
    │ counterexample: Mount(selectedUserId="alice") -> edit "draft" -> prop change selectedUserId="bob": reused fiber keeps alice's state instead of fresh bob mount (missing key={selectedUserId} at expo/AccountSheet.tsx:14).
    └─

expo/OfflineCartSync.tsx
  error [deep/concurrency/optimistic-wholesale-rollback]:20 useMutation restores wholesale snapshot on error, erasing concurrent committed mutations.
    ┌─ trace
    │ counterexample: M1 onMutate -> M2 commit -> M1 500 rollback erases M2
    └─
```

**Effect UI (`effect/PaymentRuntime.ts` + `effect/InfiniteFeed.ts`)** catches an uncancelled `switch` race, a missing `Layer` dependency, stale page mixing after filter changes, and an incomplete stream revocation lifecycle:

```text
effect/PaymentRuntime.ts
  warn [effect/missing-layer-dependency]:24 Effect service "PaymentGateway" is yielded before a run boundary with no matching Layer/provideService in "effect/PaymentRuntime.ts".

effect/PaymentRuntime.ts:save-profile
  error [screenproof/effect-command-switch-race] Command.Service "save-profile" (switch) has a race condition: an older in-flight request can finish after a newer request and overwrite the latest state (cancel previous request on switch).

effect/InfiniteFeed.ts:activity-feed
  error [screenproof/effect-infinite-page-reset-race] InfiniteService "activity-feed" can display stale pages from a previous filter after the filter changes.
```

**Exact (`exact/TabSelection.ts` + `exact/EscrowLedger.ts`)** uses Bayleaf to refute multi-step state-machine invariants and prints the shortest concrete trace:

```text
exact/TabSelection.ts
  error [prove/refuted] Invariant violated after message "close" (refuted by Bayleaf).
    ┌─ trace
    │ counterexample: Start { count: 1, selected: 0 } -> open -> { count: 2, selected: 0 } -> selectNext -> { count: 2, selected: 1 } -> close -> { count: 1, selected: 1 } (invariant violated)
    └─

exact/EscrowLedger.ts
  error [prove/refuted] Invariant violated after message "release(amount: 5)" (refuted by Bayleaf).
    ┌─ trace
    │ counterexample: Start { available: 100, reserved: 0, spent: 0, limit: 100 } -> reserve(amount: 1) -> { available: 99, reserved: 1, spent: 0, limit: 100 } -> release(amount: 5) -> { available: 104, reserved: -4, spent: 0, limit: 100 } (invariant violated)
    └─
```

**Plain TypeScript (`typescript/`)** synthesizes spoofable `postMessage` origins, proves CSS stacking-context occlusion across responsive viewports, catches multi-tenant logout leaks, and finds exception-path resource leaks:

```text
typescript/OriginBridge.ts
  error [core/postmessage-sandbox]:6 Origin guard accepts unauthorized origin "https://app.example.com.attacker.test".
    ┌─ trace
    │ counterexample: Spoofable origin: https://app.example.com.attacker.test
    └─

typescript/ResponsiveHeader.tsx
  error [deep/systems/css-stacking-context-occlusion]:12 Overlay div.dropdown.absolute (z-index: 50) is trapped in stacking context div.will-change-transform.relative (will-change: transform) and occluded by header.sticky.top-0 (z-index: 10).
    ┌─ trace
    │ counterexample: vw=320, vh=480, fontScale=1
    └─

typescript/WorkspaceSwitchLeak.ts
  error [deep/security/tenant-purge/uncleared-state]:7 State cell 'tenantDocs' (module-let) is neither cleared on all reset paths nor keyed by tenant/org/user ID.

typescript/MediaPreviewLeak.ts
  error [deep/systems/resource-leak-early-return]:8 objectURL 'url' acquired at line 8 leaks: early return at line 10 skips release
```

### Pair with ESLint or Oxlint

Screenproof works best when paired with `@ontoapp/screenproof/eslint`. Installing `@ontoapp/screenproof/eslint` does **not** replace `screenproof check`, `screenproof prove`, or `screenproof crawl`; it adds fast syntax-level checks in your editor and linter while the CLI runs Bayleaf, model checking, automata, data-flow, and browser engines.

```ts
import { withScreenproof } from "@ontoapp/screenproof/eslint"

export default withScreenproof({
  // your existing Oxlint config
})
```

See [ESLint and Oxlint](./docs/eslint-and-oxlint.md) for ESLint 9 flat configs, Oxlint presets, and peer requirements.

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
- [Framework kernels](./docs/framework-kernels.md)
- [Deep verification](./docs/deep-verification.md)
- [Bundler integration](./docs/bundler.md)
- [Config and presets](./docs/config-and-presets.md)
