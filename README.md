<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="./assets/logo-dark.png" />
    <source media="(prefers-color-scheme: light)" srcset="./assets/logo-light.png" />
    <img alt="@ontoapp/screenproof" src="./assets/logo-light.png" width="276" height="72" />
  </picture>
</p>

<h3 align="center">Formal verification for TypeScript UIs, powered by Bayleaf.</h3>

<p align="center">
  Prove invariants across React, Expo, Effect UI, Exact, and plain TypeScript with Dafny proofs, model checking, static analysis, and an optional live browser oracle.
</p>

## How it works

Linters check one syntax pattern at a time. Unit and E2E tests sample a handful of paths and viewports. Screenproof extracts models from your TypeScript/TSX, state machines, routes, CSS, and async flows, checks every reachable state or range inside those models, and prints a concrete human- and agent-readable counterexample when a property fails.

- **Bayleaf proofs & framework kernels:** Compiles UI state machines straight to Dafny and verifies them with **Bayleaf**, our super-fast Dafny prover. Ships Bayleaf-verified contract kernels for **React**, **Expo**, **Effect UI**, and **Exact**, kept current by weekly conformance CI.
- **Deep static & model-checking engines:** Runs inter-component React and React 19 contract verifiers, async/cache concurrency checks, auth/RSC/multi-tenant security analysis, symbolic CSS solving, resource typestate, financial/CRDT BMC, and jank detection.
- **Optional live browser oracle:** `--crawl <url>` confirms geometry, focus, reflow, CLS, security headers, and `rAF` frame drops against a real rendered page.

See [Proof levels](./docs/proof-levels.md), [Deep verification](./docs/deep-verification.md), and [Framework kernels](./docs/framework-kernels.md) for what each engine proves and what stays outside its trust boundary.

## Install

```sh
bun add -d @ontoapp/screenproof
# or
npm install -D @ontoapp/screenproof
```

Requires Node `>= 22.5.0` or Bun `>= 1.4.0`. Framework and solver packages (`@ontoapp/bayleaf`, `react`, `react-native`, `effect`, `eslint`, `typescript`, `@anomaly/tear`) are optional peer dependencies—install only what you use.

## Quick start

```sh
bunx screenproof check src/                              # run all static, formal, deep, prove, fuzz & plugin checks
bunx screenproof check src/ --crawl http://127.0.0.1:3000  # also run live browser checks
bunx screenproof check src/ --fix                        # apply safe AST auto-fixes
bunx screenproof doctor                                  # check runtime, Bayleaf, TypeScript, browser & config
```

Shorthand `screenproof src/` omits `check`; add `--skip deep,fuzz` or `--no-smt --no-fuzz` for faster loops. Standalone aliases (`prove`, `fuzz`, `crawl`, `diff`, `statechart`) run single stages. With npm, replace `bunx` with `npx`.

## What it catches

| Area                                  | Examples                                                                                                                                                                                                                                 |
| ------------------------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| **State machines & Bayleaf proofs**   | Multi-step invariant violations, vacuous proofs, dead transitions, and framework kernel drift                                                                                                                                            |
| **React & React 19 contracts**        | Cross-component effect ping-pong, `useSyncExternalStore` tearing, `useOptimistic` clobbers, `useReducer` bailout mutations, post-`await` transition scope loss, identity leaks, hydration mismatches, `<Activity>` & RSC boundary errors |
| **Async concurrency, caches & tabs**  | Uncancelled `switch` races, stale responses, wholesale optimistic rollbacks, missing `AbortSignal`, double submits, IndexedDB tx auto-commit, SW chunk skew                                                                              |
| **Security, auth & RSC**              | Spoofable `postMessage` origins, Login CSRF, IdP mix-up, PKCE leaks, WebAuthn gaps, unauthenticated `"use server"` actions, tenant-purge leaks, XS-Leaks                                                                                 |
| **CSS, resources, billing & schemas** | Stacking-context occlusion, `fixed`-in-transform traps, `objectURL`/handle leaks, `SharedArrayBuffer` races, float currency math, lossy undo, non-commutative CRDT merges, client/server schema drift                                    |
| **Browser jank & live DOM oracle**    | Forced reflow loops, non-composited animations, frame-budget overruns, CLS, obscured focus, horizontal overflow, low contrast, missing security headers                                                                                  |

## Heisenbugs linters miss

Every file below compiles cleanly and passes standard lint rules (`react-hooks/exhaustive-deps` included).

**React (`react/SearchPage.tsx` + `react/FilterBar.tsx`)** breaks `Object.is` bailout across two components and loops forever:

```text
react/FilterBar.tsx
  error [deep/react/react-tree-ping-pong-divergence]:18 Inter-component render/effect ping-pong cycle detected across [SearchPage -> FilterBar]: fresh object/array/closure allocation breaks Object.is bailout every commit.
```

**Exact (`exact/TabSelection.ts`)** refutes a multi-step invariant in Bayleaf and prints the shortest trace:

```text
exact/TabSelection.ts
  error [prove/refuted] Invariant violated after message "close" (refuted by Bayleaf).
    ┌─ trace
    │ counterexample: Start { count: 1, selected: 0 } -> open -> { count: 2, selected: 0 } -> selectNext -> { count: 2, selected: 1 } -> close -> { count: 1, selected: 1 } (invariant violated)
    └─
```

**Effect UI (`effect/PaymentRuntime.ts`)** catches an uncancelled `switch` race overwriting newer state:

```text
effect/PaymentRuntime.ts:save-profile
  error [screenproof/effect-command-switch-race] Command.Service "save-profile" (switch) has a race condition: an older in-flight request can finish after a newer request and overwrite the latest state (cancel previous request on switch).
```

**Plain TypeScript (`typescript/OriginBridge.ts`)** synthesizes a spoofable origin that bypasses `includes(...)`:

```text
typescript/OriginBridge.ts
  error [core/postmessage-sandbox]:6 Origin guard accepts unauthorized origin "https://app.example.com.attacker.test".
    ┌─ trace
    │ counterexample: Spoofable origin: https://app.example.com.attacker.test
    └─
```

Run `bunx screenproof check example-bugs/` to reproduce all 16 bugs across React, React 19, Expo, Effect UI, Exact, and plain TypeScript (see [example-bugs/README.md](./example-bugs/README.md)).

## Pair with ESLint or Oxlint

Screenproof works best when paired with `@ontoapp/screenproof/eslint`. Installing `@ontoapp/screenproof/eslint` does **not** replace `screenproof check`, `screenproof prove`, or `screenproof crawl`; it adds fast syntax-level checks in your editor while the CLI runs Bayleaf, model checking, data-flow, and browser engines.

```ts
import { withScreenproof } from "@ontoapp/screenproof/eslint"

export default withScreenproof({
  // your existing Oxlint config
})
```

See [ESLint and Oxlint](./docs/eslint-and-oxlint.md) for ESLint 9 flat configs, Oxlint presets, and peer requirements.

## Workflows & configuration

```sh
bunx screenproof check . --changed                                    # PR loop: files modified vs HEAD
bunx screenproof check . --staged                                     # pre-commit: staged files only
bunx screenproof check src/ --update-baseline screenproof.baseline.json
bunx screenproof check src/ --baseline screenproof.baseline.json      # fail only on new findings
bunx screenproof check src/ --fix --dry-run                           # preview safe AST auto-fixes
bunx screenproof check src/ --format sarif > screenproof.sarif        # GitHub Code Scanning
bunx screenproof check src/ --rule 'react/*' --rule 'deep/security/*' # filter by rule glob
```

Create `screenproof.config.json` (or `.jsonc`, `.mjs`, `.ts`, `.mts`, `.cts`) with `bunx screenproof init`:

```json
{
  "$schema": "https://onto.space/schemas/screenproof.config.schema.json",
  "extends": ["recommended", "a11yStrict", "securityStrict"],
  "rules": { "a11y/motion-flash": "warn" },
  "overrides": [{ "files": ["src/legacy/**"], "rules": { "react/ref-purity": "off" } }],
  "ignore": ["**/generated/**"]
}
```

For build-time hooks without runtime overlays, use `viteScreenproof`, `nextScreenproof`, or `withExpoScreenproof` from `@ontoapp/screenproof/bundler` (see [Bundler integration](./docs/bundler.md)).

## Presets

| Preset           | Default | Focus                                                      |
| ---------------- | ------- | ---------------------------------------------------------- |
| `recommended`    | On      | Core correctness and React rules (17 core + 7 React)       |
| `a11yStrict`     | Off     | Text expansion, reflow, focus clearance, contrast, motion  |
| `securityStrict` | Off     | Clickjacking, PII taint, headers, Trusted Types, oCap, CSS |
| `compliance`     | Off     | Consent symmetry, prominence parity, pricing, legal text   |
| `agentic`        | Off     | Dual-lattice IFC, approval binding, privilege, grounding   |
| `performance`    | Off     | Layout shift, monotonic streaming, DOM cardinality         |
| `all`            | Off     | Enables all 50 built-in plugin rules                       |

Run `screenproof rules --profile all` to list every rule across plugins, deep suites, Effect UI, Bayleaf proofs, and live browser checks.

## Docs

- [Getting started](./docs/getting-started.md)
- [CLI reference](./docs/cli-reference.md)
- [Framework kernels](./docs/framework-kernels.md)
- [Deep verification](./docs/deep-verification.md)
- [Config and presets](./docs/config-and-presets.md)
- [Bundler integration](./docs/bundler.md)
- [CI and release](./docs/ci-and-release.md)
