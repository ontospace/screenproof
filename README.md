<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="./assets/logo-dark.png" />
    <source media="(prefers-color-scheme: light)" srcset="./assets/logo-light.png" />
    <img alt="@ontoapp/screenproof" src="./assets/logo-light.png" width="420" height="97" />
  </picture>
</p>

<h3 align="center">Formal verification for the rest of us.</h3>

<p align="center">
  Point <code>screenproof check</code> at any TypeScript, JavaScript, CSS, SCSS/Sass, or Tailwind repo—no code changes, no config, no setup. It combines solver-backed formal proofs, exhaustive statechart model checking, structural static/data-flow checks, and an optional live browser oracle across frontend UIs (React, Expo, Vue 3, Svelte 5, SolidJS, Angular, Effect), backend servers &amp; data layers (Next.js Server, Express/Fastify/Hono/tRPC, Drizzle/Prisma/queues), Web and Node platform APIs, plain TypeScript and JavaScript, and stylesheets.
</p>

<p align="center">
  <a href="https://onto.space/screenproof"><strong>onto.space/screenproof</strong></a> · Interactive breakdown of all examples and checks
</p>

## How it works

Linters check one syntax pattern at a time. Unit and E2E tests sample a handful of paths and viewports. Screenproof pairs formal solvers with structural static analysis and optional live browser checks, and stamps every claim and finding with its exact `ProofLevel`.

- **Solver-backed formal proofs (`smt-proved`):** **Bayleaf** verifies Dafny `//@` TypeScript and JavaScript contracts and **26 Dafny kernels** (1 core + 25 across 13 frameworks: **React**, **Expo**, **Vue 3**, **Svelte 5**, **SolidJS**, **Angular**, **Next.js Server**, **HTTP servers**, **DB & queues**, **Prisma**, **Effect**, **Web**, and **Node**), with weekly CI checking npm `latest` version tags against `specs/frameworks/versions.json`, re-verifying local kernels, and running repo conformance tests (it does not install upstream releases). **Z3** (`QF_LIA`, `QF_LRA`, `QF_FP`, `QF_S`, `QF_SLIA`, `QF_LIRA`, `QF_NIA`/`QF_NRA`) discharges symbolic obligations across IEEE-754 float contracts, React ping-pong/identity/commit-order and concurrent bailout checks, RSC/tenant/cache isolation, SSRF/path-traversal/origin/proto-clobber string guards, loop-carried layout thrash, symbolic CSS stacking/cascade/condition and frame-budget checks, TOCTOU double-spend interleavings, financial conservation, and zero-annotation auto-proofs.
- **Model checking & exact bounds (`model-checked`, `bounded-model-checked`, `interval-proved`):** Exhaustive finite-state statechart and protocol checkers verify reachable states; bounded explorers check deeper traces; the integer-hundredths interval engine proves exact contrast, breakpoint, and touch-target bounds.
- **Structural IR & data-flow passes (`static-ir-proved`, `ast-pattern`):** AST/HIR structural, dominance, taint, purity, and syntax passes verify fast framework, sanitizer, and JSX invariants where finite data-flow or syntactic checks apply. Seeded fuzzing emits `property-checked`.
- **Optional live browser oracle (`oracle-checked`):** `--crawl <url>` checks rendered geometry, focus, reflow, CLS, security headers, and `rAF` frame drops against a real rendered page (via `blood-browser` or Chromium over CDP).

See [Engines, proof levels, and browser oracle](./docs/engines.md) and [Frameworks and verified kernels](./docs/frameworks.md) for what each engine proves and what stays outside its trust boundary.

## Install

```sh
bun add -d @ontoapp/screenproof
# or
npm install -D @ontoapp/screenproof
```

Requires Node `>= 22.5.0` or Bun `>= 1.4.0`. Zero extra solver installs: `@ontoapp/bayleaf` runs Dafny and statically linked Z3 in-process via a SHA-256-verified native addon (auto-downloaded on first run, with WASM fallback). Optional overrides: `BAYLEAF_PATH`, `Z3_PATH`, `BAYLEAF_NATIVE_ADDON_PATH`, `BAYLEAF_MODE=wasm`.

## Quick start

```sh
bunx screenproof check src/                                # verify TS, JS, CSS, SCSS/Sass, UI, server & DB code
bunx screenproof check src/ --library                      # verify library exports, JSDoc tags, and plugins
bunx screenproof check src/ --watch                        # re-run on save for fast local feedback
bunx screenproof check src/ --crawl http://127.0.0.1:3000  # also run live browser checks
bunx screenproof check src/ --fix --diff                   # inspect and apply safe AST auto-fixes
bunx screenproof doctor                                    # check runtime, solvers, compiler, browser & config
```

Shorthand `screenproof src/` omits `check`; add `--skip deep,fuzz` or `--no-smt --no-fuzz` for faster loops. Standalone aliases (`prove`, `contracts`, `fuzz`, `crawl`, `diff`, `statechart`) run single stages. With npm, replace `bunx` with `npx`.

## Language support

Screenproof uses native and established parsers for every supported language (see [Engines, proof levels, and browser oracle](./docs/engines.md) for parser details and trust boundaries):

| Language / format       | Parser                                           | What Screenproof checks                                                                                    | Key trust boundaries                                                                     |
| ----------------------- | ------------------------------------------------ | ---------------------------------------------------------------------------------------------------------- | ---------------------------------------------------------------------------------------- |
| **Typed TypeScript**    | `tsrs` (async)                                   | All framework kernels, auto-proofs, `//@` contracts, JSDoc tags, deep suites, and taint/data-flow checks   | External package types not in snapshot; unmodeled runtime constructs emit `inconclusive` |
| **JSDoc JavaScript**    | `tsrs` (async)                                   | Framework checks, auto-proofs, `//@` contracts with JSDoc types, and `screenproof contracts`               | Unannotated parameters default to unknown/any JavaScript values                          |
| **Untyped JS / CJS**    | `tsrs` (async)                                   | Plain JS and CommonJS (`require`/`module.exports`) checks across calls, auto-proofs, and `//@` contracts   | Dynamic `require()` targets and untyped values widen obligations                         |
| **CSS**                 | `lightningcss` + `css-tree`                      | 14 stylesheet-only `css/*` rules (conditions, cascade, vars, cycles, animations, focus, contrast, fonts)\* | Script-injected or inline styles are outside stylesheet-only claims                      |
| **SCSS / Sass**         | `sass-embedded` (optional peer)                  | Compiles entries with source maps to authored lines for all `css/*` rules and `ctx.source`                 | Uses `sassLoadPaths` only; no custom JS functions/importers (reported in receipt)        |
| **Tailwind v4**         | Project `tailwindcss` compile API                | Expands utilities from HTML, SFC, JS, and TS class candidates for `css/*` rules and `ctx.source`           | Project build options or custom scan paths may emit different CSS (reported in receipt)  |
| **HTML / Vue / Svelte** | `parse5`, `@vue/compiler-sfc`, `svelte/compiler` | Extracts scripts, style blocks, and markup trees for framework checks, CSS rules, and `ctx.source`         | Uses project SFC compilers where installed; unparsed blocks emit `inconclusive`          |
| **Prisma / SQL**        | `@prisma/prisma-schema-wasm`, `libpg-query`      | Schema-aware Prisma tenant/field/race checks and SQL AST/token models via `ctx.source`                     | Unmodeled SQL dialects or missing schema files emit `inconclusive`                       |

\*14 stylesheet-only `css/*` rules are currently registered in `src/plugins/css.ts`; markup-aware and cross-language CSS rules are in progress.

## What it catches

| Area                                 | Examples                                                                                                                                                                                 |
| ------------------------------------ | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| **React & Expo**                     | Cross-component effect ping-pong, `useSyncExternalStore` tearing, `useOptimistic` clobbers, reducer bailouts, transition scope loss, identity leaks, hydration, offline sync races       |
| **Vue 3, Svelte 5, Solid & Angular** | Destructured `reactive()`/`props` tracking loss, post-`await` tracking/Owner loss, `$state.raw`/`OnPush` mutations, impure `computed`/`$derived`/`createMemo`, effect cycles, RxJS leaks |
| **Next.js Server & App Router**      | Uncached tenant data leaks, swallowed `redirect()`/`notFound()` inside `try/catch`, unauthenticated `"use server"` actions, RSC boundary leaks                                           |
| **HTTP servers & APIs**              | Double-send response paths (`ERR_HTTP_HEADERS_SENT`), SSRF allowlist bypasses, spoofable `postMessage`/CORS origins, Login CSRF, IdP mix-up, PKCE leaks, missing headers                 |
| **Database, transactions & queues**  | TOCTOU double-spend races, leaked transactions/clients on early return or throw, non-idempotent retries, float currency math, tenant-purge leaks                                         |
| **Effect & UI state machines**       | Uncancelled `switch` races, stale infinite/stream pages, missing `Layer` wiring, multi-step invariant violations, vacuous proofs, dead transitions                                       |
| **Cross-cutting TS, CSS & browser**  | Stacking-context occlusion, `fixed`-in-transform traps, `objectURL`/handle leaks, `SharedArrayBuffer` races, CRDT merges, forced reflow, CLS, obscured focus, low contrast               |

## Heisenbugs linters miss

Every TypeScript/TSX example below typechecks against minimal ambient framework stubs (`tsconfig.examples.json`, `examples/ambient.d.ts`) and passes the repo's `oxlint` config in CI. `.vue` and `.svelte` script blocks are linted by `oxlint` (not typechecked by `vue-tsc`/`svelte-check`), and upstream framework packages and `eslint-plugin-react-hooks` are not installed in this repo's CI.

### Cross-component render loop (React)

[SearchPage.tsx](./examples/react/SearchPage.tsx) and [FilterBar.tsx](./examples/react/FilterBar.tsx) allocate a fresh object on every render, breaking `Object.is` bailout across two components and looping forever.

```text
FilterBar.tsx:18  error  deep/react/react-tree-ping-pong-divergence

  Cycle: SearchPage -> FilterBar
  Cause: fresh object, array, or closure breaks Object.is bailout every commit.
```

### Reactivity tracking loss & watcher cycle (Vue 3 / Svelte 5)

[WatchAsyncLeak.vue](./examples/vue/WatchAsyncLeak.vue) drops proxy tracking on destructuring and reads reactive state after `await`; [EffectCycle.svelte](./examples/svelte/EffectCycle.svelte) forms an unguarded `$effect` loop through `$derived`.

```text
EffectCycle.svelte  error  svelte/effect-state-cycle

  Cause: $effect reads derived value "doubled" and writes source "count" without a converging guard.
```

### TOCTOU double-spend checkout (DB / SQL)

[DoubleSpendCheckout.ts](./examples/db/DoubleSpendCheckout.ts) reads a wallet balance with `findUnique`, checks it in TypeScript, and decrements it in a separate `update` — two concurrent requests both succeed and overdraw the account.

```text
DoubleSpendCheckout.ts  error  db/toctou-double-spend

  Cause: balance check and debit run outside an atomic conditional UPDATE or locked transaction.
```

### SSRF allowlist bypass (HTTP)

[SsrfAllowlistBypass.ts](./examples/http/SsrfAllowlistBypass.ts) checks outbound URLs with `targetUrl.startsWith("https://trusted.com")`, allowing attacker-controlled hosts like `https://trusted.com.attacker.test`, and checks file paths with a prefix check that allows sibling-directory traversal.

```text
SsrfAllowlistBypass.ts  error  http/ssrf-url-bypass

  Cause: allowlist check accepts unparsed URL strings.
  Fix:   parse with new URL(), require https:, and match exact origin.
```

### Multi-step state invariant violation (UI machine)

[TabSelection.ts](./examples/machines/TabSelection.ts) refutes a selection invariant after three valid transitions and prints the shortest counterexample trace.

```text
TabSelection.ts  error  prove/refuted

  Invariant violated after message "close".
  Start  { count: 1, selected: 0 }
    -> open        { count: 2, selected: 0 }
    -> selectNext  { count: 2, selected: 1 }
    -> close       { count: 1, selected: 1 }  <- violated
```

### Uncancelled async switch race (Effect)

[PaymentRuntime.ts](./examples/effect/PaymentRuntime.ts) requests switch semantics but dispatches concurrently. An older result can arrive after a newer request starts.

```text
PaymentRuntime.ts:14  error  screenproof/effect-command-switch-race

  submit 1 (group 0): running → submit 2 (group 0): running → settle 1 → deliver result of 1

Set mode to "switch" so the previous request is cancelled.
```

### Spoofable `postMessage` origin (TypeScript)

[OriginBridge.ts](./examples/typescript/OriginBridge.ts) checks `origin.includes(...)`, and Screenproof synthesizes a concrete attacker domain that bypasses it.

```text
OriginBridge.ts:6  error  core/postmessage-sandbox

  Guard accepts unauthorized origin.
  Counterexample: https://app.example.com.attacker.test
```

### Zero-annotation TypeScript & JavaScript auto-proofs and `//@` contracts

[BillingProration.ts](./examples/typescript/BillingProration.ts) catches division by zero, off-by-one bounds, unguarded `Map.get!`, safe-integer overflow, and non-terminating loops with zero annotations. [EscrowSplitContracts.ts](./examples/typescript/EscrowSplitContracts.ts) proves platform fee bounds and refutes a cent-conservation contract in `splitEscrow` via Bayleaf.

JavaScript fixtures under [examples/javascript/](./examples/javascript/) cover untyped ESM ([plain/proration.js](./examples/javascript/plain/proration.js)), JSDoc-typed `//@` contracts ([jsdoc/escrow.js](./examples/javascript/jsdoc/escrow.js)), and CommonJS `require()` / `module.exports` ([commonjs/server.js](./examples/javascript/commonjs/server.js)).

### Multi-language custom plugins

[examples/plugins/](./examples/plugins/README.md) ships three runnable plugins built on `languages`, `extensions`, and `ctx.source(path)`: JS-only (`js-timer-delay`, Z3 integers), CSS-only (`css-clamp-bounds`, interval solver), and cross-language JS/TS + CSS (`undefined-class`, Z3 strings).

### Backend auth & Prisma schema invariants

[BillingServerAction.ts](./examples/nextjs/BillingServerAction.ts) and [app/api/billing/route.ts](./examples/nextjs/app/api/billing/route.ts) catch unauthenticated Next.js Server Action and App Router mutations; [UserSignupRace.ts](./examples/prisma/UserSignupRace.ts) catches `findUnique`-then-`create` races and unredacted `passwordHash` / `refreshToken` returns against `schema.prisma`.

Browse the breakdown of every example at [onto.space/screenproof](https://onto.space/screenproof), or run `bunx screenproof check examples/` locally to reproduce them across all 13 frameworks, backend layers, pure TypeScript auto-proofs, and jank/security suites (see [examples/README.md](./examples/README.md)).

## For library & framework authors

- **Zero-plugin contracts:** Annotate source or `.d.ts` exports with `@screenproof-cleanup`, `@screenproof-no-destructure`, `@screenproof-pure`, or `@screenproof-invariant <expr>`.
- **Zero-config plugins:** Ship a plugin via `"screenproof": "./dist/screenproof-plugin.js"` in `package.json` or write single- or cross-language Z3/Dafny rules with `defineRule`, `definePlugin`, `languages`, `extensions`, and `ctx.source(path)`.
- **Framework kernels & runtime checks:** Build a `.dfy` kernel with `defineFrameworkPlugin` / `testFrameworkPlugin` and pair it with `verifyStoreContract`, `verifyReducerContract`, and `verifySignalContract` from `@ontoapp/screenproof/contracts`.

See [Authoring plugins, kernels, and library contracts](./docs/authoring.md).

## Pair with ESLint or Oxlint

Screenproof works best when paired with `@ontoapp/screenproof/eslint`. Installing `@ontoapp/screenproof/eslint` does **not** replace `screenproof check`, `screenproof prove`, or `screenproof crawl`; it adds fast syntax-level checks in your editor while the CLI runs proofs, model checking, data-flow, and browser engines.

```ts
import { withScreenproof } from "@ontoapp/screenproof/eslint"

export default withScreenproof({
  // your existing Oxlint config
})
```

See [Integrations](./docs/integrations.md) for ESLint 9 flat configs, Oxlint presets, and peer requirements.

## Workflows & configuration

```sh
bunx screenproof init --agents                                         # scaffold agent guidance files
bunx screenproof init --ci                                             # scaffold CI verification workflow
bunx screenproof check . --changed --agent                             # PR loop: changed files, compact agent output
bunx screenproof check . --staged                                      # pre-commit: staged files only
bunx screenproof check src/ --update-baseline screenproof.baseline.json
bunx screenproof check src/ --baseline screenproof.baseline.json       # fail only on new findings
bunx screenproof check src/ --fix --diff                               # preview AST auto-fix diffs before applying
bunx screenproof check src/ --format sarif > screenproof.sarif         # GitHub Code Scanning
bunx screenproof check src/ --rule 'deep/concurrency/*' --rule 'http/*'
```

> **CI & exit codes:** Security-rule `inconclusive` checks (for example, unrecognised auth helpers not yet listed in `authFunctions`, unlowered SSRF/path/tenant-purge/RSC/permission checks, or unmodeled race checks) fail closed with `passed: false` and exit `3` by default. Parse errors (`core/parse-error`) exit `1`, non-security `inconclusive` checks exit `0` by default, and `--strict` fails (exit `3`) on all inconclusive checks.

Create `screenproof.config.json` (or `.jsonc`, `.mjs`, `.ts`, `.mts`, `.cts`) with `bunx screenproof init`:

```json
{
  "$schema": "https://unpkg.com/@ontoapp/screenproof@latest/screenproof.config.schema.json",
  "extends": ["recommended", "a11yStrict", "securityStrict"],
  "rules": { "a11y/motion-flash": "warn" },
  "overrides": [{ "files": ["src/legacy/**"], "rules": { "react/ref-purity": "off" } }],
  "ignore": ["**/generated/**"]
}
```

`screenproof init` writes `"$schema": "https://unpkg.com/@ontoapp/screenproof@latest/screenproof.config.schema.json"` so editors resolve the schema from the published package (see [CLI, configuration, and presets](./docs/cli.md)).

For build-time hooks without runtime overlays, use `viteScreenproof`, `nextScreenproof`, or `withExpoScreenproof` from `@ontoapp/screenproof/bundler` (see [Integrations](./docs/integrations.md)).

## Presets

| Preset           | Default | Focus                                                                        |
| ---------------- | ------- | ---------------------------------------------------------------------------- |
| `recommended`    | On      | Core correctness + auto-detected framework/backend/auth/jank bugs (all 13)   |
| `strict`         | Off     | `recommended` + `a11yStrict` + `securityStrict` + `performance`              |
| `backend`        | Off     | Server/API/DB/Prisma/Next.js, Effect, pure TS contracts & security bugs      |
| `frontend`       | Off     | UI frameworks, React/Vue/Svelte/Solid/Angular/Expo, browser, CSS & core jank |
| `contracts`      | Off     | Proofs & property checks (`auto-proof`, `ts-dafny`, JSDoc, statechart, fuzz) |
| `a11yStrict`     | Off     | Text expansion, reflow, focus clearance, contrast, motion, RTL               |
| `securityStrict` | Off     | Clickjacking, PII taint, headers, Trusted Types, oCap, CSS exfil, XS-Leaks   |
| `compliance`     | Off     | Consent symmetry, prominence parity, pricing, legal text                     |
| `agentic`        | Off     | Dual-lattice IFC, approval binding, privilege limits, grounding              |
| `performance`    | Off     | Layout shift, monotonic streaming, DOM cardinality, all `deep/jank/*` rules  |
| `all`            | Off     | Enables every rule in the catalog                                            |

Run `screenproof rules --profile all` to list every rule across plugins, framework kernels, deep suites, proofs, and live browser checks.

## Docs

- [Website & example breakdown (onto.space/screenproof)](https://onto.space/screenproof)
- [CLI, configuration, and presets](./docs/cli.md)
- [Frameworks and verified kernels](./docs/frameworks.md)
- [Engines, proof levels, and browser oracle](./docs/engines.md)
- [Authoring plugins, kernels, and library contracts](./docs/authoring.md)
- [Integrations (ESLint/Oxlint, bundlers, CI)](./docs/integrations.md)
- [Migrating to v3.0.0](./docs/migration-v3.md)
