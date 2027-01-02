# Engines, proof levels, and browser oracle

Screenproof combines formal solvers, model checkers, static IR/data-flow analyzers, seeded fuzzing, and an optional live browser oracle. Zero extra solver installs: `@ontoapp/bayleaf` runs Dafny and statically linked Z3 in-process via a SHA-256-verified native addon (auto-downloaded on first run, with WASM fallback). Optional overrides: `BAYLEAF_PATH`, `Z3_PATH`, `BAYLEAF_NATIVE_ADDON_PATH`, `BAYLEAF_MODE=wasm`. Every claim and finding carries an exact `ProofLevel` stating whether it was proved by Bayleaf/Z3, model checked, proved via static IR/data-flow, or observed at runtime.

## Verification tiers & deep suites

Each verification stage maps explicitly to an assurance tier:

- **Solver-backed formal proofs (`smt-proved`):** Bayleaf verifies Dafny `//@` TypeScript and JavaScript contracts and the 26 Dafny kernels (1 core + 25 across 13 frameworks). Z3 (`QF_LIA`, `QF_LRA`, `QF_FP`, `QF_S`, `QF_SLIA`, `QF_LIRA`, `QF_NIA`/`QF_NRA`) discharges symbolic obligations across IEEE-754 float contracts, React ping-pong/identity/commit-order/bailout/concurrent checks, RSC flight-taint and cache-invalidation checks, tenant-purge non-interference, SSRF/path-traversal/origin/proto-clobber string guards, schema containment, loop-carried layout-thrash dependencies, CSS stacking/cascade/condition and frame-budget checks, TOCTOU double-spend interleavings, financial conservation, and zero-annotation auto-proofs.
- **Model checking & exact bounds (`model-checked`, `bounded-model-checked`, `interval-proved`):** Exhaustive statechart/protocol checkers verify all reachable finite states; bounded explorers check up to a stated depth/state bound; the integer-hundredths interval engine proves exact contrast, breakpoint, and touch-target bounds.
- **Structural IR & data-flow passes (`static-ir-proved`, `ast-pattern`):** AST/HIR structural, dominance, taint, purity, and syntax passes verify fast framework, sanitizer, and JSX invariants. Seeded fuzzing emits `property-checked`.
- **Optional live browser oracle (`oracle-checked`):** `--crawl <url>` verifies real rendered geometry, focus, reflow, CLS, contrast, security headers, and `rAF` frame drops over CDP.

On `standard`, `strict`, and `all` profiles (skipped on `--profile fast` or `--no-deep`), `screenproof check` runs five multi-file suites from `@ontoapp/screenproof/verify` (combining Z3/statechart verification with structural `static-ir-proved` passes):

| Suite                | What it verifies                                                                                                                                                                                |
| -------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `deep/react/*`       | Cross-component effect ping-pong, `useSyncExternalStore` tearing, `useOptimistic` clobbers, `useReducer` bailout mutations, identity leaks, transitions, `<Activity>`, RSC boundaries           |
| `deep/concurrency/*` | Uncancelled `switch` races, stale responses, wholesale optimistic rollbacks, missing `AbortSignal`, double submits, IndexedDB tx auto-commit, SW chunk skew                                     |
| `deep/security/*`    | Tenant-purge leaks, unauthenticated `"use server"` actions, `"use cache"` cross-tenant leaks, OAuth/PKCE/Login CSRF, WebAuthn gaps, XS-Leaks, permission drift                                  |
| `deep/systems/*`     | Symbolic CSS stacking/occlusion (`QF_LRA`), `fixed`-in-transform traps, resource typestate leaks, `SharedArrayBuffer` races, float currency & CRDT merge laws, Zod/TypeBox/Valibot schema drift |
| `deep/jank/*`        | Forced reflow loops, non-composited animations, frame-budget overruns, high-frequency listener costs                                                                                            |

Cross-cutting verifiers run alongside these suites: `core/postmessage-sandbox` (NFA/DFA + Z3 origin synthesis), `core/proto-clobber` (Z3 `QF_S` guard dominance), `core/sanitizer-safety`, `core/hydration-proof`, `core/signal-proof`, `core/storage-lenses`, `core/jsdoc-*` (`@screenproof-*` contracts), and auto-discovered `prove/*` UI state machines.

## Native and established parser layer

Screenproof enforces a no-custom-parsers rule (`bun run check:parsers`, `scripts/check-custom-parsers.ts`). Every source language and embedded format uses an established or native parser behind `src/lang/`:

| Format / domain      | Parser package(s)                                                     | Notes & trust boundaries                                                                                                                                                     |
| -------------------- | --------------------------------------------------------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| TypeScript & JS      | `tsrs` (async front end)                                              | Plain `tsrs/ast` syntax is synchronous; type queries are async. Missing compiler binary or cancellation emits `inconclusive` (replaces `typescript`).                        |
| CSS                  | `lightningcss` / `lightningcss-wasm`, `css-tree`                      | Node/Bun load native `lightningcss` automatically. Browser callers of `@ontoapp/screenproof/check` must `await color.loadCssParser()` before parsing.                        |
| SCSS / Sass          | `sass-embedded` (optional peer `>=1.80.0`)                            | Compiled with source maps (`@jridgewell/trace-mapping`) to authored lines. Runs with `sassLoadPaths` only and no custom JS functions/importers; recorded in `trustBoundary`. |
| Tailwind v4          | Project's `tailwindcss` compile API                                   | Expands utilities from HTML, SFC, JS, and TS class candidates. Build-specific scan roots or plugins may emit different CSS; recorded in `trustBoundary`.                     |
| HTML / XML / SVG     | `parse5`, `@rgrove/parse-xml`                                         | Parses HTML documents, inline style/script tags, SVG, and XML payloads.                                                                                                      |
| Vue / Svelte SFC     | `@vue/compiler-sfc`, `svelte/compiler`                                | Prefers the project's installed SFC compiler where available; extracts scripts, templates, and style blocks.                                                                 |
| Prisma schema        | `@prisma/prisma-schema-wasm`                                          | Parses multi-file Prisma schemas and DMMF models without executing user code.                                                                                                |
| SQL                  | `libpg-query`                                                         | Parses PostgreSQL statements and tokens for `ctx.source` and DB checks.                                                                                                      |
| RegExp & ICU         | `@eslint-community/regexpp`, `@messageformat/parser`                  | Parses regex ASTs (schema/origin/auto-proof checks) and ICU MessageFormat catalogs.                                                                                          |
| Web headers & assets | `content-security-policy-parser`, `srcset`, `image-size`, `data-urls` | Parses CSP directives, `srcset` descriptors, image dimensions, and `data:` URLs.                                                                                             |

Only two custom grammars/readers remain by design (allow-listed in `scripts/custom-parsers-allowed.ts`):

1. **`//@` contract expressions and `@screenproof-*` directives** (`src/verify/ts-dafny/contract-expr.ts`, `src/verify/ts-dafny/contracts.ts`).
2. **Shared SMT-LIB Z3 output reader** (`src/verify/smt-output.ts`).

The `css/*` plugin packs (`src/plugins/css.ts` and `src/plugins/css-markup.ts`) ship **24 rules**: **14 stylesheet-only** rules over the typed CSS model and **10 markup/cross-language** rules (`css/target-size`, `css/text-spacing-clip`, `css/orientation-lock`, `css/container-no-ancestor`, `css/sticky-clipped`, `css/undefined-class`, `css/unused-selector`, `css/module-missing-export`, `css/custom-property-mismatch`, `css/transition-listener-mismatch`).

## What a project import proves

Run the check from the workspace root. Screenproof follows local TypeScript path mappings and declared workspace dependencies to executable source in the supplied snapshot. Use `--changed` or `onlyFiles` to choose which entry files to report while keeping their dependencies available for lowering. A web-only copy of a monorepo can leave an imported value unknown.

The receipt lists runtime assumptions under `trustBoundary`. A path mapping assumes the runtime implements the same aliases. A workspace link names the importer and export and assumes the ESM loader selects the stated import or default condition. An explicit JavaScript export takes precedence over a TypeScript sibling. When a build output is absent, a statically resolved Vite library entry can stand in for it under an explicit build-equivalence assumption. Screenproof does not execute the build configuration.

The branch API includes these premises on proved arms and replayed scenarios. Check them against the deployed build. Missing implementations, blocked exports and competing workspace packages leave dependent checks inconclusive unless the proof can establish the result independently.

## Proof levels

| Level                   | Engine / source                                  | Guarantee                                                          |
| ----------------------- | ------------------------------------------------ | ------------------------------------------------------------------ |
| `smt-proved`            | Dafny prover or Z3 (in-process capability token) | Universal claim over all inputs inside the modeled subset          |
| `interval-proved`       | Integer-hundredths interval engine               | Exact numeric bounds (WCAG AA contrast, touch-target minimums)     |
| `model-checked`         | Exhaustive statechart / focus / protocol         | All reachable finite states satisfy the property                   |
| `bounded-model-checked` | Depth-bounded explorer                           | No violation up to the stated state/depth bound                    |
| `static-ir-proved`      | AST / HIR structural and data-flow pass          | Dominance, taint, purity, origin-guard, or deep suite invariant    |
| `ast-pattern`           | Concrete syntax check                            | Syntax pattern match (JSX audits); not full data-flow proof        |
| `certifying-runtime`    | Runtime witness check                            | Executed transition satisfied the check                            |
| `property-checked`      | Seeded fuzzer + delta-shrinker                   | No failure across the reported `runs` and `seed`                   |
| `runtime-monitored`     | `bindUiMachine` invariant hook                   | Active state stayed valid on observed dispatches                   |
| `oracle-checked`        | Live DOM geometry / jank oracle                  | Observed rendered page met geometry, reflow, focus, or jank checks |

`EngineReceipt` tokens are in-process `WeakMap`-backed capability tokens that prevent accidental cross-rule reuse; they are not cryptographic signatures. `interval`, `modelChecker`, and `dfa` records are deterministic engine records, not external solver certificates. If a passing rule records any incomplete, `timeout`, `unknown`, `sat`, `unavailable`, or failed obligation, Screenproof omits the blanket `proved` claim and records exact verified/incomplete counts in `trustBoundary`.

Timeouts, caps, or missing solvers emit `severity: "inconclusive"` (exit `3` under `--strict`) instead of silently passing.

## Live browser oracle (`--crawl`)

Pass `--crawl <url>` to verify real rendered geometry, focus clearance, reflow, CLS, contrast, security headers, and `rAF` frame drops over CDP:

```sh
bunx screenproof check src/ --crawl http://127.0.0.1:3000 --engine auto
bunx screenproof crawl http://127.0.0.1:3000 --strict-layout --html report.html
```

`--engine auto` prefers `blood-browser` when installed and routes unsupported features to Chromium:

- `page-scale-factor` (`#1085`)
- `layout-shift` (`#1086`)
- `vision-deficiency` (`#1087`)
- `dom-snapshot` (`#1088`)
- `scrolled-node-location` (`#1077`)
- `cross-tab-broadcast` (`#965`)
- `strict-layout` (`--strict-layout`)

If Chromium is required but unavailable, Screenproof reports `skipped-needs-chromium` and never silently passes. Exit code is `2` under `--strict`, `--strict-layout`, or `--engine chromium`.
