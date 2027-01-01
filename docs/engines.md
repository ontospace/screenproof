# Engines, proof levels, and browser oracle

Screenproof combines formal solvers, model checkers, static IR/data-flow analyzers, seeded fuzzing, and an optional live browser oracle. Zero extra solver installs: `@ontoapp/bayleaf` runs Dafny and statically linked Z3 in-process via a SHA-256-verified native addon (auto-downloaded on first run, with WASM fallback). Optional overrides: `BAYLEAF_PATH`, `Z3_PATH`, `BAYLEAF_NATIVE_ADDON_PATH`, `BAYLEAF_MODE=wasm`. Every claim and finding carries an exact `ProofLevel` stating whether it was proved by Bayleaf/Z3, model checked, proved via static IR/data-flow, or observed at runtime.

## Verification tiers & deep suites

Each verification stage maps explicitly to an assurance tier:

- **Solver-backed formal proofs (`smt-proved`):** Bayleaf verifies Dafny `//@` TypeScript contracts and the 19 Dafny kernels (1 core + 18 across 12 frameworks). Z3 (`QF_LIA`, `QF_LRA`, `QF_FP`, `QF_S`, `QF_SLIA`, `QF_LIRA`, `QF_NIA`/`QF_NRA`) discharges symbolic obligations across IEEE-754 float contracts, React ping-pong/identity/commit-order/bailout/concurrent checks, RSC flight-taint and cache-invalidation checks, tenant-purge non-interference, SSRF/path-traversal/origin/proto-clobber string guards, schema containment, loop-carried layout-thrash dependencies, CSS stacking and frame-budget thresholds, TOCTOU double-spend interleavings, financial conservation, and zero-annotation auto-proofs.
- **Model checking & exact bounds (`model-checked`, `bounded-model-checked`, `interval-proved`):** Exhaustive statechart/protocol checkers verify all reachable finite states; bounded explorers check up to a stated depth/state bound; the integer-hundredths interval engine proves exact contrast and touch-target bounds.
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
