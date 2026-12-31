# Engines, proof levels, and browser oracle

Formal verification for the rest of us. Screenproof combines formal solvers, model checkers, static IR analyzers, seeded fuzzing, and an optional live browser oracle with zero setup. Every claim and finding carries an exact `ProofLevel` so you always know what was proved and what stayed outside the trust boundary.

## Deep verification suites

On `standard`, `strict`, and `all` profiles (skipped on `--profile fast` or `--no-deep`), `screenproof check` runs five multi-file suites from `@ontoapp/screenproof/verify`:

| Suite                | What it verifies                                                                                                                                                                                |
| -------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `deep/react/*`       | Cross-component effect ping-pong, `useSyncExternalStore` tearing, `useOptimistic` clobbers, `useReducer` bailout mutations, identity leaks, transitions, `<Activity>`, RSC boundaries           |
| `deep/concurrency/*` | Uncancelled `switch` races, stale responses, wholesale optimistic rollbacks, missing `AbortSignal`, double submits, IndexedDB tx auto-commit, SW chunk skew                                     |
| `deep/security/*`    | Tenant-purge leaks, unauthenticated `"use server"` actions, `"use cache"` cross-tenant leaks, OAuth/PKCE/Login CSRF, WebAuthn gaps, XS-Leaks, permission drift                                  |
| `deep/systems/*`     | Symbolic CSS stacking/occlusion (`QF_LRA`), `fixed`-in-transform traps, resource typestate leaks, `SharedArrayBuffer` races, float currency & CRDT merge laws, Zod/TypeBox/Valibot schema drift |
| `deep/jank/*`        | Forced reflow loops, non-composited animations, frame-budget overruns, high-frequency listener costs                                                                                            |

Cross-cutting verifiers run alongside these suites: `core/postmessage-sandbox` (NFA/DFA + Z3 origin synthesis), `core/proto-clobber` (Z3 `QF_S` guard dominance), `core/sanitizer-safety`, `core/hydration-proof`, `core/signal-proof`, `core/storage-lenses`, `core/jsdoc-*` (`@screenproof-*` contracts), and auto-discovered `prove/*` UI state machines.

## Proof levels

| Level                   | Engine / source                          | Guarantee                                                          |
| ----------------------- | ---------------------------------------- | ------------------------------------------------------------------ |
| `smt-proved`            | Dafny prover or Z3 (signed receipt)      | Universal claim over all inputs inside the modeled subset          |
| `interval-proved`       | Integer-hundredths interval engine       | Exact numeric bounds (WCAG AA contrast, touch-target minimums)     |
| `model-checked`         | Exhaustive statechart / focus / protocol | All reachable finite states satisfy the property                   |
| `bounded-model-checked` | Depth-bounded explorer                   | No violation up to the stated state/depth bound                    |
| `static-ir-proved`      | AST / HIR structural and data-flow pass  | Dominance, taint, purity, origin-guard, or deep suite invariant    |
| `ast-pattern`           | Concrete syntax check                    | Syntax pattern match (JSX audits); not full data-flow proof        |
| `certifying-runtime`    | Runtime witness check                    | Executed transition satisfied the check                            |
| `property-checked`      | Seeded fuzzer + delta-shrinker           | No failure across the reported `runs` and `seed`                   |
| `runtime-monitored`     | `bindUiMachine` invariant hook           | Active state stayed valid on observed dispatches                   |
| `oracle-checked`        | Live DOM geometry / jank oracle          | Observed rendered page met geometry, reflow, focus, or jank checks |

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
