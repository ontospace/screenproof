# Proof levels

Every claim in a `VerificationReceipt` includes a `level` (`ProofLevel`). Read that field to see whether a result came from a solver proof, an exhaustive model check, a fuzz run, a syntax pattern match, a live browser check, or static IR analysis.

## What each level guarantees

| `ProofLevel`            | What a pass guarantees                                                                  | What it does not cover                                                 | Produced by                                   |
| ----------------------- | --------------------------------------------------------------------------------------- | ---------------------------------------------------------------------- | --------------------------------------------- |
| `smt-proved`            | Holds for all inputs inside the modeled subset, verified by Z3 or Bayleaf               | Unmodeled code, native browser rendering, and external APIs            | `proveUiMachineSource`, Z3/Bayleaf rules      |
| `interval-proved`       | Numeric bounds hold over the modeled intervals (contrast, touch targets, viewport size) | Rendered pixels outside the supplied snapshot or CSS model             | Interval checkers, Expo geometry checks       |
| `model-checked`         | Holds across every reachable state in the modeled statechart, graph, or protocol        | States or transitions omitted from the model                           | Statechart, focus, session, Effect checks     |
| `bounded-model-checked` | Holds up to the configured step, depth, or interleaving bound                           | Failures that require longer sequences or more concurrent events       | Race exploration, financial/CRDT BMC          |
| `static-ir-proved`      | Verified structurally over parsed AST, HIR, or ViewIR                                   | Dynamic behavior hidden behind runtime indirection or external imports | Static core, React, security, deep checks     |
| `ast-pattern`           | Matched (or did not match) a concrete AST/JSX/HTML syntax pattern                       | Full data-flow, runtime indirection, or semantic equivalence           | JSX audits and pattern-based rules            |
| `certifying-runtime`    | The executed output passed a runtime predicate check                                    | Inputs or branches that never executed                                 | `withCertifyingCheck`                         |
| `property-checked`      | No counterexample found across the reported `runs` and `seed`                           | Unsampled message sequences or states                                  | `fuzzUiMachine`, algebra/lens checks          |
| `runtime-monitored`     | Observed transitions preserved `invariant` at runtime                                   | Transitions that did not run                                           | `bindUiMachine`                               |
| `oracle-checked`        | Inspected live DOM snapshots or runtime browser telemetry passed the check              | Unvisited routes, dynamic states, or unseen viewport sizes             | `auditPageGeometry`, `auditPageJank`, `crawl` |

Pattern-only checks are labeled `ast-pattern` (not `static-ir-proved` or `smt-proved`). Solver-backed levels are reserved for checks that execute Z3 or Bayleaf over a real assertion set.

When a solver is missing, times out, or hits a cap, Screenproof emits a finding with `severity: "inconclusive"` instead of a pass. Under `--strict`, inconclusive findings exit with code `3`.

## How `smt-proved` and passing claims are validated

Rules cannot report `smt-proved` without a valid solver receipt from Bayleaf or Z3 that ran at least one assertion (`assertionCount >= 1`) and did not return `inconclusive`. This applies to both failing diagnostics and zero-finding passes:

- If a diagnostic claims `smt-proved` without valid solver backing, Screenproof downgrades it to `static-ir-proved`, appends `[downgraded from smt-proved: <reason>]`, and records the downgrade under `receipt.trustBoundary`.
- If a rule returns zero findings without checking any matching targets (`checkedCount === 0`) or when a required solver is unavailable or inconclusive, Screenproof records it under `receipt.trustBoundary` instead of emitting a false `proved` claim.

Before `proveUiMachineSource` calls Bayleaf, `checkDafnyVacuity` rejects tautological invariants (such as `invariant = () => true`), `assume` statements, `{:axiom}` tags, and bodyless lemmas so they fail instead of producing a misleading pass.

`screenproof check` automatically extracts models from TypeScript, TSX, CSS, routes, reducers, and locale JSON files. Optional sidecar JSON specs (`*statechart.json`, `*timing.json`, `*contrast.json`, `*layout.json`, `*protocol.json`, `*plasticity.json`, etc.) let you model properties beyond what static extraction can recover.

## Reading `receipt.trustBoundary`

Every `VerificationReceipt` includes a `trustBoundary` array listing what was not formally proved. By default (`DEFAULT_UI_TRUST_BOUNDARY`), receipts note two gaps:

- **CSS layout and browser rendering.** Solvers check declarative layout constraints, not Blink, Gecko, or WebKit internals. Run `@ontoapp/screenproof/browser` (or `screenproof crawl --strict-layout`) to verify rendered output.
- **External network and third-party scripts.** Remote APIs and unbundled scripts sit outside static analysis. Test failure modes with `createFaultTransport` and enforce authorization on the server.

Format a receipt for terminal output or PR comments:

```ts
import { formatReceiptMarkdown, formatReceiptText } from "@ontoapp/screenproof"

console.log(formatReceiptText(receipt))
const markdown = formatReceiptMarkdown(receipt)
```

Or write it straight from the CLI with `--receipt receipt.md` (or `--receipt receipt.json`).

See [Getting started](./getting-started.md), [Deep verification](./deep-verification.md), and [Plugins and rules](./plugins-and-rules.md).
