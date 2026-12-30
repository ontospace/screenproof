# Proof levels

Every claim in a `VerificationReceipt` carries an exact `ProofLevel`. Screenproof uses this taxonomy to separate formal proofs from bounded checks, property tests, and runtime monitors.

## ProofLevel taxonomy

| `ProofLevel`            | Meaning                                                                            | Allowed receipt engine         |
| ----------------------- | ---------------------------------------------------------------------------------- | ------------------------------ |
| `smt-proved`            | Proved by an SMT solver or Dafny/Bayleaf with a non-vacuous query                  | `bayleaf`, `smt`               |
| `interval-proved`       | Verified over numeric or real intervals (contrast, touch targets, viewport bounds) | `interval`                     |
| `model-checked`         | Exhaustive exploration over the modeled state space, automaton, or DFA             | `model-checker`, `dfa`         |
| `bounded-model-checked` | Finite-depth exploration (for example, DPOR race interleavings)                    | `model-checker`, `dfa`         |
| `static-ir-proved`      | Verified over extracted AST, HIR, or ViewIR without an external solver             | Static analysis                |
| `certifying-runtime`    | Output checked at runtime by a certifying predicate (`withCertifyingCheck`)        | Runtime wrapper                |
| `property-checked`      | Exercised across seeded random sequences with delta-shrinking                      | `fuzzUiMachine`                |
| `runtime-monitored`     | Asserted on live state transitions inside `bindUiMachine`                          | Runtime monitor                |
| `oracle-checked`        | Checked by a static audit or browser DOM/geometry oracle                           | `auditJsxDirectory`, `browser` |

## Unforgeable `EngineReceipt` tokens

A rule cannot self-declare `smt-proved`.

When a rule runs inside `runRules`, `ctx.smt.check` and `ctx.bayleaf.prove` mint a frozen `EngineReceipt` stored in an unexported `WeakMap`. The token binds four fields:

- `ruleId`: must match the executing rule ID.
- `engine`: must match an allowed engine for the claimed `ProofLevel`.
- `assertionCount`: must be at least `1` (blocks vacuous proofs).
- `status`: must not be `"inconclusive"`.

`verifyEngineReceipt` checks every diagnostic that claims `smt-proved`. If the receipt is missing, forged, mismatched, vacuous, or inconclusive, `runRules`:

1. Downgrades the finding level to `static-ir-proved`.
2. Appends `[downgraded from smt-proved: <reason>]` to the finding message.
3. Adds an entry to `receipt.trustBoundary` explaining the downgrade.

## Vacuity checks

Before `proveUiMachineSource` calls Bayleaf, it runs `checkDafnyVacuity` on the emitted Dafny source. Vacuous obligations and tautological invariants (`invariant = () => true`) fail closed instead of returning a false proof.

## Trust boundary

Every `VerificationReceipt` contains a `trustBoundary` array. By default (`DEFAULT_UI_TRUST_BOUNDARY`), receipts disclose:

- **CSS layout and browser engine rendering.** SMT solvers model declarative constraints rather than native Blink, Gecko, or WebKit internals. Mitigate with `LinearConstraint` checks and `@ontoapp/screenproof/browser`.
- **External network and third-party scripts.** Remote APIs and unbundled scripts sit outside static analysis. Mitigate with `createFaultTransport`, capability manifests, and server-side authorization.

Format receipts for humans or CI logs with `formatReceiptMarkdown(receipt)` or `formatReceiptText(receipt)`.

See [Getting started](./getting-started.md) and [Plugins and rules](./plugins-and-rules.md).
