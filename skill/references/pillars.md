# Verification Pillars Reference

`@ontoapp/screenproof/check` has no external runtime dependencies and works in browsers, Workers, Bun, and Node.

## Core domains

| Namespace            | Purpose                                                                                    | Typical ProofLevel      |
| -------------------- | ------------------------------------------------------------------------------------------ | ----------------------- |
| `statechart`         | Hierarchical/parallel Harel expansion, Tarjan SCCs, temporal checks, diffs, Mermaid export | `model-checked`         |
| `layout`             | Linear constraint builders, Dafny and SMT-LIB2 (`QF_LRA`) emitters                         | `smt-proved`            |
| `focus`              | Keyboard tab order, focus cliffs, modal trap and restore checks                            | `model-checked`         |
| `color`              | Contrast and luminance checks using integer hundredths                                     | `interval-proved`       |
| `ariaLive`           | Async status and alert announcement checks                                                 | `oracle-checked`        |
| `postmessage`        | `event.origin` allowlist guard verification                                                | `static-ir-proved`      |
| `sanitizer`          | Dominance verification for HTML/URL sinks                                                  | `static-ir-proved`      |
| `headers`            | CSP and frame-protection policy validation                                                 | `oracle-checked`        |
| `cssExfil`           | CSS exfiltration pattern checks                                                            | `static-ir-proved`      |
| `i18n`               | Catalog key parity and `{placeholder}` consistency                                         | `oracle-checked`        |
| `protocol`           | Async session order, cancel paths, and error tags                                          | `model-checked`         |
| `routing`            | Route table reachability and guard consistency                                             | `model-checked`         |
| `timing`             | Timed automaton zone checks                                                                | `bounded-model-checked` |
| `algebra`            | State/reducer algebraic law checks                                                         | `property-checked`      |
| `plasticity`         | Cross-platform action equivalence and weak bisimulation                                    | `model-checked`         |
| `signals` / `stream` | Reactive graph and stream lifecycle safety                                                 | `static-ir-proved`      |
| `lenses`             | Storage migration lens round-trip checks                                                   | `property-checked`      |
| `view`               | View tree soundness checks                                                                 | `static-ir-proved`      |
| `agent`              | Confirmation gates and policy checks for AI-driven UI actions                              | `model-checked`         |
| `compliance`         | Audit trail and disclosure checks                                                          | `oracle-checked`        |
| `motion`             | Reduced-motion and animation budget checks                                                 | `oracle-checked`        |

Run `screenproof rules --profile all` to see CLI-surfaced rule IDs and `screenproof explain <rule-id>` for remediation guidance.
