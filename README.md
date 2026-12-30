<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="./assets/logo-dark.svg" />
    <source media="(prefers-color-scheme: light)" srcset="./assets/logo-light.svg" />
    <img alt="@ontoapp/screenproof" src="./assets/logo-light.svg" width="284" height="64" />
  </picture>
</p>

Formal verification for TypeScript UIs. `@ontoapp/screenproof` combines a plugin kernel, honest `ProofLevel` receipts, framework adapters, companion ESLint and Oxlint rules, and a dual-engine CDP browser oracle.

- **Zero runtime dependencies.** Core and browser-safe subpaths ship with `"dependencies": {}`.
- **Honest receipts.** Every `VerificationReceipt` records proved claims, exact `ProofLevel` tags, unforgeable `EngineReceipt` tokens, and an explicit trust boundary.
- **Universal correctness vs opt-in policy.** `presets.recommended` checks universal correctness bugs. Accessibility, security, compliance, agentic, and performance policy packs are opt-in.

## Install

```sh
bun add @ontoapp/screenproof
```

Requirements: `node >= 22.5.0` or `bun >= 1.4.0`. Optional peer dependencies (`@ontoapp/bayleaf`, `typescript`, `@anomaly/tear`, `react`, `react-native`, `effect`, `eslint`) are only loaded when you use the matching subpath or engine.

## 60-second quick start

Export flat `init`, `update`, and `invariant` functions from a pure TypeScript UI machine:

```ts
import { bindUiMachine } from "@ontoapp/screenproof"
import { verifyStatechart } from "@ontoapp/screenproof/check"
import { fuzzUiMachine } from "@ontoapp/screenproof/testing"

export type State = { count: number; max: number }
export type Msg = { type: "inc" } | { type: "reset" }

export const init = (): State => ({ count: 0, max: 5 })

export const update = (state: State, msg: Msg) => (msg.type === "inc" ? { state: { ...state, count: Math.min(state.max, state.count + 1) } } : { state: { ...state, count: 0 } })

export const invariant = (state: State): boolean => state.count >= 0 && state.count <= state.max

const ui = bindUiMachine({ init, update, invariant }, { throwOnViolation: true })
ui.dispatch({ type: "inc" })
```

Run the CLI against your project:

```sh
screenproof check web/ --machine src/counter.ts --receipt receipt.md
screenproof statechart machine.json --mermaid
```

Read [Getting started](./docs/getting-started.md) for a full setup with `screenproof.config.ts` and CI.

## Proof levels

Screenproof never upgrades an unbacked claim. Rules claiming `smt-proved` must attach an unforgeable `EngineReceipt` minted by `ctx.bayleaf` or `ctx.smt` with `assertionCount >= 1`, or the kernel downgrades them to `static-ir-proved` and records the downgrade in `trustBoundary`.

| `ProofLevel`            | Meaning                                                                          | Typical engine                           |
| ----------------------- | -------------------------------------------------------------------------------- | ---------------------------------------- |
| `smt-proved`            | Discharged by an SMT solver or Dafny/Bayleaf verifier with a non-vacuous receipt | `bayleaf`, `z3`                          |
| `interval-proved`       | Proved over real/numeric intervals such as contrast bounds or touch targets      | `interval`                               |
| `model-checked`         | Exhaustive exploration over the finite state space or automaton                  | `model-checker`, `dfa`                   |
| `bounded-model-checked` | Finite-depth exploration such as DPOR race interleavings                         | `model-checker`                          |
| `static-ir-proved`      | Proved over extracted AST, HIR, or ViewIR without calling an external solver     | Static analyzer                          |
| `certifying-runtime`    | Output verified at runtime by a certifying predicate (`withCertifyingCheck`)     | Runtime wrapper                          |
| `property-checked`      | Tested with seeded random sequences and delta-shrinking                          | `fuzzUiMachine`                          |
| `runtime-monitored`     | Asserted on live state transitions in dev or test                                | `bindUiMachine`                          |
| `oracle-checked`        | Checked by a static audit or browser geometry oracle                             | `auditJsxDirectory`, `auditPageGeometry` |

See [Proof levels](./docs/proof-levels.md) for trust boundary rules and capability tokens.

## Correctness vs opt-in policy

| Preset           | Category    | Default in `recommended` | Focus                                                             |
| ---------------- | ----------- | ------------------------ | ----------------------------------------------------------------- |
| `recommended`    | Correctness | Yes                      | Universal correctness rules                                       |
| `a11yStrict`     | Policy      | No                       | Accessibility contrast, focus, motion, and aria-live rules        |
| `securityStrict` | Policy      | No                       | Taint, postMessage, sanitizer, headers, CSS exfil, and oCap rules |
| `compliance`     | Policy      | No                       | Anti-dark-pattern symmetry and consent checks                     |
| `agentic`        | Policy      | No                       | Dual-lattice IFC, HITL precedence, and AI tool-call boundaries    |
| `performance`    | Policy      | No                       | DOM cardinality and render-cost budget rules                      |
| `all`            | Combined    | No                       | Enables all built-in presets                                      |

See [Config and presets](./docs/config-and-presets.md) for `screenproof.config.{json,mjs,ts}` examples.

## Subpaths (12)

| Subpath                        | Runtime                       | Purpose                                                                                                                                                                |
| ------------------------------ | ----------------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `@ontoapp/screenproof`         | Browser / Worker / Bun / Node | `bindUiMachine`, `withCertifyingCheck`, `defineConfig`, `definePlugin`, `defineRule`, `presets`, `runRules`, receipts                                                  |
| `@ontoapp/screenproof/check`   | Browser / Worker / Bun / Node | 22 domain checkers (`statechart`, `focus`, `layout`, `color`, `i18n`, `routing`, `protocol`, `timing`, `sanitizer`, `headers`, `signals`, `lenses`, `agent`, and more) |
| `@ontoapp/screenproof/testing` | Browser / Worker / Bun / Node | `fuzzUiMachine`, `exploreRaces`, fault doubles, boundary witnesses, projection oracle, `expect*` matchers                                                              |
| `@ontoapp/screenproof/verify`  | Bun / Node >= 22.5            | `proveUiMachineSource`, `createVerifyProviders`, Z3/Bayleaf runners, React/taint/hydration/ocap/lens/render-cost verifiers, JSX audit                                  |
| `@ontoapp/screenproof/browser` | Bun / Node >= 22.5            | Dual-engine pure-CDP launcher (`blood-browser` and Chromium), `auditPageGeometry`, `crawlStatechart`, `renderHtmlReport`                                               |
| `@ontoapp/screenproof/plugins` | Browser / Worker / Bun / Node | Built-in rule plugin packs wired into `defineConfig` and `runRules`                                                                                                    |
| `@ontoapp/screenproof/eslint`  | Bun / Node >= 22.5            | ESLint 9 flat plugin and Oxlint `jsPlugins` presets (`recommended`, `a11yStrict`, `securityStrict`, `typeAware`)                                                       |
| `@ontoapp/screenproof/react`   | Browser / React 18+           | `useScreenproofMachine`, `createReactSnapshotSource`, `createScreenproofProvider`, `createReactProjectionAdapter`                                                      |
| `@ontoapp/screenproof/expo`    | React Native / Expo           | `useExpoScreenproofMachine`, `createExpoAppStateAdapter`, `verifyExpoSurfaceGeometry`, `createMobileSurfaceDriver`                                                     |
| `@ontoapp/screenproof/effect`  | Browser / Bun / Node          | `verifyEffectMachine` (Effect 3.x/4.x), `verifyEffectUi` (Effect 4.2 `effect/ui`), `fromEffectUiComponent`, `createTestHostBridge`                                     |
| `@ontoapp/screenproof/exact`   | Browser / Bun / Node          | Exact `0.x` `.contract` parser and compiler (`compileExactContract`), `createExactDriver`, `createExactAdapter`                                                        |
| `@ontoapp/screenproof/bundler` | Bun / Node >= 22.5            | Zero-overlay build-time hooks: `viteScreenproof`, `nextScreenproof`, `withExpoScreenproof`                                                                             |

## Documentation

- [Getting started](./docs/getting-started.md) — Install, write a machine, run your first receipt.
- [Proof levels](./docs/proof-levels.md) — Taxonomy, `EngineReceipt` enforcement, trust boundaries.
- [Config and presets](./docs/config-and-presets.md) — `screenproof.config.{json,mjs,ts}`, `presets.recommended`, overrides, engine limits.
- [Plugins and rules](./docs/plugins-and-rules.md) — `definePlugin`, `defineRule`, `RuleContext`, option schemas.
- [React adapter](./docs/react.md) — StrictMode-safe `useSyncExternalStore` snapshots and projection oracle.
- [Expo and React Native](./docs/expo.md) — `AppState` lifecycle, `44pt`/`48dp` geometry, `idb`/Maestro drivers.
- [Effect UI](./docs/effect-ui.md) — Effect 3.x TEA machines and Effect 4.2 (`effect/ui`) verification.
- [Exact contracts](./docs/exact.md) — `.contract` `0.x` parsing, compilation, and `ExactTransport` driver.
- [ESLint and Oxlint](./docs/eslint-and-oxlint.md) — Companion rules, flat configs, `withScreenproof`.
- [Browser oracle](./docs/browser-oracle.md) — Dual-engine CDP, `blood-browser` gap registry, HTML replay reports.
- [CLI reference](./docs/cli-reference.md) — Commands, flags, output formats, exit codes.
- [CI and release](./docs/ci-and-release.md) — GitHub Actions CI, npmjs.com Trusted Publishing for `ontospace/screenproof`, `publish.yml`.

Agent reference: [llms.txt](./llms.txt).

## Development

```sh
bun install
bun run typecheck
bun run build
bun test
bun run check:docs
bun run pack:check
```

## License

MIT — see [LICENSE](./LICENSE).
