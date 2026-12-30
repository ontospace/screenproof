# @ontoapp/screenproof

Formal verification, hierarchical statecharts, and zero-cliff testing oracles for TypeScript UIs.

- **Zero runtime dependencies** in browser-safe subpaths (`.`, `./statechart`, `./testing`).
- **Gradual Verification Ladder:** proves flat-export pure UI machines with LemmaScript + Bayleaf when possible, falls back cleanly to seeded property fuzzing with delta-shrinking when constructs fall outside the SMT subset, and adds bounded runtime contract monitoring in dev/test.
- **Explicit trust boundary:** every verification receipt lists both **what is proved** and **what is NOT proved** (CSS layout, JSX faithfulness, remote APIs).

## Install

```sh
bun add @ontoapp/screenproof
```

## Subpaths

| Subpath | Runtime | Purpose |
| --- | --- | --- |
| `@ontoapp/screenproof` | Browser / Worker / Bun / Node | `bindUiMachine`, typed `MessageLog`, Level C invariant monitor, `createReceipt`, Markdown/text receipt formatters |
| `@ontoapp/screenproof/statechart` | Browser / Worker / Bun / Node | Hierarchical Harel `verifyStatechart`, `exportStatechartMermaid`, `exportKineticGraph` |
| `@ontoapp/screenproof/testing` | Browser / Worker / Bun / Node | `fuzzUiMachine` (delta-shrinking), `generateBoundaryWitnesses`, `createFaultTransport`, `checkStateProjections` |
| `@ontoapp/screenproof/verify` | Bun / Node >= 22.5 | `auditJsxDirectory`, `auditBundleSecurity`, `checkLemmaScriptSubset`, `synthesizePreservationHarness`, `checkInvariantStrength`, `verifyProject` |
| `@ontoapp/screenproof/browser` | Playwright / `@e2e-dev/web` | `auditPageGeometry` (occlusion, touch target, WCAG AA contrast, overlap, overflow), `toPseudoLocaleText`, `crawlStatechart` |

## Quickstart

```ts
import { bindUiMachine } from "@ontoapp/screenproof"
import { verifyStatechart } from "@ontoapp/screenproof/statechart"
import { fuzzUiMachine } from "@ontoapp/screenproof/testing"

export const init = () => ({ count: 0, max: 5 })
export const update = (state: { count: number; max: number }, msg: { type: "inc" | "reset" }) =>
  msg.type === "inc"
    ? { state: { ...state, count: Math.min(state.max, state.count + 1) } }
    : { state: { ...state, count: 0 } }
export const invariant = (state: { count: number; max: number }) => state.count >= 0 && state.count <= state.max

const ui = bindUiMachine({ init, update, invariant }, { throwOnViolation: true })
ui.dispatch({ type: "inc" })
```

Run the CLI against any frontend folder:

```sh
screenproof check web/ --machine src/counter.ts --receipt receipt.md
screenproof statechart machine.json --mermaid
```

## Gradual Verification Ladder

| Level | How it works | When it applies |
| --- | --- | --- |
| **A (`smt-proved`)** | LemmaScript `.ts -> .dfy` + Bayleaf preservation proof (`init` and `update`) | Flat-export pure TS module in the LemmaScript subset with `lsc` and `bayleaf` available |
| **B (`property-checked`)** | 1,000+ seeded random `Message` sequences with delta-shrinking | Modules using `Map`/`Set`/3rd-party libs or when SMT solver is unavailable |
| **C (`runtime-monitored`)** | Asserts `invariant(nextState)` on every dispatch in `bindUiMachine` | Always available in dev/test with zero tooling overhead |

## Trust boundary (what Screenproof cannot formally prove)

| Surface | Why | Mitigation |
| --- | --- | --- |
| CSS layout & rendering | SMT solvers do not model browser layout engines or GPU compositing | `auditPageGeometry` + `en-XA`/`ar-XB` pseudo-locales |
| JSX view faithfulness | Proving `update(state, msg)` does not prove JSX binds the right labels or handlers | `checkStateProjections` + `crawlStatechart` |
| External network & host runtime | Remote APIs, storage quotas, and JS engines sit outside the solver boundary | `createFaultTransport` + server-side authorization |

## Development

```sh
bun install
bun run typecheck
bun run build
bun test
bun run verify
bun run pack:check
```
