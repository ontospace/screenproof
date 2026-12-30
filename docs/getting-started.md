# Getting started

`@ontoapp/screenproof` verifies TypeScript UIs with pure state machines, domain checkers, static verifiers, linter rules, and a browser geometry oracle.

## Prerequisites

- `node >= 22.5.0` or `bun >= 1.4.0`.
- Optional: `z3` and `@ontoapp/bayleaf` for `smt-proved` proofs.
- Optional: `blood-browser` or Chromium for live CDP checks.

## 1. Install

```sh
bun add @ontoapp/screenproof
```

The package declares zero runtime dependencies. Framework and solver peers are optional and load only when used.

## 2. Write a flat-export UI machine

Export `init`, `update`, and `invariant` at the top level of a TypeScript module. Do not wrap them inside an object-literal factory.

```ts
// src/counter.ts
export type CounterState = { readonly count: number; readonly max: number }
export type CounterMsg = { readonly type: "inc" } | { readonly type: "reset" }

export const init = (): CounterState => ({ count: 0, max: 5 })

export const update = (state: CounterState, msg: CounterMsg) =>
  msg.type === "inc"
    ? { state: { ...state, count: Math.min(state.max, state.count + 1) } }
    : { state: { ...state, count: 0 } }

export const invariant = (state: CounterState): boolean =>
  state.count >= 0 && state.count <= state.max
```

## 3. Bind at runtime and test with fuzzing

Use `bindUiMachine` from `@ontoapp/screenproof` to enforce `invariant` on every transition in dev or test. Pair it with `fuzzUiMachine` from `@ontoapp/screenproof/testing` for seeded property testing with delta-shrinking.

```ts
import { bindUiMachine } from "@ontoapp/screenproof"
import { fuzzUiMachine } from "@ontoapp/screenproof/testing"
import * as counter from "./counter"

const ui = bindUiMachine(counter, { throwOnViolation: true })
ui.dispatch({ type: "inc" })

const report = fuzzUiMachine(
  counter,
  [() => ({ type: "inc" as const }), () => ({ type: "reset" as const })],
  { runs: 1000, seed: 42 }
)

if (!report.ok) {
  throw new Error(`Counterexample found: ${report.failure?.replayToken ?? ""}`)
}
```

## 4. Run the CLI

Run static checks, optional statechart verification, and machine verification in one command:

```sh
screenproof check . --machine src/counter.ts --receipt receipt.md
```

Pass `--json` for machine-readable output. Pass `--strict` to treat warnings as errors. See [CLI reference](./cli-reference.md) for all flags and exit codes.

## 5. Prove directly from TypeScript source

Use `proveUiMachineSource` from `@ontoapp/screenproof/verify` to lower TypeScript AST to SSA-HIR, emit Dafny, check vacuity, and prove with Bayleaf without invoking `lsc`:

```ts
import { readFileSync } from "node:fs"
import { proveUiMachineSource } from "@ontoapp/screenproof/verify"

const source = readFileSync("src/counter.ts", "utf8")
const result = await proveUiMachineSource(source, { fileName: "src/counter.ts" })
console.log(result.status, result.level)
```

## Next steps

- Understand assurance tags in [Proof levels](./proof-levels.md).
- Configure rule packs in [Config and presets](./config-and-presets.md).
- Add companion lint checks in [ESLint and Oxlint](./eslint-and-oxlint.md).
- Add live geometry verification in [Browser oracle](./browser-oracle.md).
