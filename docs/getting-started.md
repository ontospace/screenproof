# Getting started

Install Screenproof and run it against an existing TypeScript UI codebase without creating a config file:

```sh
bun add -d @ontoapp/screenproof
bunx screenproof check src/
```

With npm, replace `bun add -d` with `npm install -D` and `bunx` with `npx`.

## Requirements

- Node `>= 22.5.0` or Bun `>= 1.4.0`.
- Optional: `z3` and `@ontoapp/bayleaf` to run solver-backed proofs.
- Optional: `blood-browser` or Chromium to run live page checks with `screenproof crawl`.

Framework and solver peer dependencies (`react`, `react-native`, `effect`, `eslint`, `@ontoapp/bayleaf`, `typescript`, `@anomaly/tear`) are optional. Install only the ones your project uses.

## 1. Run checks on an existing project

```sh
# Check source files for UI bugs
bunx screenproof check src/

# Crawl a running dev server for geometry, focus, reflow, CLS, headers, and jank
bunx screenproof crawl http://127.0.0.1:3000

# Check runtime, solvers, TypeScript, browser binaries, and config
bunx screenproof doctor

# Create a starter screenproof.config.json (with $schema)
bunx screenproof init
```

Pass `--format pretty|compact|json|sarif|github`, `--json`, or `--agent` to control output format. Pass `--changed` or `--staged` to scope checks to modified files, `--baseline <file>` / `--update-baseline <file>` for incremental adoption, and `--strict` to fail on warnings and inconclusive checks. See [CLI reference](./cli-reference.md) for every flag and exit code.

## 2. Write a UI machine

Export `init`, `update`, and `invariant` at the top level of a TypeScript module. Don't wrap them in an object factory; the prover reads top-level exports directly.

```ts
// src/counter.ts
export type CounterState = { readonly count: number; readonly max: number }
export type CounterMsg = { readonly type: "inc" } | { readonly type: "reset" }

export const init = (): CounterState => ({ count: 0, max: 5 })

export const update = (state: CounterState, msg: CounterMsg) =>
  msg.type === "inc" ? { state: { ...state, count: Math.min(state.max, state.count + 1) } } : { state: { ...state, count: 0 } }

export const invariant = (state: CounterState): boolean => state.count >= 0 && state.count <= state.max
```

## 3. Check invariants at runtime and with fuzzing

Use `bindUiMachine` from `@ontoapp/screenproof` to check `invariant` on every dispatch in dev or test. Use `fuzzUiMachine` from `@ontoapp/screenproof/testing` to run seeded message sequences and shrink any failing input:

```ts
import { bindUiMachine } from "@ontoapp/screenproof"
import { fuzzUiMachine } from "@ontoapp/screenproof/testing"
import * as counter from "./counter"

const ui = bindUiMachine(counter, { throwOnViolation: true })
ui.dispatch({ type: "inc" })

const report = fuzzUiMachine(counter, [() => ({ type: "inc" as const }), () => ({ type: "reset" as const })], {
  runs: 1000,
  seed: 42,
})

if (!report.ok) {
  throw new Error(`Counterexample found: ${report.replayToken ?? ""}`)
}
```

You can also run fuzzing from the CLI if the module exports `messageGenerators`, `generateMessage`, or `sampleMessages`:

```sh
bunx screenproof fuzz src/counter.ts --runs 1000 --seed 42 --twice
```

## 4. Prove a machine from TypeScript source

From the CLI:

```sh
bunx screenproof prove src/counter.ts
```

Or from TypeScript using `@ontoapp/screenproof/verify`:

```ts
import { readFileSync } from "node:fs"
import { proveUiMachineSource } from "@ontoapp/screenproof/verify"

const source = readFileSync("src/counter.ts", "utf8")
const result = await proveUiMachineSource(source, { fileName: "src/counter.ts" })
console.log(result.status, result.level)
```

`proveUiMachineSource` lowers the TypeScript AST to SSA-HIR, emits Dafny, checks for vacuous invariants, and proves the result with Bayleaf. It doesn't call `lsc`.

## Next steps

- Understand what each check guarantees in [Proof levels](./proof-levels.md).
- Configure presets and rule severities in [Config and presets](./config-and-presets.md).
- Add companion lint rules in [ESLint and Oxlint](./eslint-and-oxlint.md).
- Run live page audits in [Browser oracle](./browser-oracle.md).
