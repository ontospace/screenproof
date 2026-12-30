# Exact contracts

`@ontoapp/screenproof/exact` parses and compiles versioned Exact `0.x` `.contract` files into Screenproof statecharts, `QF_LRA` layout specs, and `ViewNode` maps. It also adapts Exact hosts into a `SurfaceDriver`.

## Compile a `.contract` file

`compileExactContract` parses the source and emits compiled targets plus explicit `unmodeled` diagnostics for unknown directives. Unsupported contract versions (anything outside `0.x`) emit an `unsupported-version` error.

```ts
import { compileExactContract } from "@ontoapp/screenproof/exact"

const source = `
contract Checkout 0.1
initial idle
state idle
state submitting
state failed [error]
state done [terminal]
transition t1: idle -> submitting on submit [action: submit]
transition t2: submitting -> done on ok
transition t3: submitting -> failed on err
transition t4: failed -> idle on retry [recovery]
expect action submit
layout viewport 320..1440
layout box cta x=16 y=200 w=W - 32 h=44
view idle <button id="submit" action="submit">Pay</button>
`

const compiled = compileExactContract(source)
if (!compiled.ok) throw new Error(compiled.diagnostics.map((d) => d.message).join("\n"))
```

Output fields on `ExactCompileResult`:

- `contract`: structured `ExactContract` AST (`contractVersion: "0.x"`).
- `statechart`: compiled Harel `Statechart` for `verifyStatechart`.
- `linearSpec`: compiled `QF_LRA` `LinearSpec` (viewport bounds, non-negative sizes, right-edge no-overflow constraints).
- `views`: map of state IDs to `ViewNode` trees.
- `diagnostics` / `unmodeled`: explicit warnings and errors with line numbers.

Individual compiler helpers are also exported: `parseExactContract`, `compileExactToStatechart`, `compileExactToLinearSpec`, and `compileExactToViewNodes`.

## `ExactTransport` driver

Wrap an injectable `ExactTransport` supporting `tree`, `screenshot`, `tap`, `type`, `state`, `clock +<ms>`, and `clock settle` commands:

```ts
import { createExactAdapter, createExactDriver } from "@ontoapp/screenproof/exact"

const transport = {
  execute: async (cmd: string) => runExactHostCommand(cmd),
}

const driver = createExactDriver(transport)
await driver.tap("submit")
await driver.clockAdvance(100)
await driver.clockSettle()

const adapter = createExactAdapter(source, transport)
```

See [Config and presets](./config-and-presets.md) and [Proof levels](./proof-levels.md).
