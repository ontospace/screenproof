# Exact `0.x` `.contract` Reference

Use `@ontoapp/screenproof/exact` to parse and compile versioned Exact `0.x` `.contract` files.

## Compilation outputs

`compileExactContract(source)` produces:

- `statechart` — Harel `Statechart` with nodes, transitions, `errorStates`, and `expectedActions`.
- `linearSpec` — `QF_LRA` `LinearSpec` with viewport bounds (`layout viewport MIN..MAX`), box non-negativity, no-right-overflow equations, and custom linear constraints.
- `views` — `Record<string, ViewNode>` extracted from `view <state> <markup>`.
- `diagnostics` and `unmodeled` — explicit warnings/errors with line numbers and raw directive text.

## Adapter APIs

- `parseExactContract(source)` — parses without dropping unknown directives.
- `compileExactToStatechart(contract)`, `compileExactToLinearSpec(contract)`, `compileExactToViewNodes(contract)`.
- `createExactAdapter(source, transport?)` — exposes a `UiFrameworkAdapter`.
- `createExactDriver(transport)` — wraps an Exact transport as a `SurfaceDriver`.

## Agent checklist

1. Treat every `unmodeled` diagnostic as a trust-boundary gap, never as a silent pass.
2. Confirm contract headers use version `0.x`; other versions emit `unsupported-version`.
3. Feed `compiled.linearSpec` into `solveLinearSpec` from `@ontoapp/screenproof/verify` for `QF_LRA` layout proofs.
4. Feed `compiled.statechart` into `verifyStatechart` to catch dead ends and missing recovery paths.
