# Zero-`lsc` Proving Reference

Use `screenproof prove [PATH]` or `proveUiMachineSource` from `@ontoapp/screenproof/verify`.

## Pipeline

1. **AST to SSA-HIR** (`lowerTypeScriptToHir`). Rejects unsupported constructs with explicit reasons (fail-closed).
2. **Dafny emission** (`emitDafnyFromHir`). Generates preservation and law lemmas directly from flat exports (`init`, `update`, `invariant`).
3. **Vacuity check** (`checkDafnyVacuity`). Rejects tautological invariants and vacuous obligations before calling the solver.
4. **Bayleaf proof** (`proveDafnyWithBayleaf`). Uses native `bayleaf` or WASM fallback with `VcCache` keying. Never runs `.NET Dafny` or `lsc`.
5. **Receipt minting.** Mints an unforgeable `WeakMap`-backed `EngineReceipt` with `assertionCount >= 1` only when the solver returns `verified`.

## Flat-export UI machine convention

Export pure top-level functions so HIR lowering can inspect them directly:

```ts
export const init = () => ({ count: 0, max: 5 })
export const update = (state: { count: number; max: number }, msg: { type: "inc" | "reset" }) =>
  msg.type === "inc"
    ? { state: { ...state, count: Math.min(state.max, state.count + 1) } }
    : { state: { ...state, count: 0 } }
export const invariant = (state: { count: number; max: number }): boolean =>
  state.count >= 0 && state.count <= state.max
```

## When constructs fall outside the HIR subset

Do not force unsafe assumptions or `//@ assume`.
Run `screenproof fuzz <file> --runs 1000 --seed 1337 --twice` instead, and record `property-checked` honestly in the receipt.
Verify any emitted `sp1_...` token with `screenproof replay <token>`.
