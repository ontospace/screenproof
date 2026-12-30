# React 18/19 Reference

Use `@ontoapp/screenproof/react`. It has zero hard imports from `react` and carries `"use client"` in the built bundle.

## Core APIs

- `useScreenproofMachine(machine, { hooks, bindOptions?, selector?, isEqual?, serverState? })` — subscribes through `useSyncExternalStore`.
- `createReactSnapshotSource(machine, options?)` — caches `getSnapshot` and `getServerSnapshot` so React 19 StrictMode and SSR hydration do not tear or loop.
- `createScreenproofProvider(hooks?)` — configures monitoring, `strictMode`, and `throwOnViolation`.
- `createReactProjectionAdapter({ render, states, statechart?, createDriver? })` — extracts `ProjectedView` (`text`, `controls`, `roles`) for `checkStateProjections`.
- `extractProjectedViewFromReact(node)` — extracts interactive control labels and ARIA roles from element trees.

## Agent checklist

1. Keep UI state transitions in flat-export pure machine modules (`init`, `update`, `invariant`).
2. Keep JSX thin so `render(state)` mirrors machine states cleanly.
3. Run `verifyReactComponent` or `verifyReactTree` from `@ontoapp/screenproof/verify` when checking hook/effect discipline.
4. Keep `@ontoapp/screenproof/eslint` active with `require-deps-intent` so every `exhaustive-deps` disable explains its rationale.
5. Do not claim `smt-proved` for JSX bindings; JSX checks sit at `oracle-checked` or `static-ir-proved`.
