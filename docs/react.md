# React adapter

`@ontoapp/screenproof/react` connects Screenproof UI machines to React 18 and React 19 with zero hard imports from `react`. Built bundles start with `"use client";`.

## Exports

- `useScreenproofMachine` — Hook built on `useSyncExternalStore`.
- `createReactSnapshotSource` — Cached snapshot source with SSR stability.
- `createScreenproofProvider` / `createScreenproofProviderValue` — Structural context provider contract.
- `tryLoadReactHooks` — Optional dynamic `import("react")` loader.
- `extractProjectedViewFromReact` — Converts a React element tree to a `ProjectedView`.
- `createReactProjectionAdapter` — Wires a React render function into `checkStateProjections` and `UiFrameworkAdapter`.

## Subscribe with `useScreenproofMachine`

Pass your React hooks object so Screenproof stays dependency-free:

```tsx
import * as React from "react"
import { useScreenproofMachine } from "@ontoapp/screenproof/react"
import * as counter from "./counter"

export const Counter = () => {
  const { state, dispatch } = useScreenproofMachine(counter, {
    hooks: React,
    selector: (s) => s.count,
    bindOptions: { throwOnViolation: true },
  })

  return (
    <button type="button" onClick={() => dispatch({ type: "inc" })}>
      Count: {state}
    </button>
  )
}
```

### Why snapshots stay safe under StrictMode and SSR

`createReactSnapshotSource` caches both client and server snapshots:

- `getServerSnapshot()` returns the exact same cached initial value across calls to prevent hydration tearing and render loops.
- `getSnapshot()` memoizes the selected slice by `Object.is` (or your custom `isEqual`).
- `subscribe()` guards unsubscription with a `disposed` flag so React 19 StrictMode double-mount/unmount cycles leave zero leaked listeners.

## Provider contract

Use `createScreenproofProvider` to share runtime monitoring settings (`monitor`, `strictMode`, `throwOnViolation`, `onInvariantViolation`, `registerMachine`) through React context:

```ts
import * as React from "react"
import { createScreenproofProvider } from "@ontoapp/screenproof/react"

export const Screenproof = createScreenproofProvider(React)
```

Defaults (`DEFAULT_SCREENPROOF_PROVIDER_VALUE`): `monitor: true`, `strictMode: true`, `throwOnViolation: false`.

## Projection oracle

Verify that distinct UI states render distinguishable text, controls, or ARIA roles:

```ts
import { createReactProjectionAdapter } from "@ontoapp/screenproof/react"

const adapter = createReactProjectionAdapter({
  states: {
    idle: { status: "idle" },
    saving: { status: "saving" },
  },
  render: (s) => ({
    type: "button",
    props: { children: s.status === "idle" ? "Save" : "Saving..." },
  }),
})

const report = adapter.verifyProjections()
if (!report.ok) throw new Error("UI states collide visually.")
```

## Deep React static verification

For static checks on hooks, batched updates, effect termination, `exhaustive-deps`, and StrictMode safety, use `verifyReactComponent` and `verifyReactTree` from `@ontoapp/screenproof/verify`.

See [ESLint and Oxlint](./eslint-and-oxlint.md) for companion lint rules.
