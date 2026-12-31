# React

Use `@ontoapp/screenproof/react` to bind Screenproof UI machines to React 18 and React 19 components. It doesn't import `react` directly, so pass your `React` hooks object when calling hooks or creating a provider. Built bundles start with `"use client";`.

## Bind a machine with `useScreenproofMachine`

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

### Snapshot behavior under StrictMode and SSR

`createReactSnapshotSource` backs `useScreenproofMachine` using `useSyncExternalStore`:

- `getServerSnapshot()` returns the same cached initial value across calls to avoid hydration mismatches and render loops.
- `getSnapshot()` memoizes the selected slice with `Object.is` (or your custom `isEqual`).
- `subscribe()` tracks disposal so React 19 StrictMode double-mount cycles don't leak listeners.

## Share monitoring settings with a provider

```ts
import * as React from "react"
import { createScreenproofProvider } from "@ontoapp/screenproof/react"

export const Screenproof = createScreenproofProvider(React)
```

Defaults (`DEFAULT_SCREENPROOF_PROVIDER_VALUE`): `monitor: true`, `strictMode: true`, `throwOnViolation: false`. Override `monitor`, `strictMode`, `throwOnViolation`, `onInvariantViolation`, or `registerMachine` via `createScreenproofProviderValue`.

## Check that states render distinct UI

Use `createReactProjectionAdapter` to verify that distinct states produce distinguishable text, controls, or ARIA roles:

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

## Exports

- `useScreenproofMachine` — Hook built on `useSyncExternalStore`.
- `createReactSnapshotSource` — Memoized snapshot source for client and SSR reads.
- `createScreenproofProvider` / `createScreenproofProviderValue` — Context provider helper.
- `tryLoadReactHooks` — Optional dynamic `import("react")` loader.
- `extractProjectedViewFromReact` — Converts a React element tree into a `ProjectedView`.
- `createReactProjectionAdapter` — Connects a React render function to `checkStateProjections`.

For static checks on hooks, batched updates, effect loops, `exhaustive-deps`, and StrictMode cleanup, use `verifyReactComponent` and `verifyReactTree` (or `verifyReactTreeDeep` for cross-component ping-pong, commit order, identity leaks, and concurrent tearing) from `@ontoapp/screenproof/verify`.

See [Deep verification](./deep-verification.md) and [ESLint and Oxlint](./eslint-and-oxlint.md) for companion lint rules.
