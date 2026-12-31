# Expo and React Native

Use `@ontoapp/screenproof/expo` to connect Screenproof machines to `AppState` and check touch targets, SafeArea insets, keyboard occlusion, and overlap on mobile layouts. It doesn't import `react-native` at the top level, and built bundles start with `"use client";`.

## Bind a machine to `AppState`

`useExpoScreenproofMachine` wraps `useScreenproofMachine` and dispatches typed messages when `AppState` moves between `"active"`, `"background"`, and `"inactive"`:

```ts
import * as React from "react"
import { AppState } from "react-native"
import { useExpoScreenproofMachine } from "@ontoapp/screenproof/expo"
import * as session from "./session-machine"

export const useSession = () =>
  useExpoScreenproofMachine(session, {
    hooks: React,
    appState: AppState,
    onForegroundMessage: { type: "app-foreground" },
    onBackgroundMessage: { type: "app-background" },
    onInactiveMessage: { type: "app-inactive" },
  })
```

Outside React, call `createExpoAppStateAdapter(AppState, options)`. It keeps a bounded transition history (`maxHistory`, default `50`), exposes `isForeground()` and `isBackground()`, and cleans up on `dispose()`.

## Check touch targets, SafeArea, and keyboard occlusion

Pass a `SurfaceGeometrySnapshot` to `verifyExpoSurfaceGeometry`:

```ts
import { verifyExpoSurfaceGeometry } from "@ontoapp/screenproof/expo"

const report = verifyExpoSurfaceGeometry({
  platform: "ios",
  viewportWidth: 390,
  viewportHeight: 844,
  scrollWidth: 390,
  clientWidth: 390,
  safeAreaTop: 59,
  safeAreaBottom: 34,
  keyboardHeight: 336,
  controls: [{ id: "submit", label: "Submit", x: 16, y: 420, width: 358, height: 48 }],
})
```

Default minimum touch targets (`EXPO_MIN_TOUCH_TARGET`):

| Platform  | Minimum size |
| --------- | ------------ |
| `ios`     | `44pt`       |
| `android` | `48dp`       |
| `web`     | `24px`       |
| `desktop` | `24px`       |

Checks performed:

- Minimum touch target width and height (`screenproof/expo-touch-target`)
- Control occlusion (`screenproof/expo-control-occluded`)
- Top and bottom SafeArea insets (`screenproof/expo-safe-area-top`, `screenproof/expo-safe-area-bottom`)
- Soft keyboard occlusion (`screenproof/expo-keyboard-occlusion`)
- Viewport horizontal overflow (`screenproof/expo-viewport-overflow`, `screenproof/expo-control-overflow`)
- Pairwise overlap among active controls (`screenproof/expo-control-overlap`)

Passing runs return an `interval-proved` result for the supplied snapshot.

## Adapt `idb` or Maestro drivers

Wrap an `idb`, Maestro, or custom transport into a `MobileSurfaceDriver`:

```ts
import { createMobileSurfaceDriver } from "@ontoapp/screenproof/expo"

const driver = createMobileSurfaceDriver({
  backend: "maestro",
  describeHierarchy: async () => fetchSnapshotFromMaestro(),
  tap: async (targetId) => runMaestroTap(targetId),
  inputText: async (targetId, value) => runMaestroInput(targetId, value),
})

const geometry = await driver.verifyGeometry()
```

## Build-time Expo config hook

Wrap your Expo config with `withExpoScreenproof` from `@ontoapp/screenproof/bundler` to run checks at build time without injecting runtime overlays. See [Bundler integration](./bundler.md).

See [React](./react.md) and [Config and presets](./config-and-presets.md).
