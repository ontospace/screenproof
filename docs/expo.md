# Expo and React Native

`@ontoapp/screenproof/expo` adapts Screenproof to React Native and Expo with zero top-level `react-native` imports. Built bundles start with `"use client";`.

## AppState lifecycle hook

`useExpoScreenproofMachine` wraps `useScreenproofMachine` and dispatches typed messages when `AppState` transitions between `"active"`, `"background"`, and `"inactive"`.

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

For non-React usage, call `createExpoAppStateAdapter(AppState, options)` directly. It tracks bounded transition history (`maxHistory`, default `50`), exposes `isForeground()` / `isBackground()`, and cleans up cleanly on `dispose()`.

## Touch target and SafeArea geometry verification

`verifyExpoSurfaceGeometry` checks a `SurfaceGeometrySnapshot` and returns an `ExpoGeometryReport` with an `interval-proved` `EngineReceipt` when all checks pass.

Default minimums (`EXPO_MIN_TOUCH_TARGET`):

| Platform  | Minimum touch target |
| --------- | -------------------- |
| `ios`     | `44pt`               |
| `android` | `48dp`               |
| `web`     | `24px`               |
| `desktop` | `24px`               |

Checks run by `verifyExpoSurfaceGeometry`:

- Minimum touch target width and height (`screenproof/expo-touch-target`)
- Control occlusion (`screenproof/expo-control-occluded`)
- Top and bottom SafeArea insets (`screenproof/expo-safe-area-top`, `screenproof/expo-safe-area-bottom`)
- Soft keyboard occlusion (`screenproof/expo-keyboard-occlusion`)
- Viewport horizontal overflow (`screenproof/expo-viewport-overflow`, `screenproof/expo-control-overflow`)
- Pairwise overlap among active controls (`screenproof/expo-control-overlap`)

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

## Native mobile drivers (`idb` and Maestro)

Adapt an `idb`, Maestro, or custom transport into a `MobileSurfaceDriver` with `createMobileSurfaceDriver`:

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

To run verification at build time without injecting runtime overlays, wrap your Expo config with `withExpoScreenproof` from `@ontoapp/screenproof/bundler`.

See [React adapter](./react.md) and [Config and presets](./config-and-presets.md).
