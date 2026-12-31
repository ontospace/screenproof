# Expo and React Native Reference

Use `@ontoapp/screenproof/expo`. It has zero top-level imports from `react-native` and carries `"use client"`.

## Geometry rules

`verifyExpoSurfaceGeometry(snapshot, options?)` checks:

- Touch target minimums (`EXPO_MIN_TOUCH_TARGET`): `44pt` on iOS, `48dp` on Android, `24px` on web/desktop.
- Control occlusion and pairwise overlap.
- Top and bottom `SafeArea` insets (`safeAreaTop`, `safeAreaBottom`).
- Soft keyboard occlusion (`keyboardHeight`).
- Horizontal viewport overflow (`scrollWidth <= clientWidth`).

Passing runs return an `interval-proved` result for the supplied snapshot.

## Lifecycle and drivers

- `createExpoAppStateAdapter(appState, options?)` — tracks `active`, `background`, and `inactive` transitions with bounded history and clean disposal.
- `useExpoScreenproofMachine(input, options)` — wraps `useScreenproofMachine` and dispatches `onForegroundMessage`, `onBackgroundMessage`, `onInactiveMessage`, or `onAppStateChange`.
- `createMobileSurfaceDriver(transport, name?)` — adapts injectable `idb` or Maestro transports into a `SurfaceDriver`.
- `withExpoScreenproof(config, options?)` (`@ontoapp/screenproof/bundler`) — build-time verification hook with zero runtime overlays (`skipSmt` defaults to `true`).

## Agent checklist

1. Verify both iOS (`44pt`) and Android (`48dp`) snapshots when touch controls change.
2. Check keyboard-open snapshots on form screens.
3. Ensure `AppState` listeners dispose cleanly on unmount.
4. State clearly in receipts that native driver checks prove the supplied `SurfaceGeometrySnapshot`, not unseen device sizes.
