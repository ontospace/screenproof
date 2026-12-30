// lemmascript-exempt(io-adapter): Universal SurfaceDriver and UiFrameworkAdapter interfaces shared across web, mobile, Effect UI, and Exact.
import type { Statechart } from "./statechart/types"

/** Minimal geometry snapshot for one interactive control on any surface (DOM, RN, Exact). */
export interface SurfaceControlBox {
  readonly id: string
  readonly label: string
  readonly x: number
  readonly y: number
  readonly width: number
  readonly height: number
  readonly occluded: boolean
  readonly disabled: boolean
  readonly contrastRatio?: number
  readonly isLargeText?: boolean
}

/** Universal surface geometry snapshot independent of browser or native host. */
export interface SurfaceGeometrySnapshot {
  readonly platform: "web" | "ios" | "android" | "desktop"
  readonly viewportWidth: number
  readonly viewportHeight: number
  readonly scrollWidth: number
  readonly clientWidth: number
  readonly safeAreaTop?: number
  readonly safeAreaBottom?: number
  readonly keyboardHeight?: number
  readonly controls: readonly SurfaceControlBox[]
}

/** Minimal focusable node snapshot for keyboard/a11y verification. */
export interface SurfaceFocusSnapshot {
  readonly activeId: string | null
  readonly tabOrder: readonly string[]
  readonly trapContainerId?: string
}

/** Universal driver implemented by Web CDP, Expo/RN, Effect UI TestHost, and Exact hosts. */
export interface SurfaceDriver {
  readonly name: string
  readonly engine: "blood-browser" | "chromium" | "native" | "headless"
  readonly snapshotGeometry: () => Promise<SurfaceGeometrySnapshot>
  readonly snapshotFocus?: () => Promise<SurfaceFocusSnapshot>
  readonly listControls: () => Promise<readonly string[]>
  readonly invokeAction: (actionKey: string) => Promise<void>
  readonly enterText?: (controlId: string, value: string) => Promise<void>
  readonly advanceClock?: (ms: number) => Promise<void>
  readonly reset?: () => Promise<void>
}

/** Adapter implemented by framework integrations (React, Expo, Effect UI, Exact, Onto). */
export interface UiFrameworkAdapter {
  readonly framework: string
  readonly extractStatechart: () => Promise<Statechart>
  readonly createDriver?: () => Promise<SurfaceDriver>
}
