// lemmascript-exempt(io-adapter): Injectable ExactTransport driver supporting tree, screenshot, tap, type, state, and clock commands.
import type { SurfaceDriver, SurfaceGeometrySnapshot } from "../surface"

/** Injectable command transport for Exact hosts (`tree`, `screenshot`, `tap`, `type`, `state`, `clock +<ms>`, `clock settle`). */
export interface ExactTransport {
  readonly execute: (command: string) => Promise<string>
  readonly getTree?: () => Promise<SurfaceGeometrySnapshot>
  readonly getScreenshot?: () => Promise<string | Uint8Array>
  readonly getState?: () => Promise<Readonly<Record<string, unknown>>>
  readonly reset?: () => Promise<void>
}

/** `SurfaceDriver` extended with native Exact protocol methods. */
export interface ExactDriver extends SurfaceDriver {
  readonly tree: () => Promise<SurfaceGeometrySnapshot>
  readonly screenshot: () => Promise<string | Uint8Array>
  readonly tap: (controlId: string) => Promise<void>
  readonly type: (controlId: string, text: string) => Promise<void>
  readonly state: () => Promise<Readonly<Record<string, unknown>>>
  readonly clockAdvance: (ms: number) => Promise<void>
  readonly clockSettle: () => Promise<void>
}

/** Create a `SurfaceDriver` backed by an injectable `ExactTransport`. */
export const createExactDriver = (transport: ExactTransport, name = "exact-driver"): ExactDriver => {
  const tree = async (): Promise<SurfaceGeometrySnapshot> => {
    if (transport.getTree !== undefined) return transport.getTree()
    const raw = await transport.execute("tree")
    return JSON.parse(raw) as SurfaceGeometrySnapshot
  }

  const screenshot = async (): Promise<string | Uint8Array> => {
    if (transport.getScreenshot !== undefined) return transport.getScreenshot()
    return transport.execute("screenshot")
  }

  const state = async (): Promise<Readonly<Record<string, unknown>>> => {
    if (transport.getState !== undefined) return transport.getState()
    const raw = await transport.execute("state")
    return JSON.parse(raw) as Readonly<Record<string, unknown>>
  }

  const tap = async (controlId: string): Promise<void> => {
    await transport.execute(`tap ${controlId}`)
  }

  const type = async (controlId: string, text: string): Promise<void> => {
    await transport.execute(`type ${controlId} ${JSON.stringify(text)}`)
  }

  const clockAdvance = async (ms: number): Promise<void> => {
    await transport.execute(`clock +${Math.max(0, Math.trunc(ms))}`)
  }

  const clockSettle = async (): Promise<void> => {
    await transport.execute("clock settle")
  }

  return {
    name,
    engine: "headless",
    tree,
    screenshot,
    tap,
    type,
    state,
    clockAdvance,
    clockSettle,
    snapshotGeometry: tree,
    listControls: async () => (await tree()).controls.filter((c) => !c.disabled).map((c) => c.id),
    invokeAction: tap,
    enterText: type,
    advanceClock: clockAdvance,
    ...(transport.reset !== undefined ? { reset: transport.reset } : {}),
  }
}
