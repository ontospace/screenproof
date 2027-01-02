import { type Exit } from "./resource-flow"
import type { ResourceTypestateFindingCode } from "./resource-types"
import type { Symbol, Fn } from "./resource-explore"

export const RELEASE_BY_KIND: Readonly<Record<string, string>> = {
  objectURL: "revokeObjectURL",
  observer: "disconnect",
  gpu: "destroy",
  audio: "close",
  socket: "close",
  reader: "releaseLock",
  track: "stop",
}

export const CONSTRUCTORS: Readonly<Record<string, string>> = {
  ResizeObserver: "observer",
  MutationObserver: "observer",
  IntersectionObserver: "observer",
  AudioContext: "audio",
  webkitAudioContext: "audio",
  WebSocket: "socket",
  EventSource: "socket",
  ArrayBuffer: "buffer",
  MessagePort: "transferable",
  ImageBitmap: "transferable",
  OffscreenCanvas: "transferable",
}

export type Value =
  | { readonly kind: "ref" | "view" | "string-input" | "length-input"; readonly id: string }
  | { readonly kind: "tracks"; readonly id: string }
  | { readonly kind: "const"; readonly value: boolean | number | string | null | undefined }
  | { readonly kind: "input"; readonly id: string }
  | { readonly kind: "not"; readonly value: Value }
  | { readonly kind: "function"; readonly fn: Fn }
  | { readonly kind: "list"; readonly values: readonly Value[] }
  | { readonly kind: "record"; readonly fields: ReadonlyMap<string, Value> }
  | { readonly kind: "unknown" }

export interface Lease {
  readonly type: string
  readonly name: string
  readonly line: number
  readonly live: boolean
  readonly detachedAt?: number
}

export interface State {
  readonly variables: Map<Symbol, Value>
  readonly leases: Map<string, Lease>
  readonly assumptions: Map<string, boolean>
  readonly timed?: ReadonlyMap<string, Fn>
  readonly path: readonly string[]
  readonly opaque: boolean
  readonly returned?: Value
}

export const UNKNOWN: Value = { kind: "unknown" }

export const constant = (value: boolean | number | string | null | undefined): Value => ({ kind: "const", value })

export const clone = (state: State, label?: string): State => ({
  ...state,
  variables: new Map(state.variables),
  leases: new Map(state.leases),
  assumptions: new Map(state.assumptions),
  path: label ? [...state.path, label] : state.path,
  timed: new Map(state.timed),
})

export const isOwned = (lease: Lease): boolean => lease.type !== "buffer" && lease.type !== "transferable"

export const codeFor = (effect: boolean, mode: Exit): ResourceTypestateFindingCode =>
  effect ? "resource-leak-use-effect" : mode === "throw" ? "resource-leak-throw-path" : mode === "return" ? "resource-leak-early-return" : "resource-leak-missing-cleanup"
