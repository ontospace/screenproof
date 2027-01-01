// Synchronous lightningcss access. Node and Bun resolve the native addon at run time; browsers load the WebAssembly build.
import type { Declaration as CssAst, StyleSheet } from "lightningcss"

export type TypedDeclaration = CssAst
export type TypedStyleSheet = StyleSheet

interface VisitorInput {
  readonly filename: string
  readonly code: Uint8Array
  readonly errorRecovery?: boolean
  readonly visitor: {
    readonly StyleSheet?: (sheet: TypedStyleSheet) => void
    readonly Declaration?: (declaration: TypedDeclaration) => TypedDeclaration | void
  }
}

export interface CssEngine {
  readonly transform: (options: VisitorInput) => { readonly code: Uint8Array }
  readonly transformStyleAttribute: (options: VisitorInput) => { readonly code: Uint8Array }
}

type Require = (specifier: string) => unknown

interface NodeProcess {
  readonly getBuiltinModule?: (name: string) => { readonly createRequire: (from: string) => Require } | undefined
}

/** A module loader in Node and Bun. Browsers have none, so portable bundles never name a native package. */
const nodeRequire = (): Require | undefined => {
  const host = (globalThis as { readonly process?: NodeProcess }).process
  return host?.getBuiltinModule?.("node:module")?.createRequire(import.meta.url)
}

const isEngine = (value: unknown): value is CssEngine => typeof value === "object" && value !== null && "transform" in value && "transformStyleAttribute" in value

/** The WebAssembly build exports its functions before it is initialized, and then each call throws. */
const isReady = (candidate: CssEngine): boolean => {
  try {
    candidate.transformStyleAttribute({ filename: "ready.css", code: encodeCss("top:0"), visitor: {} })
    return true
  } catch {
    return false
  }
}

export const requireOptional = (specifier: string): unknown => {
  try {
    return nodeRequire()?.(specifier)
  } catch {
    return undefined
  }
}

let engine: CssEngine | undefined
let attempted = false

export const cssEngine = (): CssEngine | undefined => {
  if (engine !== undefined || attempted) return engine
  attempted = true
  for (const specifier of ["lightningcss", "lightningcss-wasm"]) {
    const loaded = requireOptional(specifier)
    if (!isEngine(loaded) || !isReady(loaded)) continue
    engine = loaded
    break
  }
  return engine
}

/** Load the WebAssembly parser. A browser must await this before it parses CSS text. */
export const loadCssParser = async (source?: string | URL): Promise<void> => {
  if (cssEngine() !== undefined) return
  const wasm = (await import("lightningcss-wasm")) as unknown as CssEngine & { readonly default?: (input?: string | URL) => Promise<void> }
  await wasm.default?.(source)
  engine = wasm
}

export const missingCssParser = "the CSS parser is not loaded; await loadCssParser() first"

const encoder = new globalThis.TextEncoder()
const decoder = new globalThis.TextDecoder()
export const encodeCss = (text: string): Uint8Array => {
  const bytes = encoder.encode(text)
  const host = globalThis as { readonly Buffer?: { readonly from: (buffer: ArrayBufferLike, offset: number, length: number) => Uint8Array } }
  return host.Buffer === undefined ? bytes : host.Buffer.from(bytes.buffer, bytes.byteOffset, bytes.byteLength)
}
export const decodeCss = (bytes: Uint8Array): string => decoder.decode(bytes)
