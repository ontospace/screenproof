import type { Node } from "../../../lang/ts"
import type { Site } from "../nav/model"
import type { Native, Value } from "../nav/values"

export const BODY = "web/fetch-double-body-read"
export const LOCK = "web/stream-reader-lock-leak"
export const STATUS = "web/fetch-status-opaque-trap"
export const CORS = "web/fetch-cors-redirect-cred"
export const ORIGIN = "web/opaque-null-origin-eq"
export const ABORT = "web/abort-signal-race-leak"
export const TEXT = "web/textdecoder-stream-chunk-split"
export type FetchRule = typeof BODY | typeof LOCK | typeof STATUS | typeof CORS | typeof ORIGIN | typeof ABORT | typeof TEXT

export interface Observation {
  readonly rule: FetchRule
  readonly node: Node
  readonly property: string
  readonly proposition: string
  readonly certificate?: string
  readonly violation: string
  readonly evidence: Readonly<Record<string, unknown>>
  readonly replay: () => Promise<Readonly<Record<string, unknown>> | undefined>
}

export interface Issue {
  readonly rule: FetchRule
  readonly site: Site
  readonly reason: string
}
export interface RuntimeInput {
  readonly entry: string
  readonly args: Readonly<Record<string, unknown>>
  readonly choices: readonly { label: string; choice: number }[]
  readonly jobs: readonly { time: number; queue: string; job: string }[]
  readonly origins: { readonly base: string; readonly opaque: boolean }
}
export interface Row extends Omit<Observation, "node"> {
  readonly site: Site
  readonly input: RuntimeInput
}

type Atom = string | number | boolean
export const term = (name: string, ...values: readonly Atom[]): string => `${name}(${values.join(", ")})`
export const seq = (values: readonly Atom[]): string => `[${values.join(", ")}]`
export const ints = (values: Iterable<number>): string => seq([...values])
export const units = (text: string): string => ints(Array.from({ length: text.length }, (_, i) => text.charCodeAt(i)))
export const textCode = (text: string): string => ints(Array.from(text, (c) => c.codePointAt(0)!))
export type Member = { readonly value: Value } | undefined
export type NativeAction = (args: readonly Value[], site: Node) => Promise<Value>
export type NativeMethod = (receiver: Value, name: string, action: NativeAction) => Native
