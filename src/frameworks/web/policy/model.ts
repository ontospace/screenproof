import type { Node } from "../../../lang/ts"
import { JavaScriptThrow, RecordValue } from "../nav/values"
import { location, seq, set, term, type Site } from "../nav/model"

export { location, seq, set, term, type Site }
export const ACTIVATION = "web/transient-activation-expiry"
export const SANDBOX = "web/sandbox-policy-escape"
export const TRUSTED = "web/trusted-types-sink-bypass"
export const COOKIE = "web/cookie-isolation-policy"
export const BFCACHE = "web/bfcache-stale-lifecycle"

export type Rule = typeof ACTIVATION | typeof SANDBOX | typeof TRUSTED | typeof COOKIE | typeof BFCACHE
export type SiteOf = (node: Node) => Site

export interface Observation {
  readonly rule: Rule
  readonly site: Site
  readonly obligation: string
  readonly proposition: string
  readonly property: string
  readonly violation: string
  readonly model: Readonly<Record<string, unknown>>
}

export interface Issue {
  readonly rule: Rule
  readonly site: Site
  readonly reason: string
}

export { dafnyString as textTerm } from "../../expo/proof"

export interface PolicySink {
  observe(rule: Rule, node: Node, obligation: string, proposition: string, property: string, violation: string, model: Readonly<Record<string, unknown>>): void
  issue(rule: Rule, node: Node, reason: string): void
}

export const webError = (name: string): JavaScriptThrow => {
  const value = new RecordValue(name)
  value.fields.set("name", name)
  return new JavaScriptThrow(value, name)
}
