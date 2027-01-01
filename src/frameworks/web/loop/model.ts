import type { Node, SourceFile } from "../../../lang/ts"

export const RACE = "web/event-loop-task-race"
export const DRIFT = "web/timer-throttle-drift"
export const CAUSE = "web/causal-effect-leak"
export const STARVE = "web/microtask-observer-starvation"
export const REJECT = "web/unhandled-rejection-window"

export type LoopRule = typeof RACE | typeof DRIFT | typeof CAUSE | typeof STARVE | typeof REJECT
export type TaskSource = "Script" | "Timer" | "Network" | "UserInteraction" | "DomManipulation" | "Render" | "Port" | "Microtask"

export interface Site {
  readonly file: string
  readonly line: number
  readonly column: number
}

export const fileOf = (source: SourceFile): string => (source.fileName.startsWith("/") ? source.fileName.slice(1) : source.fileName)
export const siteOf = (node: Node, inline?: ReadonlyMap<string, string>): Site => {
  const source = node.getSourceFile()
  const pos = source.getLineAndCharacterOfPosition(node.getStart(source))
  const path = fileOf(source)
  return { file: inline?.get(path) ?? path, line: pos.line + 1, column: pos.character + 1 }
}
export const locationOf = (site: Site): string => `${site.file}:${site.line}:${site.column}`

export interface Projection {
  readonly rule: LoopRule
  readonly site: Site
  readonly proposition: string
  readonly property: string
  readonly violation: string
  readonly witness: Readonly<Record<string, unknown>>
}

export class LoopOpaque extends Error {
  constructor(
    readonly node: Node,
    message: string,
    readonly rule?: LoopRule
  ) {
    super(message)
  }
}

export const dfyString = (text: string): string => {
  const chunks: string[] = []
  for (const ch of text) {
    const code = ch.codePointAt(0)!
    if (code >= 0x20 && code <= 0x7e && ch !== '"' && ch !== "\\") chunks.push(ch)
    else chunks.push("~" + code.toString(16) + "~")
  }
  // Escape the delimiter as well. The source alphabet and encoded alphabet
  // must not collide when values are passed to the equality predicates.
  return '"' + chunks.map((chunk) => (chunk === "~" ? "~7e~" : chunk)).join("") + '"'
}

export const dfySeq = (items: readonly string[]): string => "[" + items.join(", ") + "]"
