// Declaration positions. lightningcss gives a location to rules only, so a CSS syntax tree supplies the declarations of one block.
import { requireOptional } from "./engine"

interface Point {
  readonly line: number
  readonly column: number
  readonly index: number
}

export interface PositionNode {
  kind(): string | number
  text(): string
  range(): { readonly start: Point; readonly end: Point }
  children(): PositionNode[]
}

interface PositionParser {
  readonly Lang: { readonly Css: unknown }
  readonly parse: (language: unknown, source: string) => { root(): PositionNode }
}

export interface SourceDeclaration {
  readonly name: string
  readonly value: string
  readonly important: boolean
  readonly line: number
  readonly valueLine: number
}

const isParser = (value: unknown): value is PositionParser => typeof value === "object" && value !== null && "parse" in value && "Lang" in value

/** The declarations written directly in a block, in source order. */
const readDeclarations = (source: string, block: PositionNode): readonly SourceDeclaration[] =>
  block.children().flatMap((node) => {
    if (node.kind() !== "declaration") return []
    const parts = node.children()
    const colon = parts.findIndex((part) => part.kind() === ":")
    const name = parts[0]
    if (colon < 1 || name === undefined) return []
    const stop = parts.find((part, index) => index > colon && (part.kind() === "important" || part.kind() === ";"))
    const from = parts[colon]!.range().end
    return [
      {
        name: name.text(),
        value: source.slice(from.index, stop?.range().start.index ?? node.range().end.index).trim(),
        important: parts.some((part) => part.kind() === "important"),
        line: name.range().start.line + 1,
        valueLine: from.line + 1,
      },
    ]
  })

const blockOf = (node: PositionNode | undefined): PositionNode | undefined => node?.children().find((child) => child.kind() === "block" || child.kind() === "keyframe_block_list")

export class SourcePositions {
  readonly #source: string
  readonly #rules = new Map<string, PositionNode>()
  readonly #starts = new Set<PositionNode>()

  constructor(source: string, root: PositionNode) {
    this.#source = source
    const pending = [root]
    while (pending.length > 0) {
      const node = pending.pop()!
      const kind = String(node.kind())
      if (kind.endsWith("rule") || kind === "rule_set" || kind.endsWith("statement")) {
        const { line, column } = node.range().start
        this.#rules.set(`${line}:${column + 1}`, node)
        this.#starts.add(node)
      }
      // Only blocks contain rules, so selectors and values need no visit.
      if (kind === "block" || kind === "ERROR" || node === root) pending.push(...node.children())
      else if (this.#starts.has(node)) pending.push(...node.children().filter((child) => child.kind() === "block"))
    }
  }

  /** The declarations of the rule that starts at a lightningcss location. */
  block(line: number, column: number): readonly SourceDeclaration[] | undefined {
    const block = blockOf(this.#rules.get(`${line}:${column}`))
    return block === undefined ? undefined : readDeclarations(this.#source, block)
  }

  /** The authored selector and declarations of each keyframe block. */
  frames(line: number, column: number): readonly { readonly prelude: string; readonly declarations: readonly SourceDeclaration[] }[] | undefined {
    const list = blockOf(this.#rules.get(`${line}:${column}`))
    return list?.children().flatMap((frame) => {
      if (frame.kind() !== "keyframe_block") return []
      const block = blockOf(frame)
      if (block === undefined) return []
      return [{ prelude: this.#source.slice(frame.range().start.index, block.range().start.index).trim(), declarations: readDeclarations(this.#source, block) }]
    })
  }

  /** The text between the start of a rule and its block. */
  prelude(line: number, column: number): string | undefined {
    const node = this.#rules.get(`${line}:${column}`)
    const block = blockOf(node)
    return node === undefined ? undefined : this.#source.slice(node.range().start.index, block?.range().start.index ?? node.range().end.index).trim()
  }
}

let parser: PositionParser | undefined
let attempted = false

/** Build the index, or return undefined where the native syntax-tree package is unavailable, such as in a browser. */
export const sourcePositions = (source: string): SourcePositions | undefined => {
  if (!attempted) {
    attempted = true
    const loaded = requireOptional("@ast-grep/napi")
    if (isParser(loaded)) parser = loaded
  }
  if (parser === undefined) return undefined
  return new SourcePositions(source, parser.parse(parser.Lang.Css, source).root())
}
