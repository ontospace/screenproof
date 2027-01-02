// Class candidates for Tailwind: class attributes in markup, and string literals in code.
import type { Node } from "../ts"
import { readHtmlTree } from "../html/parse"

export interface CandidateFile {
  readonly path: string
  readonly source: string
}

const words = (text: string): readonly string[] => text.split(/\s+/).filter((word) => word !== "")
const binding = new Set([":class", "v-bind:class"])

/** Tailwind ignores a candidate that names no utility, so a literal with other text adds no rule. */
export const classCandidates = async (markup: readonly CandidateFile[], code: readonly CandidateFile[]): Promise<ReadonlySet<string>> => {
  const found = new Set<string>()
  const add = (text: string): void => {
    for (const word of words(text)) found.add(word)
  }
  const expressions: { readonly path: string; readonly code: string }[] = []
  for (const { path, source } of markup)
    for (const { attributes } of readHtmlTree(source).elements)
      for (const [name, { value }] of attributes) {
        if (name === "class") add(value)
        else if (binding.has(name)) expressions.push({ path: `${path}.class-${expressions.length}.ts`, code: `(${value})` })
      }
  const sources = [...code.map(({ path, source }) => ({ path, code: source })), ...expressions]
  if (sources.length === 0) return found
  const [ast, ts] = await Promise.all([import("tsrs/ast"), import("../ts")])
  const visit = (node: Node): void => {
    if (ts.isStringLiteralLike(node) || ast.isJsxText(node) || ast.isTemplateHead(node) || ast.isTemplateMiddle(node) || ast.isTemplateTail(node)) add(node.text)
    node.forEachChild(visit)
  }
  for (const file of (await ts.parseSources(sources)).values()) visit(file)
  return found
}
