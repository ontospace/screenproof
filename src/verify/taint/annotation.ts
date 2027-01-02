// Reads explicit `@taint` labels. The TypeScript tree gives the JSDoc tags, and the scanner gives other comments.
import type { TsModule, TsNode, TsSourceFile } from "../ast-utils"
import type { TaintLabel, TaintSet } from "./lattice"

const LABEL = /^(public|internal|auth-token|secret|pii)(?::([a-zA-Z0-9_-]+))?(?![a-zA-Z0-9_:-])/i

const readLabel = (value: string): readonly TaintLabel[] => {
  const [, name, tag] = LABEL.exec(value.trimStart()) ?? []
  const kind = name?.toLowerCase() as TaintLabel["kind"] | undefined
  if (kind === undefined || (tag !== undefined && kind !== "pii")) return []
  return [kind === "pii" ? { kind, tag: tag ?? "generic" } : { kind }]
}

/** Labels on a parameter, or on the statement that holds a variable list. Each tag counts. Undefined means no annotation. */
export const readTaintAnnotation = (ts: TsModule, sf: TsSourceFile, node: TsNode): TaintSet | undefined => {
  const owners = ts.isVariableDeclarationList(node) ? [node, node.parent] : [node]
  const docs = owners.flatMap((owner) => owner.jsDoc ?? [])
  const documented = docs
    .flatMap((doc) => [...(doc.tags ?? [])])
    .filter((tag) => tag.tagName.text === "taint")
    .map((tag) => ts.getTextOfJSDocComment(tag.comment) ?? "")
  const start = node.getFullStart()
  // The scanner calls a comment after `(` or `,` on the same line a trailing comment. It is before the parameter that it describes.
  const inline = ts.isParameter(node) ? (ts.getTrailingCommentRanges(sf.text, start) ?? []).filter(({ kind }) => kind === ts.SyntaxKind.MultiLineCommentTrivia) : []
  const comments = [...inline, ...(ts.getLeadingCommentRanges(sf.text, start) ?? [])].filter(({ pos }) => !docs.some((doc) => doc.pos === pos))
  // A comment that is not JSDoc has no tags in the tree. The label follows each `@taint` in it.
  const plain = comments.flatMap(({ pos, end }) => sf.text.slice(pos, end).split("@taint").slice(1)).filter((text) => /^\s/.test(text))
  const labels = [...documented, ...plain].flatMap(readLabel)
  return labels.length === 0 ? undefined : labels
}
