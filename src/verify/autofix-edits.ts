// Compose complete repair plans and produce one diff hunk per affected line range.
import { applyTextEdits, type TextEdit } from "./autofix-ast"

export interface FixPlan {
  readonly code: string
  readonly edits: readonly TextEdit[]
  readonly key?: string
}

export interface AutofixDiff {
  readonly file: string
  readonly line: number
  readonly code: string
  readonly before: string
  readonly after: string
  readonly afterLine?: number
  readonly beforeNoNewline?: boolean
  readonly afterNoNewline?: boolean
}

type CodedEdit = TextEdit & { readonly code: string }
type PlannedEdit = TextEdit & { readonly plan: number }

const compare = (a: TextEdit, b: TextEdit): number => a.start - b.start || a.end - b.end
const editKey = (edit: TextEdit): string => JSON.stringify([edit.start, edit.end, edit.replacement])

const editIsValid = (edit: TextEdit, source: string): boolean =>
  Number.isInteger(edit.start) &&
  Number.isInteger(edit.end) &&
  edit.start >= 0 &&
  edit.end >= edit.start &&
  edit.end <= source.length &&
  source.slice(edit.start, edit.end) !== edit.replacement

const overlaps = (first: TextEdit, second: TextEdit): boolean => first.start === second.start || first.end > second.start

interface ComposedEdits {
  readonly edits: CodedEdit[]
  readonly keys: readonly string[]
}

/** Keep duplicates once and reject every plan involved in a contradictory overlap. */
export const composeEdits = (source: string, plans: readonly FixPlan[]): ComposedEdits => {
  const valid = plans.filter((plan) => plan.edits.length > 0 && plan.edits.every((edit) => editIsValid(edit, source)))
  const ordered = valid.flatMap((plan, index) => plan.edits.map((edit): PlannedEdit => ({ ...edit, plan: index }))).sort(compare)
  const rejected = new Set<number>()
  const keys = new Map(ordered.map((edit) => [edit, editKey(edit)]))
  for (const [index, first] of ordered.entries()) {
    for (let next = index + 1; next < ordered.length; next++) {
      const second = ordered[next]!
      if (!overlaps(first, second)) break
      if (keys.get(first) !== keys.get(second)) {
        rejected.add(first.plan)
        rejected.add(second.plan)
      }
    }
  }
  const unique = new Map<string, CodedEdit>()
  for (const edit of ordered) {
    if (rejected.has(edit.plan)) continue
    const key = keys.get(edit)!
    if (!unique.has(key)) unique.set(key, { start: edit.start, end: edit.end, replacement: edit.replacement, code: valid[edit.plan]!.code })
  }
  return { edits: [...unique.values()], keys: valid.flatMap(({ key }, index) => (key !== undefined && !rejected.has(index) ? [key] : [])) }
}

const startOfLine = (source: string, at: number): number => (at === 0 ? 0 : source.lastIndexOf("\n", at - 1) + 1)
const endOfLine = (source: string, at: number): number => {
  const end = source.indexOf("\n", at)
  return end === -1 ? source.length : end
}
const linesIn = (text: string): number => text.split("\n").length

interface LineEditGroup {
  readonly start: number
  end: number
  readonly edits: CodedEdit[]
}

export const previewEdits = (file: string, source: string, edits: readonly CodedEdit[]): AutofixDiff[] => {
  const groups: LineEditGroup[] = []
  for (const edit of edits) {
    const start = startOfLine(source, edit.start)
    const end = endOfLine(source, edit.end)
    const previous = groups.at(-1)
    if (previous && start <= previous.end) {
      previous.end = end
      previous.edits.push(edit)
    } else groups.push({ start, end, edits: [edit] })
  }
  let line = 1
  let offset = 0
  let delta = 0
  return groups.map((group) => {
    line += linesIn(source.slice(offset, group.start)) - 1
    offset = group.start
    const before = source.slice(group.start, group.end)
    const after = applyTextEdits(
      before,
      group.edits.map((edit) => ({ ...edit, start: edit.start - group.start, end: edit.end - group.start }))
    )
    const afterLine = line + delta
    delta += linesIn(after) - linesIn(before)
    const noNewline = group.end === source.length
    return {
      file,
      line,
      afterLine,
      code: group.edits[0]!.code,
      before,
      after,
      ...(noNewline ? { beforeNoNewline: true, ...(after.endsWith("\n") ? {} : { afterNoNewline: true }) } : {}),
    }
  })
}

const side = (s: string, prefix: string, noNewline: boolean | undefined): string[] => [
  ...s.split("\n").map((line) => prefix + line),
  ...(noNewline ? ["\\ No newline at end of file"] : []),
]

const formatHunk = (diff: AutofixDiff): string[] => [
  `@@ -${diff.line},${linesIn(diff.before)} +${diff.afterLine ?? diff.line},${linesIn(diff.after)} @@ [${diff.code}]`,
  ...side(diff.before, "-", diff.beforeNoNewline),
  ...side(diff.after, "+", diff.afterNoNewline),
]

/** Format proposed or applied repairs as a unified diff. */
export const formatUnifiedAutofixDiff = (diffs: readonly AutofixDiff[]): string => {
  if (diffs.length === 0) return ""
  const byFile = new Map<string, AutofixDiff[]>()
  for (const diff of diffs) {
    const list = byFile.get(diff.file) ?? []
    list.push(diff)
    byFile.set(diff.file, list)
  }
  const sorted = [...byFile.entries()].sort(([a], [b]) => a.localeCompare(b))
  return sorted.flatMap(([file, items]) => [`--- a/${file}`, `+++ b/${file}`, ...items.sort((a, b) => a.line - b.line).flatMap(formatHunk)]).join("\n") + "\n"
}
