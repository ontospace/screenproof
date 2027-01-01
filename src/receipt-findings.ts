import type { ReceiptFinding } from "./receipt"
import { isValidHttpUrl, parseFindingLocation } from "./kernel/finding-location"

// Cross-pass diagnostics can encode a column in either the location or
// column field. Object insertion order is immaterial. Retain every part of
// the evidence, including distinct replay tokens, models and query digests.
const identity = (finding: ReceiptFinding): string => {
  const { location, column, ...data } = finding
  const { file, line, entity, col } = parseFindingLocation(location)
  const path = isValidHttpUrl(file) ? file : file.replaceAll("\\", "/").replace(/^(?:\.\/)+/, "")
  return JSON.stringify(
    { ...data, file: path, line, entity, column: column ?? col, ...(col !== undefined && column !== undefined && col !== column ? { embeddedColumn: col } : {}) },
    (_, value: unknown) => {
      if (!value || typeof value !== "object" || Array.isArray(value)) return value
      return Object.fromEntries(Object.entries(value).sort(([a], [b]) => (a < b ? -1 : a > b ? 1 : 0)))
    }
  )
}

export const dedupeExactFindings = (items: readonly ReceiptFinding[]): ReceiptFinding[] => {
  const seen = new Set<string>()
  return items.filter((item) => {
    const key = identity(item)
    if (seen.has(key)) return false
    seen.add(key)
    return true
  })
}
