export const isValidHttpUrl = (value: string): boolean => /^https?:\/\//.test(value)

export interface ParsedLocation {
  readonly file: string
  readonly line?: number
  readonly col?: number
  readonly entity?: string
}

const splitEntitySuffix = (raw: string): { readonly file: string; readonly entity?: string } => {
  const m = /^(.+):([^/\\:]+)$/.exec(raw)
  if (!m) return { file: raw }
  const prefix = m[1] ?? raw
  const suffix = m[2]
  if (/^[A-Za-z]$/.test(prefix) || suffix === undefined) return { file: raw }
  return { file: prefix, entity: suffix }
}

/** Parse `file`, `file:line`, `file:line:col`, or `file:entity` safely (handles Windows drive letters and URLs). */
export const parseFindingLocation = (raw: string): ParsedLocation => {
  if (isValidHttpUrl(raw)) return { file: raw }
  const m = /^(.*?):(\d+)(?::(\d+))?$/.exec(raw)
  if (!m) return splitEntitySuffix(raw)
  const filePart = splitEntitySuffix(m[1] ?? raw)
  const line = Number(m[2])
  const col = m[3] !== undefined ? Number(m[3]) : undefined
  return {
    file: filePart.file,
    ...(filePart.entity !== undefined ? { entity: filePart.entity } : {}),
    ...(Number.isInteger(line) && line >= 1 ? { line } : {}),
    ...(col !== undefined && Number.isInteger(col) && col >= 1 ? { col } : {}),
  }
}
