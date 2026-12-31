/**
 * Exception-aware resource typestate leak:
 * `createPreviewUrl` allocates an object URL and revokes it at the end of the
 * happy path, but an early return skips `URL.revokeObjectURL(url)` and leaks
 * browser memory on every empty-label preview.
 */
export function createPreviewUrl(blob: Blob, label: string): string {
  const url = URL.createObjectURL(blob)
  if (label.length === 0) {
    return ""
  }
  const copy = `${url}#${label}`
  URL.revokeObjectURL(url)
  return copy
}
