/** One origin policy for the checker, SDK and guarded edits. An absent
 * policy differs from a deliberately empty (deny-all) allowlist. */
export const originPolicy = (options?: Readonly<Record<string, unknown>>): readonly string[] | undefined => {
  const raw = options?.allowedOrigins
  if (raw === undefined) return undefined
  if (
    !Array.isArray(raw) ||
    !raw.every((value: unknown): value is string => {
      if (typeof value !== "string" || !URL.canParse(value)) return false
      const url = new URL(value)
      return (url.protocol === "https:" || url.protocol === "http:") && url.origin === value
    })
  )
    throw new TypeError("core/postmessage-sandbox requires allowedOrigins to be an array of exact canonical HTTP(S) origins.")
  return [...new Set(raw)]
}
