/** Resolve a local, origin-relative stylesheet URL within the snapshot. */
export const resolveCssPath = (owner: string, ref: string): string | undefined => {
  if (!ref || /[?#\\]/.test(ref) || ref.startsWith("//") || /^[A-Za-z][\w+.-]*:/.test(ref)) return undefined
  try {
    const decoded = decodeURIComponent(ref)
    if (decoded.includes("\\") || decoded.includes(String.fromCharCode(0))) return undefined
    const parts = ref.startsWith("/") ? [] : owner.split("/").slice(0, -1)
    for (const part of decoded.split("/")) {
      if (part === "" || part === ".") continue
      if (part === "..") {
        if (parts.length === 0) return undefined
        parts.pop()
      } else parts.push(part)
    }
    return parts.join("/")
  } catch {
    return undefined
  }
}
