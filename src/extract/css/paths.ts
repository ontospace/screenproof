const extensionOf = (path: string): string => path.slice(path.lastIndexOf(".") + 1).toLowerCase()

/** SCSS and indented Sass files, which sass-embedded compiles. */
export const isSassPath = (path: string): boolean => ["scss", "sass"].includes(extensionOf(path))

/** Files that supply CSS to the stylesheet checks. */
export const isStylePath = (path: string): boolean => extensionOf(path) === "css" || isSassPath(path)

/** Any stylesheet import. Less and Stylus have no front end, so their import is a gap in the model. */
export const isStyleImport = (path: string): boolean => isStylePath(path) || ["less", "styl", "stylus"].includes(extensionOf(path))

/** Components whose style blocks supply CSS. */
export const isStyledComponent = (path: string): boolean => ["vue", "svelte"].includes(extensionOf(path))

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
