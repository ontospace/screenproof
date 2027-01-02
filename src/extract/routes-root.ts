/** Keep the first route-directory boundary. Later "app" and "pages" words
 * belong to the URL. An explicit src/app or src/pages anchors the project
 * even if the name of the enclosing package happens to be "app". */
export const routeFile = (path: string) => {
  const file = path.replaceAll("\\", "/").replace(/^\.\//, "")
  const split = file.split("/")
  const tree = (name: string): boolean => name === "app" || name === "pages"
  const src = split.findIndex((part, i) => part === "src" && tree(split[i + 1] ?? ""))
  const index = src < 0 ? split.findIndex(tree) : src + 1
  if (index < 0 || index === split.length - 1 || !/\.(?:tsx?|jsx?|mdx)$/.test(file) || file.endsWith(".d.ts")) return undefined
  const root = split.slice(0, index + 1).join("/")
  const stem = split
    .slice(index + 1)
    .join("/")
    .replace(/\.[^.]+$/, "")
  const kind = split[index] === "app" ? "app" : "pages"
  return { root, stem, kind } as const
}

export const routeProject = (directory: string): string =>
  directory
    .split("/")
    .slice(0, -1)
    .join("/")
    .replace(/(?:^|\/)src$/, "") || "."
