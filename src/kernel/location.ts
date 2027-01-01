const SEV_MAP: Readonly<Record<string, "error" | "warning" | "inconclusive">> = {
  warn: "warning",
  warning: "warning",
  info: "warning",
  inconclusive: "inconclusive",
}
export const mapSeverity = (sev: "error" | "warn" | "warning" | "info" | "inconclusive" | undefined): "error" | "warning" | "inconclusive" =>
  (sev !== undefined ? SEV_MAP[sev] : undefined) ?? "error"

export const shouldIncludeFile = (rel: string, onlyFiles: ReadonlySet<string> | undefined): boolean => onlyFiles === undefined || onlyFiles.has(rel)
export const stripLoc = (loc: string): string => loc.replace(/:\d+(?::\d+)?$/, "")
