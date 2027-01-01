import { resolveFileRuleSeverities, ruleSettingSeverity } from "./define"
import type { ScreenproofConfig, ScreenproofPlugin } from "./types"
import type { ReceiptFinding } from "../receipt"

import { parseFindingLocation } from "./finding-location"
export { isValidHttpUrl, parseFindingLocation, type ParsedLocation } from "./finding-location"

export const resolveFindingSeverities = (
  items: readonly ReceiptFinding[],
  config: ScreenproofConfig,
  plugins: readonly ScreenproofPlugin[],
  baseSeverities: ReadonlyMap<string, "off" | "warn" | "error">
): ReceiptFinding[] => {
  const out: ReceiptFinding[] = []
  const explicitBase = new Map<string, "off" | "warn" | "error">()
  for (const [id, entry] of Object.entries(config.rules ?? {})) explicitBase.set(id, ruleSettingSeverity(entry))
  const fileBaseCache = new Map<string, Map<string, "off" | "warn" | "error">>()
  const fileExplicitCache = new Map<string, Map<string, "off" | "warn" | "error">>()
  const getCached = (cache: Map<string, Map<string, "off" | "warn" | "error">>, filePath: string, base: ReadonlyMap<string, "off" | "warn" | "error">) => {
    let resolved = cache.get(filePath)
    if (resolved === undefined) {
      resolved = resolveFileRuleSeverities(config, filePath, base, plugins)
      cache.set(filePath, resolved)
    }
    return resolved
  }
  for (const f of items) {
    const filePath = parseFindingLocation(f.location).file
    const sev = getCached(fileBaseCache, filePath, baseSeverities).get(f.code)
    if (sev === "off") continue
    if (sev === "warn" && f.severity === "error") {
      out.push({ ...f, severity: "warning" })
      continue
    }
    if (getCached(fileExplicitCache, filePath, explicitBase).get(f.code) === "error" && f.severity === "warning") {
      out.push({ ...f, severity: "error" })
      continue
    }
    out.push(f)
  }
  return out
}
