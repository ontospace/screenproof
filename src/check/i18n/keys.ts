import type { I18nCatalogGuard, I18nKeyTerm, I18nKeyUse, I18nLocaleCatalog } from "./types"

const MAX_MATCH_STEPS = 12_000

interface KeyContext {
  readonly use: I18nKeyUse
  readonly accepts: (key: string) => boolean
  readonly currentLocale: string
  readonly catalogs: Readonly<Record<string, I18nLocaleCatalog>>
  readonly lookupKeyLength: number
}

type Bindings = Map<string, string>
type KeyResult =
  | { readonly status: "covered" }
  | { readonly status: "unreachable" }
  | { readonly status: "missing"; readonly keys: readonly string[]; readonly inputs: Readonly<Record<string, string>> }
  | { readonly status: "inconclusive"; readonly reason: string }

const catalogPaths = (catalog: I18nLocaleCatalog): Set<string> => {
  const paths = new Set<string>()
  for (const key of Object.keys(catalog)) {
    paths.add(key)
    let separator = key.indexOf(".")
    while (separator >= 0) {
      paths.add(key.slice(0, separator))
      separator = key.indexOf(".", separator + 1)
    }
  }
  return paths
}

const visitTerm = (term: I18nKeyTerm, bindings: ReadonlyMap<string, string>): string | undefined => {
  let key = ""
  for (const fragment of term) {
    const part = typeof fragment === "string" ? fragment : bindings.get(fragment.input)
    if (part === undefined) return undefined
    key += part
  }
  return key
}

export const decideKeyCoverage = ({ use, accepts, currentLocale, catalogs, lookupKeyLength }: KeyContext): KeyResult => {
  if (use.keys.some(accepts)) return { status: "covered" }
  const terms = use.symbolicKeys ?? []
  const guards = use.guards ?? []
  const exclusions = new Map<string, Set<string>>()
  for (const term of [...terms, ...guards.map((guard) => guard.term)]) {
    for (const part of term) {
      if (typeof part === "string") continue
      const exclusionsForInput = exclusions.get(part.input) ?? new Set<string>()
      for (const excluded of part.excludes) exclusionsForInput.add(excluded)
      exclusions.set(part.input, exclusionsForInput)
    }
  }
  const models = new Map<I18nCatalogGuard, Set<string>>()
  let longest = lookupKeyLength
  for (const guard of guards) {
    const locale = guard.locale ?? currentLocale
    const catalog = Object.hasOwn(catalogs, locale) ? catalogs[locale] : undefined
    if (!catalog) return { status: "inconclusive", reason: `Catalog guard references unavailable locale "${locale}".` }
    const paths = catalogPaths(catalog)
    for (const key of paths) longest = Math.max(longest, key.length)
    models.set(guard, paths)
  }
  const fixed = new Map(Object.entries(use.inputs ?? {}))
  let steps = 0
  let interrupted = false

  // Concatenation can match a finite catalog key by splitting it at every
  // reachable UTF-16 boundary. Repeated variables share a single binding.
  const matches = (term: I18nKeyTerm, target: string, bindings: Bindings): Bindings[] => {
    const rows: Bindings[] = []
    const explore = (segment: number, offset: number, assignment: Bindings): void => {
      if (++steps > MAX_MATCH_STEPS || term.length > 256) {
        interrupted = true
        return
      }
      if (segment === term.length) {
        if (offset === target.length) rows.push(assignment)
        return
      }
      const fragment = term[segment]!
      const known = typeof fragment === "string" ? fragment : assignment.get(fragment.input)
      if (known !== undefined) {
        if (target.startsWith(known, offset)) explore(segment + 1, offset + known.length, assignment)
        return
      }
      if (typeof fragment === "string") return
      for (let end = offset; end <= target.length && !interrupted; end++) {
        const candidate = target.slice(offset, end)
        if (exclusions.get(fragment.input)?.has(candidate)) continue
        const next = new Map(assignment)
        next.set(fragment.input, candidate)
        explore(segment + 1, end, next)
      }
    }
    explore(0, 0, bindings)
    return rows
  }

  let assignments = [fixed]
  for (const [guard, paths] of models) {
    if (!guard.expected) continue
    const next: Bindings[] = []
    for (const candidate of assignments) {
      const known = visitTerm(guard.term, candidate)
      if (known !== undefined) {
        if (paths.has(known)) next.push(candidate)
        continue
      }
      for (const key of paths) {
        next.push(...matches(guard.term, key, candidate))
        if (interrupted) break
      }
      if (interrupted) break
    }
    if (interrupted) return { status: "inconclusive", reason: `Symbolic key matching exceeded ${MAX_MATCH_STEPS} steps or 256 concatenation segments.` }
    assignments = next
  }
  // Remaining variables occur only in negative membership constraints and
  // translation candidates. Choosing values longer than all catalog keys
  // satisfies every negative constraint that still contains a free variable.
  let reachable = false
  for (const assignment of assignments) {
    const inputs = new Map(assignment)
    for (const [variable, denied] of exclusions) {
      if (inputs.has(variable)) continue
      const length = [...denied].reduce((max, exclude) => Math.max(max, exclude.length), longest)
      inputs.set(variable, "x".repeat(length + 1))
    }
    if ([...models].some(([guard, paths]) => paths.has(visitTerm(guard.term, inputs)!) !== guard.expected)) continue
    reachable = true
    const keys = [...use.keys, ...terms.map((term) => visitTerm(term, inputs)!)]
    if (!keys.some(accepts)) return { status: "missing", keys, inputs: Object.fromEntries(inputs) }
  }
  return { status: reachable ? "covered" : "unreachable" }
}
