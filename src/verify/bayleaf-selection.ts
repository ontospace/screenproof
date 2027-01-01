import type { BayleafMemberOutcome } from "./bayleaf"

// CLI and N-API take one substring. Use a superset of the requested
// prefixes for solver selection and check each exact prefix on return.
// Dafny interprets a trailing dot as a *suffix* match.
export const solverSelection = (prefixes: readonly string[]): string | undefined => {
  let text = prefixes[0] ?? ""
  for (const item of prefixes) {
    let i = 0
    while (i < text.length && text[i] === item[i]) i++
    text = text.slice(0, i)
  }
  while (text.endsWith(".")) text = text.slice(0, -1)
  return text === "" ? undefined : text
}

export const filterMembersByPrefixes = (members: readonly BayleafMemberOutcome[], prefixes: readonly string[]): BayleafMemberOutcome[] =>
  prefixes.length === 0 ? [...members] : members.filter((m) => prefixes.some((p) => m.name.startsWith(p)))

export const coversMembers = (members: readonly BayleafMemberOutcome[], prefixes: readonly string[]): boolean =>
  prefixes.every((prefix) => prefix.length > 0 && members.some((m) => m.name.startsWith(prefix))) &&
  (prefixes.length === 0 || members.every((m) => prefixes.some((prefix) => m.name.startsWith(prefix))))
