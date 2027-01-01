import { seq, set, term, textTerm } from "./model"

export interface Csp {
  readonly enforce: boolean
  readonly script: boolean
  readonly trustedNames: ReadonlySet<string> | undefined
  readonly wildcard: boolean
  readonly duplicates: boolean
  readonly denyEval: boolean
  readonly trustedEval: boolean
  readonly sandbox: readonly string[] | undefined
  readonly serialized: string
}

const asciiWhitespace = new Set([" ", "\t", "\r", "\n", "\f"])
const asciiName = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789-"
const policyCharacters = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789-#=_/@.%"

export const words = (text: string): string[] => {
  const tokens: string[] = []
  let start = -1
  for (let index = 0; index <= text.length; index += 1) {
    if (index === text.length || asciiWhitespace.has(text[index]!)) {
      if (start >= 0) tokens.push(text.slice(start, index))
      start = -1
    } else if (start < 0) start = index
  }
  return tokens
}

export const validPolicyName = (name: string): boolean => name !== "" && [...name].every((char) => policyCharacters.includes(char))

const directives = (serialized: string): ReadonlyMap<string, readonly string[]> => {
  const parsed = new Map<string, readonly string[]>()
  for (const part of serialized.split(";")) {
    const [raw, ...values] = words(part)
    if (raw === undefined || ![...raw].every((char) => asciiName.includes(char))) continue
    const name = raw.toLowerCase()
    if (!parsed.has(name)) parsed.set(name, values)
  }
  return parsed
}

export const parseCsp = (headers: readonly string[], enforce: boolean, meta = false): Csp[] =>
  headers
    .flatMap((header) => header.split(","))
    .map((serialized) => {
      const parsed = directives(serialized)
      const trusted = parsed.get("trusted-types")
      const sources = parsed.get("script-src") ?? parsed.get("default-src")
      return {
        enforce,
        script: parsed.get("require-trusted-types-for")?.includes("'script'") ?? false,
        trustedNames: trusted === undefined ? undefined : new Set(trusted.filter(validPolicyName)),
        wildcard: trusted?.includes("*") ?? false,
        duplicates: trusted?.includes("'allow-duplicates'") ?? false,
        denyEval: sources !== undefined && !sources.some((token) => token.toLowerCase() === "'unsafe-eval'"),
        trustedEval: sources?.some((token) => token.toLowerCase() === "'trusted-types-eval'") ?? false,
        sandbox: !meta && enforce ? parsed.get("sandbox") : undefined,
        serialized,
      }
    })

export const cspTerm = (policies: readonly Csp[]): string =>
  seq(
    policies.map((policy) =>
      term(
        "CspPolicy",
        policy.enforce,
        policy.script,
        policy.trustedNames !== undefined,
        set([...(policy.trustedNames ?? [])].map(textTerm)),
        policy.wildcard,
        policy.duplicates,
        policy.denyEval,
        policy.trustedEval
      )
    )
  )

export type PolicyContainer = { readonly kind: "response"; readonly policies: readonly Csp[] } | { readonly kind: "srcdoc" | "initiator"; readonly inherited: PolicyContainer }

export const policyList = (container: PolicyContainer): readonly Csp[] => (container.kind === "response" ? container.policies : policyList(container.inherited))

export const containerTerm = (container: PolicyContainer): string => {
  if (container.kind === "response") return term("EffectiveCsp", "ResponseDocument", "[]", "[]", cspTerm(container.policies))
  const inherited = containerTerm(container.inherited)
  return container.kind === "srcdoc" ? term("EffectiveCsp", "ParentDocument", inherited, "[]", "[]") : term("EffectiveCsp", "NavigationInitiator", "[]", inherited, "[]")
}
