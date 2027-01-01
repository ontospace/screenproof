import { alphabetPartition, canonical } from "./alphabet"
import { Derivatives, LanguageLimit, type Language } from "./language"
import { compilePattern } from "./patterns"
import { idempotenceWitness, outputWitness, matches, type Search } from "./product"
import { compileRewrite } from "./transducer"
// P24a decidable FST/DFA output-character-set safety checker and scoped idempotence checker for normalizers/allowlist-strippers.
import type { ProofLevel } from "../../receipt"

export type SanitizerKind = "escaper" | "normalizer" | "allowlist-stripper"

export interface RewriteRule {
  readonly from: string
  readonly to: string
}

export interface SanitizerSpec {
  readonly name: string
  readonly kind: SanitizerKind
  readonly rules: readonly RewriteRule[]
  /** Characters that must never appear in any reachable output `T(x)`. */
  readonly forbiddenOutputChars?: readonly string[]
  /** Substrings that must never appear in any reachable output `T(x)`. */
  readonly forbiddenSubstrings?: readonly string[]
  /** Optional allowlist of safe output characters (if set, non-listed chars are forbidden). */
  readonly allowedOutputChars?: readonly string[]
  /**
   * Optional regexes describing forbidden output sequences (e.g. raw `&` not starting
   * an HTML entity: `/&(?!(?:amp|lt|gt|quot|#39|#x27);)/`).
   */
  readonly forbiddenPatterns?: readonly RegExp[]
  /** Optional sample domain strings to test against the transducer in addition to symbolic rule analysis. */
  readonly testInputs?: readonly string[]
  /** Use ECMAScript non-Unicode ignoreCase canonicalization at UTF-16 offsets. */
  readonly caseInsensitive?: boolean
}

export interface SanitizerFinding {
  readonly code: "forbidden-output-char" | "forbidden-output-substring" | "forbidden-output-pattern" | "disallowed-output-char" | "non-idempotent-normalizer"
  readonly severity: "error"
  readonly message: string
  readonly witness: string
  readonly output: string
  readonly secondOutput?: string
}

export interface IdempotenceCheck {
  readonly checked: boolean
  readonly ok: boolean
  readonly skippedReason?: string
  readonly witness?: string
  readonly firstOutput?: string
  readonly secondOutput?: string
}

export interface SanitizerReport {
  readonly ok: boolean
  readonly proofLevel: ProofLevel
  readonly name: string
  readonly kind: SanitizerKind
  readonly findings: readonly SanitizerFinding[]
  readonly idempotence: IdempotenceCheck
  readonly checkedCount: number
  readonly exploredStates: number
  readonly transitions: number
  readonly alphabetClasses: number
  readonly inconclusive: boolean
  readonly reason?: string
}

/** Execute the deterministic leftmost-longest transducer. */
export const applyTransducer = (spec: SanitizerSpec, input: string): string => compileRewrite(spec).finish(input)

type Target = {
  readonly code: SanitizerFinding["code"]
  readonly description: string
  readonly language: Language
  readonly unicode: boolean
}

/** Decide output-language inclusion and normalization over all finite strings.
 * Test inputs give additional concrete traces. They cannot certify a claim. */
export const verifySanitizer = (spec: SanitizerSpec): SanitizerReport => {
  const d = new Derivatives()
  const partition = alphabetPartition(!!spec.caseInsensitive)
  for (const rule of spec.rules) {
    partition.literal(rule.from)
    partition.literal(rule.to)
  }
  const targets: Target[] = []
  const findings: SanitizerFinding[] = []
  const errors = new Set<string>()
  const machine = compileRewrite(spec)
  const attempt = <T>(f: () => T): T | undefined => {
    try {
      return f()
    } catch (e) {
      if (!(e instanceof LanguageLimit || e instanceof RangeError || e instanceof SyntaxError)) throw e
      errors.add(e.message)
      return undefined
    }
  }
  const literal = (word: string, fold: boolean) => {
    partition.literal(word)
    const letters = word
      .split("")
      .map((c) => (fold ? d.letter("fold/" + canonical(c), (symbol) => canonical(symbol) === canonical(c)) : d.letter("literal/" + c, (symbol) => symbol === c)))
    return d.concat(d.all, ...letters, d.all)
  }
  for (const ch of new Set(spec.forbiddenOutputChars ?? [])) {
    if (ch.length)
      attempt(() =>
        targets.push({ code: "forbidden-output-char", unicode: false, description: "contains forbidden character " + JSON.stringify(ch), language: literal(ch, false) })
      )
  }
  for (const word of new Set(spec.forbiddenSubstrings ?? [])) {
    if (word.length)
      attempt(() =>
        targets.push({
          code: "forbidden-output-substring",
          unicode: false,
          description: "contains forbidden substring " + JSON.stringify(word),
          language: literal(word, !!spec.caseInsensitive),
        })
      )
  }
  if (spec.allowedOutputChars) {
    const allowed = new Set(spec.allowedOutputChars)
    for (const word of allowed) partition.literal(word)
    targets.push({
      code: "disallowed-output-char",
      unicode: true,
      description: "emits a character outside the declared alphabet",
      language: d.concat(
        d.all,
        d.letter("excluded", (symbol) => !allowed.has(symbol)),
        d.all
      ),
    })
  }
  for (const pattern of spec.forbiddenPatterns ?? []) {
    const language = attempt(() => compilePattern(pattern, d, partition))
    if (language) targets.push({ code: "forbidden-output-pattern", description: "matches " + pattern.toString(), language, unicode: pattern.unicode })
  }
  const alphabet = attempt(() => partition.representatives()) ?? []
  const search: Search = { machine, alphabet, checked: 0, explored: 0, edges: 0 }
  if (!targets.length && spec.kind === "escaper" && !errors.size) errors.add("No output property was specified for this escaper.")
  for (const target of targets) {
    attempt(() => {
      const accepts = (input: string) => matches(d, target.language, target.unicode, machine.finish(input))
      const witness = spec.testInputs?.find(accepts) ?? (alphabet.length ? outputWitness(search, d, target.language, target.unicode) : undefined)
      if (witness === undefined) return
      if (!accepts(witness)) throw new LanguageLimit("The output witness did not replay.")
      findings.push({ code: target.code, severity: "error", message: `Transducer "${spec.name}" ${target.description}.`, witness, output: machine.finish(witness) })
    })
  }
  let idempotence: IdempotenceCheck
  if (spec.kind === "escaper") idempotence = { checked: false, ok: true, skippedReason: "An escaper has no idempotence obligation." }
  else {
    const result = attempt(() => {
      if (!alphabet.length) throw new LanguageLimit("Cannot complete the self-composition alphabet.")
      const witness = spec.testInputs?.find((x) => machine.finish(machine.finish(x)) !== machine.finish(x)) ?? idempotenceWitness(search)
      if (witness === undefined) return { checked: true, ok: true }
      const firstOutput = machine.finish(witness)
      const secondOutput = machine.finish(firstOutput)
      if (firstOutput === secondOutput) throw new LanguageLimit("The self-composition witness did not replay.")
      findings.push({
        code: "non-idempotent-normalizer",
        severity: "error",
        message: `Transducer "${spec.name}" changes a second time.`,
        witness,
        output: firstOutput,
        secondOutput,
      })
      return { checked: true, ok: false, witness, firstOutput, secondOutput }
    })
    idempotence = result ?? { checked: false, ok: false, skippedReason: [...errors].join(". ") }
  }
  const inconclusive = errors.size > 0
  return {
    name: spec.name,
    kind: spec.kind,
    ok: !findings.length && !inconclusive,
    inconclusive,
    ...(inconclusive ? { reason: [...errors].join(". ") } : {}),
    checkedCount: search.checked + findings.length,
    exploredStates: search.explored,
    transitions: search.edges,
    alphabetClasses: alphabet.length,
    proofLevel: inconclusive && !findings.length ? "unverified" : "model-checked",
    findings,
    idempotence,
  }
}
