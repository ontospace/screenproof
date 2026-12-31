// lemmascript-exempt(io-adapter): P24a decidable FST/DFA output-character-set safety checker and scoped idempotence checker for normalizers/allowlist-strippers.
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
  /** Whether rule matching is case-insensitive. */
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
}

/** Apply a deterministic leftmost-longest rewrite FST to an input string. */
export const applyTransducer = (spec: SanitizerSpec, input: string): string => {
  const sortedRules = [...spec.rules].sort((a, b) => b.from.length - a.from.length)
  const hay = spec.caseInsensitive === true ? input.toLowerCase() : input
  let out = ""
  let i = 0
  while (i < input.length) {
    let matched: RewriteRule | undefined
    for (const rule of sortedRules) {
      if (rule.from.length === 0) continue
      const needle = spec.caseInsensitive === true ? rule.from.toLowerCase() : rule.from
      if (hay.startsWith(needle, i)) {
        matched = rule
        break
      }
    }
    if (matched !== undefined) {
      out += matched.to
      i += matched.from.length
    } else {
      out += input[i] ?? ""
      i += 1
    }
  }
  return out
}

const isCoveredByRule = (spec: SanitizerSpec, ch: string): boolean => {
  const key = spec.caseInsensitive === true ? ch.toLowerCase() : ch
  for (const r of spec.rules) {
    const fromKey = spec.caseInsensitive === true ? r.from.toLowerCase() : r.from
    if (fromKey === key) return true
  }
  return false
}

const checkOutputForForbidden = (spec: SanitizerSpec, witness: string, output: string, findings: SanitizerFinding[]): void => {
  const forbiddenChars = spec.forbiddenOutputChars ?? []
  for (const ch of forbiddenChars) {
    if (output.includes(ch)) {
      findings.push({
        code: "forbidden-output-char",
        severity: "error",
        message: `Sanitizer "${spec.name}" can emit forbidden character ${JSON.stringify(ch)}.`,
        witness,
        output,
      })
    }
  }

  const forbiddenSubs = spec.forbiddenSubstrings ?? []
  for (const sub of forbiddenSubs) {
    if (sub.length === 0) continue
    const cmpOut = spec.caseInsensitive === true ? output.toLowerCase() : output
    const cmpSub = spec.caseInsensitive === true ? sub.toLowerCase() : sub
    if (cmpOut.includes(cmpSub)) {
      findings.push({
        code: "forbidden-output-substring",
        severity: "error",
        message: `Sanitizer "${spec.name}" can emit forbidden substring ${JSON.stringify(sub)}.`,
        witness,
        output,
      })
    }
  }

  const patterns = spec.forbiddenPatterns ?? []
  for (const pat of patterns) {
    const flags = pat.flags.replace(/g/g, "")
    const re = new RegExp(pat.source, flags)
    if (re.test(output)) {
      findings.push({
        code: "forbidden-output-pattern",
        severity: "error",
        message: `Sanitizer "${spec.name}" output matches forbidden pattern /${pat.source}/${flags}.`,
        witness,
        output,
      })
    }
  }

  if (spec.allowedOutputChars !== undefined) {
    const allowed = new Set(spec.allowedOutputChars)
    for (const ch of output) {
      if (!allowed.has(ch)) {
        findings.push({
          code: "disallowed-output-char",
          severity: "error",
          message: `Sanitizer "${spec.name}" emits character ${JSON.stringify(ch)} outside declared allowlist.`,
          witness,
          output,
        })
        break
      }
    }
  }
}

const buildBoundaryProbes = (spec: SanitizerSpec): string[] => {
  const probes: string[] = []
  for (const r of spec.rules) {
    probes.push(r.from)
    if (r.to.length > 0) probes.push(r.to)
    // Nesting probe catches classic single-pass strippers: "<scr<script>ipt>" -> "<script>"
    if (r.from.length >= 2) {
      const mid = Math.floor(r.from.length / 2)
      probes.push(`${r.from.slice(0, mid)}${r.from}${r.from.slice(mid)}`)
    }
  }
  // Pairwise rule boundary probes
  const limit = Math.min(spec.rules.length, 24)
  for (let i = 0; i < limit; i += 1) {
    const a = spec.rules[i]
    if (a === undefined) continue
    for (let j = 0; j < limit; j += 1) {
      const b = spec.rules[j]
      if (b === undefined) continue
      probes.push(`${a.from}${b.from}`)
    }
  }
  // Substring probes
  for (const sub of spec.forbiddenSubstrings ?? []) {
    probes.push(sub)
  }
  // Single-char pass-through probes for every forbidden char
  for (const ch of spec.forbiddenOutputChars ?? []) {
    probes.push(ch)
  }
  // User-supplied probes
  for (const inp of spec.testInputs ?? []) {
    probes.push(inp)
  }
  return probes
}

/**
 * Verify P24a output-character-set safety `∀x. ¬contains(T(x), forbidden)` for custom
 * HTML/JS/URL escapers and normalizers.
 *
 * Importantly, `kind: "escaper"` does NOT require idempotence (so valid escapers like
 * `escapeHtml("&") === "&amp;"` pass even though `escapeHtml("&amp;") === "&amp;amp;"`).
 * Idempotence `T(T(x)) == T(x)` is checked strictly for `"normalizer"` and `"allowlist-stripper"`.
 */
export const verifySanitizer = (spec: SanitizerSpec): SanitizerReport => {
  const findings: SanitizerFinding[] = []
  const seenKey = new Set<string>()
  const pushUnique = (f: SanitizerFinding): void => {
    const k = `${f.code}|${f.message}|${f.witness}`
    if (seenKey.has(k)) return
    seenKey.add(k)
    findings.push(f)
  }

  // 1. Symbolic single-char pass-through completeness check for forbiddenOutputChars
  for (const ch of spec.forbiddenOutputChars ?? []) {
    if (!isCoveredByRule(spec, ch)) {
      const out = applyTransducer(spec, ch)
      if (out.includes(ch)) {
        pushUnique({
          code: "forbidden-output-char",
          severity: "error",
          message: `Sanitizer "${spec.name}" passes through forbidden character ${JSON.stringify(ch)} unescaped.`,
          witness: ch,
          output: out,
        })
      }
    }
  }

  // 1b. Symbolic ASCII (including control chars) and representative non-ASCII completeness check for allowedOutputChars
  if (spec.allowedOutputChars !== undefined) {
    const allowed = new Set(spec.allowedOutputChars)
    const candidates: string[] = []
    for (let code = 0; code <= 127; code += 1) candidates.push(String.fromCharCode(code))
    candidates.push("\u0080", "\u00e9", "\u202e")
    for (const ch of candidates) {
      if (allowed.has(ch)) continue
      const out = applyTransducer(spec, ch)
      for (const outCh of out) {
        if (!allowed.has(outCh)) {
          pushUnique({
            code: "disallowed-output-char",
            severity: "error",
            message: isCoveredByRule(spec, ch)
              ? `Sanitizer "${spec.name}" rewrites disallowed character ${JSON.stringify(ch)} to output containing disallowed character ${JSON.stringify(outCh)}.`
              : `Sanitizer "${spec.name}" passes through disallowed character ${JSON.stringify(ch)} outside declared allowlist.`,
            witness: ch,
            output: out,
          })
          break
        }
      }
    }
  }

  // 2. Symbolic rewrite-target output check (∀rule r. check(r.to))
  for (const r of spec.rules) {
    const localFindings: SanitizerFinding[] = []
    checkOutputForForbidden(spec, r.from, r.to, localFindings)
    for (const f of localFindings) pushUnique(f)
  }

  // 3. Cross-boundary and nesting probes (catches single-pass re-assembly bugs)
  const probes = buildBoundaryProbes(spec)
  for (const probe of probes) {
    const out = applyTransducer(spec, probe)
    const localFindings: SanitizerFinding[] = []
    checkOutputForForbidden(spec, probe, out, localFindings)
    for (const f of localFindings) pushUnique(f)
  }

  // 4. Multi-char substring pass-through check across rule fragments
  for (const sub of spec.forbiddenSubstrings ?? []) {
    if (sub.length >= 2) {
      const out = applyTransducer(spec, sub)
      const cmpOut = spec.caseInsensitive === true ? out.toLowerCase() : out
      const cmpSub = spec.caseInsensitive === true ? sub.toLowerCase() : sub
      if (cmpOut.includes(cmpSub)) {
        pushUnique({
          code: "forbidden-output-substring",
          severity: "error",
          message: `Sanitizer "${spec.name}" fails to neutralize forbidden substring ${JSON.stringify(sub)}.`,
          witness: sub,
          output: out,
        })
      }
    }
  }

  // 5. Idempotence check strictly restricted to normalizers & allowlist-strippers
  let idempotence: IdempotenceCheck
  if (spec.kind === "escaper") {
    idempotence = {
      checked: false,
      ok: true,
      skippedReason: "escapers are not required to be idempotent (e.g. escapeHtml('&') === '&amp;')",
    }
  } else {
    let failedWitness: { witness: string; first: string; second: string } | undefined
    for (const probe of probes) {
      const once = applyTransducer(spec, probe)
      const twice = applyTransducer(spec, once)
      if (once !== twice) {
        failedWitness = { witness: probe, first: once, second: twice }
        break
      }
    }
    if (failedWitness !== undefined) {
      idempotence = {
        checked: true,
        ok: false,
        witness: failedWitness.witness,
        firstOutput: failedWitness.first,
        secondOutput: failedWitness.second,
      }
      pushUnique({
        code: "non-idempotent-normalizer",
        severity: "error",
        message: `${spec.kind} "${spec.name}" is not idempotent: T(T(x)) !== T(x).`,
        witness: failedWitness.witness,
        output: failedWitness.first,
        secondOutput: failedWitness.second,
      })
    } else {
      idempotence = { checked: true, ok: true }
    }
  }

  return {
    ok: findings.length === 0,
    proofLevel: "property-checked",
    name: spec.name,
    kind: spec.kind,
    findings,
    idempotence,
  }
}
