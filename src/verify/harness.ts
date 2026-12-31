// lemmascript-exempt(io-adapter): Prototype module kept or replaced in Waves 2-5.
import { existsSync, readFileSync } from "node:fs"
import { dirname, join } from "node:path"
import type { UiMachineModule } from "../machine"
import { fuzzUiMachine, type MessageGenerator } from "../testing/property"

/** Result of inspecting a flat-export UI machine module for LemmaScript compatibility. */
export interface SubsetCheckResult {
  readonly compatible: boolean
  readonly unsupported: readonly { readonly construct: string; readonly line: number; readonly hint: string }[]
}

/** Synthesized LemmaScript preservation harness ready for `lsc gen` -> Bayleaf verification. */
export interface SynthesizedHarness {
  readonly fileName: string
  readonly source: string
  readonly hasCompanionProof: boolean
}

/** Result of running invariant mutation / tautology strength checks. */
export interface InvariantStrengthReport {
  readonly strong: boolean
  readonly reason: string
  readonly isTautology: boolean
  readonly mutantsKilled: number
  readonly mutantsTotal: number
}

const UNSUPPORTED_RULES: readonly { readonly construct: string; readonly re: RegExp; readonly hint: string }[] = [
  { construct: "Map", re: /\bnew\s+Map\b/, hint: "Use sorted key/value arrays inside verified state." },
  { construct: "Set", re: /\bnew\s+Set\b/, hint: "Use deduplicated arrays inside verified state." },
  { construct: "try/catch", re: /\b(?:try|catch)\s*[({]/, hint: "Return discriminated error states instead of throwing." },
  { construct: "Math.random", re: /\bMath\.random\s*\(/, hint: "Pass random seeds explicitly inside Message values." },
  { construct: "Date.now", re: /\bDate\.now\s*\(/, hint: "Pass timestamps explicitly inside Message values." },
  { construct: "RegExp", re: /\bnew\s+RegExp\b/, hint: "Use explicit string prefix/suffix/includes checks." },
  { construct: "Proxy", re: /\bnew\s+Proxy\b/, hint: "Use plain typed objects." },
  { construct: "Reflect", re: /\bReflect\./, hint: "Access declared typed properties directly." },
]

/** Return true when a source file matches the flat named-export UI machine convention. */
export const isUiMachineSource = (source: string): boolean => {
  const hasInit = /\bexport\s+(?:const|function)\s+init\b/.test(source)
  const hasUpdate = /\bexport\s+(?:const|function)\s+update\b/.test(source)
  const hasInvariant = /\bexport\s+(?:const|function)\s+invariant\b/.test(source)
  return hasInit && hasUpdate && hasInvariant
}

/** Scan a TypeScript source file for constructs outside the LemmaScript verifiable subset. */
export const checkLemmaScriptSubset = (source: string): SubsetCheckResult => {
  const unsupported: { construct: string; line: number; hint: string }[] = []
  const lines = source.split("\n")
  for (let i = 0; i < lines.length; i++) {
    const line = lines[i]!
    const trimmed = line.trim()
    if (trimmed.startsWith("//") || trimmed.startsWith("*")) continue
    for (const rule of UNSUPPORTED_RULES) {
      if (rule.re.test(line)) {
        unsupported.push({ construct: rule.construct, line: i + 1, hint: rule.hint })
      }
    }
  }
  return { compatible: unsupported.length === 0, unsupported }
}

/** Synthesize a temporary LemmaScript preservation-harness file wrapping a flat-export UI machine module. */
export const synthesizePreservationHarness = (modulePath: string): SynthesizedHarness => {
  const base = modulePath.replace(/\.ts$/, "")
  const companionPath = `${base}.proof.ts`
  const hasCompanionProof = existsSync(companionPath)
  const stem = base.split(/[\\/]/).pop() ?? "machine"
  const proofImport = hasCompanionProof ? `import "./${stem}.proof"\n` : ""
  const source = [
    `// Synthesized by @ontoapp/screenproof. Do not edit.`,
    `import { init, update, invariant } from "./${stem}"`,
    proofImport.trimEnd(),
    ``,
    `export const verifyInit = () => {`,
    `  //@ ensures invariant(\\result)`,
    `  return init()`,
    `}`,
    ``,
    `export const verifyStep = (state: ReturnType<typeof init>, msg: Parameters<typeof update>[1]) => {`,
    `  //@ requires invariant(state)`,
    `  //@ ensures invariant(\\result.state)`,
    `  return update(state, msg)`,
    `}`,
    ``,
  ]
    .filter((line, idx, arr) => !(line === "" && arr[idx - 1] === ""))
    .join("\n")
  return {
    fileName: join(dirname(modulePath), `.${stem}.screenproof-harness.ts`),
    source,
    hasCompanionProof,
  }
}

/** Check whether an invariant source body is trivially tautological (`return true`). */
export const isTautologicalInvariantSource = (source: string): boolean => {
  const compact = source.replaceAll(/\s+/g, " ")
  if (/export\s+const\s+invariant\s*=\s*\([^)]*\)\s*(?::\s*boolean\s*)?=>\s*(?:\{\s*return\s+true\s*;?\s*\}|true\b)/.test(compact)) return true
  if (/export\s+function\s+invariant\s*\([^)]*\)\s*(?::\s*boolean\s*)?\{\s*return\s+true\s*;?\s*\}/.test(compact)) return true
  return false
}

/**
 * Measure invariant strength by checking for trivial tautologies and testing whether
 * mutated transitions get caught by `invariant`.
 */
export const checkInvariantStrength = <S, M, E = never>(
  mod: UiMachineModule<S, M, E>,
  generators: readonly MessageGenerator<M>[],
  mutants: readonly UiMachineModule<S, M, E>[],
  source?: string
): InvariantStrengthReport => {
  if (source !== undefined && isTautologicalInvariantSource(source)) {
    return {
      strong: false,
      isTautology: true,
      mutantsKilled: 0,
      mutantsTotal: mutants.length,
      reason: "Invariant trivially returns true.",
    }
  }
  if (!mod.invariant) {
    return {
      strong: false,
      isTautology: false,
      mutantsKilled: 0,
      mutantsTotal: mutants.length,
      reason: "Module does not export an invariant function.",
    }
  }
  if (mutants.length === 0) {
    return {
      strong: true,
      isTautology: false,
      mutantsKilled: 0,
      mutantsTotal: 0,
      reason: "No mutants supplied; invariant is non-tautological.",
    }
  }
  let killed = 0
  for (const mutant of mutants) {
    const res = fuzzUiMachine({ ...mutant, invariant: mod.invariant }, generators, { runs: 100, maxSteps: 20, seed: 42 })
    if (!res.ok) killed += 1
  }
  return {
    strong: killed > 0,
    isTautology: false,
    mutantsKilled: killed,
    mutantsTotal: mutants.length,
    reason: killed > 0 ? `Invariant rejected ${killed}/${mutants.length} mutant(s).` : `Invariant failed to reject any of ${mutants.length} mutant(s).`,
  }
}

/** Read companion `*.proof.ts` file contents if present. */
export const readCompanionProof = (modulePath: string): string | undefined => {
  const path = modulePath.replace(/\.ts$/, ".proof.ts")
  return existsSync(path) ? readFileSync(path, "utf8") : undefined
}
