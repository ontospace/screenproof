// Decide environment formulas with an injected solver, and read the witness.
import { readSmtModel, smtBoolean, smtReal } from "../../verify/smt-output"
import type { Environment } from "./environment"

/** The part of a Z3 runner that the checkers need. A host without a solver supplies none. */
export type CssSolver = (script: string) => Promise<{ readonly status: string; readonly model?: string | undefined; readonly reason?: string | undefined }>

export type Decision = { readonly status: "sat"; readonly witness: string } | { readonly status: "unsat" } | { readonly status: "unknown"; readonly reason: string }

export interface CssFinding {
  readonly file: string
  readonly line: number
  readonly subject: string
  readonly severity: "error" | "warning" | "inconclusive"
  readonly message: string
  readonly witness?: string
}

export interface CssVerdicts {
  readonly findings: readonly CssFinding[]
  /** The number of decided obligations without a violation, for each file. */
  readonly passed: ReadonlyMap<string, number>
}

/** Collect the verdicts of one rule. */
export class Verdicts implements CssVerdicts {
  readonly findings: CssFinding[] = []
  readonly passed = new Map<string, number>()
  pass(file: string): void {
    this.passed.set(file, (this.passed.get(file) ?? 0) + 1)
  }
  report(finding: CssFinding): void {
    this.findings.push(finding)
  }
}

export const decide = async (solve: CssSolver | undefined, environment: Environment, goals: readonly string[]): Promise<Decision> => {
  if (solve === undefined) return { status: "unknown", reason: "Z3 is not available in this host" }
  const result = await solve(environment.script(goals))
  if (result.status === "unsat") return { status: "unsat" }
  if (result.status !== "sat") return { status: "unknown", reason: `Z3 returned ${result.status}${result.reason === undefined ? "" : `: ${result.reason}`}` }
  const model = readSmtModel(result.model)
  const read = (name: string): number | boolean | undefined => {
    const value = model?.get(name)?.value
    return smtBoolean(value) ?? smtReal(value)
  }
  return { status: "sat", witness: environment.describe(read) }
}

/** Name the constructs that keep a satisfiable formula from being conclusive. */
export const unsupportedText = (environment: Environment): string | undefined => (environment.unsupported.size === 0 ? undefined : [...environment.unsupported].join(", "))
