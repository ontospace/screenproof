import { asConstant, collectTerms, domainConditions, encode, encodeSort, evaluate, type Scalar, type Term, type Variable } from "../hydration/terms"
import { runZ3Smt2 } from "../smt"
import { readSmtModel, smtBoolean, smtFloat64, smtInteger, smtString, type SmtNode } from "../smt-output"
import { hasJavascriptScheme, javascriptSchemeRegex, SMT_UTF16 } from "./languages"
import type { AuditLevel } from "./types"

export interface DecisionOptions {
  readonly signal?: AbortSignal
  readonly skipSmt?: boolean
  readonly timeoutMs?: number
  readonly z3Path?: string
}

export type Decision =
  | { readonly status: "sat"; readonly level: Exclude<AuditLevel, "unverified">; readonly assignment: ReadonlyMap<string, Scalar>; readonly query?: string }
  | { readonly status: "unsat"; readonly level: Exclude<AuditLevel, "unverified">; readonly query?: string }
  | { readonly status: "unknown"; readonly reason: string; readonly query?: string }

const MILLIS = 2_000
const FINITE_LIMIT = 4_096

const decodeValue = (variable: Variable, value: SmtNode | undefined): Scalar | undefined => {
  switch (variable.sort) {
    case "Bool":
      return smtBoolean(value)
    case "String":
      return smtString(value)
    case "Float64":
      return smtFloat64(value)
    case "Int":
      return smtInteger(value)
  }
}

const readModel = (source: string | undefined, variables: readonly Variable[]): Map<string, Scalar> | undefined => {
  const model = readSmtModel(source)
  if (model === undefined) return undefined
  const values = new Map<string, Scalar>()
  for (const variable of variables) {
    const value = decodeValue(variable, model.get(variable.id)?.value)
    if (value === undefined) return undefined
    values.set(variable.id, value)
  }
  return values
}

const finiteDomain = (variable: Variable): readonly Scalar[] | undefined => variable.domain ?? (variable.sort === "Bool" ? [false, true] : undefined)

const finiteSearch = (variables: readonly Variable[], replay: (input: ReadonlyMap<string, Scalar>) => boolean): Decision | undefined => {
  const domains = variables.map(finiteDomain)
  if (domains.some((domain) => domain === undefined) || domains.reduce((n, domain) => n * (domain?.length ?? 0), 1) > FINITE_LIMIT) return undefined
  const assignment = new Map<string, Scalar>()
  const visit = (i: number): boolean => {
    const variable = variables[i]
    if (!variable) return replay(assignment)
    for (const value of domains[i] ?? []) {
      assignment.set(variable.id, value)
      if (visit(i + 1)) return true
    }
    return false
  }
  const level = variables.length ? "model-checked" : "static-ir-proved"
  return visit(0) ? { status: "sat", level, assignment } : { status: "unsat", level }
}

/** Decide whether any modeled path satisfies its branch constraints and the rule's violation predicate. */
export class DecisionEngine {
  private readonly memo = new Map<string, Promise<Decision>>()
  constructor(readonly options: DecisionOptions) {}

  decide(conditions: readonly Term[], violation?: Term, scheme?: Term): Promise<Decision> {
    if (this.options.signal?.aborted) return Promise.resolve({ status: "unknown", reason: "JSX verification was cancelled." })
    const terms = violation === undefined ? conditions : [...conditions, violation]
    const fixed = asConstant(scheme)
    if (terms.some((term) => asConstant(term) === false) || (typeof fixed === "string" && !hasJavascriptScheme(fixed)))
      return Promise.resolve({ status: "unsat", level: "static-ir-proved" })
    const dynamicScheme = fixed === undefined ? scheme : undefined
    const key = JSON.stringify([terms.map(encode), dynamicScheme ? encode(dynamicScheme) : ""])
    const known = this.memo.get(key)
    if (known) return known
    const result = this.solve(terms, dynamicScheme)
    this.memo.set(key, result)
    return result
  }

  private async solve(conditions: readonly Term[], scheme?: Term): Promise<Decision> {
    const { variables } = collectTerms(scheme === undefined ? conditions : [...conditions, scheme])
    const domain = variables.flatMap(domainConditions)
    const terms = [...domain, ...conditions].filter((term) => asConstant(term) !== true)
    const replay = (input: ReadonlyMap<string, Scalar>): boolean => {
      if (!terms.every((term) => evaluate(term, input) === true)) return false
      if (scheme === undefined) return true
      const value = evaluate(scheme, input)
      return typeof value === "string" && hasJavascriptScheme(value)
    }
    const finite = finiteSearch(variables, replay)
    if (finite) return finite
    if (this.options.skipSmt) return { status: "unknown", reason: "SMT was skipped for a symbolic JSX path outside the finite search domain." }
    const declarations = variables.map((v) => `(declare-const ${v.id} ${encodeSort(v.sort)})`)
    const predicates = [
      ...variables.filter(({ sort }) => sort === "String").map(({ id }) => `(str.in_re ${id} ${SMT_UTF16})`),
      ...terms.map(encode),
      ...(scheme ? [`(str.in_re ${encode(scheme)} ${javascriptSchemeRegex()})`] : []),
    ]
    // Feasibility includes both path guards and the requested violation. A
    // contradictory branch is unreachable, so there is no independent premise.
    const formula = predicates.length === 1 ? predicates[0]! : `(and ${predicates.join(" ")})`
    const query = ["(set-logic ALL)", ...declarations, `(assert ${formula})`, "(check-sat)", "(get-model)", ""].join("\n")
    const solved = await runZ3Smt2(query, { ...this.options, logic: "ALL", ruleId: "jsx-audit/path", timeoutMs: this.options.timeoutMs ?? MILLIS })
    if ((solved.status === "sat" || solved.status === "unsat") && (solved.assertionCount !== 1 || !solved.receipt)) {
      return { status: "unknown", reason: "The solver did not certify the full JSX path obligation.", query }
    }
    if (solved.status === "unsat") return { status: "unsat", level: "smt-proved", query }
    if (solved.status === "sat") {
      const assignment = readModel(solved.model, variables)
      if (assignment && replay(assignment)) return { status: "sat", level: "smt-proved", assignment, query }
      return { status: "unknown", reason: "The solver assignment did not replay through the JavaScript values and scheme automaton.", query }
    }
    return { status: "unknown", reason: solved.reason ?? `JSX solver status: ${solved.status}.`, query }
  }
}

export const formatWitness = (terms: readonly Term[], assignment: ReadonlyMap<string, Scalar>): string =>
  collectTerms(terms)
    .variables.map(({ id, label }) => {
      const value = assignment.get(id)
      const content = typeof value === "string" ? JSON.stringify(value.slice(0, 240)) : String(value)
      return `${label} = ${content}`
    })
    .join(", ")
