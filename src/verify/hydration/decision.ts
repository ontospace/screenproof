import { readSmtModel, smtBoolean, smtFloat64, smtInteger, smtString, type SmtNode } from "../smt-output"
import { computeDigest, verifyEngineReceipt, type EngineReceipt, type ProofLevel } from "../../receipt"
import type { VcCache } from "../cache"
import type { SmtRunOptions, SmtRunResult } from "../smt"
import { asConstant, collectTerms, domainConditions, encode, encodeSort, evaluate, type Scalar, type Sort, type Term, type Variable } from "./terms"

export interface DecisionOptions {
  readonly z3Path?: string
  readonly timeoutMs?: number
  readonly cache?: VcCache
  readonly signal?: AbortSignal
  readonly skipSmt?: boolean
  readonly runZ3Smt2?: (query: string, options: SmtRunOptions) => Promise<SmtRunResult>
  readonly replay?: (assignment: ReadonlyMap<string, Scalar>) => boolean
  readonly provenance?: string
}

export type Decision =
  | { readonly status: "unsat" | "sat"; readonly level: ProofLevel; readonly assignment?: ReadonlyMap<string, Scalar>; readonly query?: string; readonly receipt?: EngineReceipt }
  | { readonly status: "unknown"; readonly reason: string; readonly query?: string }

const defaultValue = (variable: Variable): Scalar => {
  if (variable.domain?.length) return variable.domain[0]!
  if (variable.samples?.length) return variable.samples[0]!
  if (variable.sort === "Bool") return false
  if (variable.sort === "String") return ""
  const min = variable.range?.[0] ?? 0
  return variable.sort === "Int" ? BigInt(Math.max(0, min)) : Math.max(0, min)
}

const modelScalar = (sort: Sort, value: SmtNode): Scalar | undefined => {
  if (sort === "Bool") return smtBoolean(value)
  if (sort === "String") return smtString(value)
  return sort === "Int" ? smtInteger(value) : smtFloat64(value)
}

const modelValues = (variables: readonly Variable[], source: string): Map<string, Scalar> | undefined => {
  const model = readSmtModel(source)
  if (model === undefined) return undefined
  const assignments = new Map<string, Scalar>()
  for (const variable of variables) {
    // The solver may omit an unconstrained variable. The caller replays the full assignment.
    const binding = model.get(variable.id)
    const value = binding === undefined ? defaultValue(variable) : modelScalar(variable.sort, binding.value)
    if (value === undefined) return undefined
    assignments.set(variable.id, value)
  }
  return assignments
}

const sampleValues = (variable: Variable): readonly Scalar[] => {
  if (variable.domain) return variable.domain
  if (variable.samples) return variable.samples
  if (variable.sort === "Bool") return [false, true]
  if (variable.sort === "String") return ["", "x", "en-US", "de-DE", "UTC", "America/Los_Angeles"]
  const [lo, hi] = variable.range ?? [-1024, 4096]
  const values = [0, 1, 2, 8, 16, 32, 128, 1_001, 4096, 0.25, 0.75, 86_400_001, lo, hi].filter((x) => x >= lo && x <= hi)
  return variable.sort === "Int" ? values.filter(Number.isSafeInteger).map(BigInt) : values
}

const sampleModel = (variables: readonly Variable[], valid: (values: ReadonlyMap<string, Scalar>) => boolean): ReadonlyMap<string, Scalar> | undefined => {
  const baseline = new Map(variables.map((v) => [v.id, defaultValue(v)]))
  if (valid(baseline)) return baseline
  for (const variable of variables) {
    for (const value of sampleValues(variable)) {
      const assignment = new Map(baseline).set(variable.id, value)
      if (valid(assignment)) return assignment
    }
  }
  // Joint values cover guarded paths as well as costs that need several nonempty arrays.
  for (let i = 0; i < 16; i++) {
    const assignment = new Map(
      variables.map((v) => {
        const values = sampleValues(v)
        return [v.id, values[(i + (v.world === "csr" ? 1 : 0)) % values.length] ?? defaultValue(v)]
      })
    )
    if (valid(assignment)) return assignment
  }
  return undefined
}

// Reuse only solver evidence for byte-identical queries from this entry.
// Two mounted subtrees can share a formula but have different JS replays.
// Never share an assignment, a replay result, or an inconclusive answer.
export const renderDecider = (ruleId: string, options: Omit<DecisionOptions, "replay">) => {
  const evidence = new Map<string, SmtRunResult>()
  return async (conditions: readonly Term[], violation: Term, replay?: DecisionOptions["replay"]): Promise<Decision> => {
    const opts: DecisionOptions = replay ? { ...options, replay } : options
    if (opts.signal?.aborted) return { status: "unknown", reason: "Verification was cancelled." }
    if (asConstant(violation) === false || conditions.some((condition) => asConstant(condition) === false)) return { status: "unsat", level: "static-ir-proved" }
    const { variables, operations } = collectTerms([...conditions, violation])
    const assumptions = [...variables.flatMap(domainConditions), ...conditions].filter((condition) => asConstant(condition) !== true)
    const valid = (assignment: ReadonlyMap<string, Scalar>): boolean =>
      variables.every((variable) => variable.accepts === undefined || variable.accepts(assignment.get(variable.id)!)) &&
      assumptions.every((condition) => evaluate(condition, assignment) === true) &&
      evaluate(violation, assignment) === true &&
      (opts.replay?.(assignment) ?? true)
    if (!variables.length && valid(new Map())) return { status: "sat", level: "static-ir-proved", assignment: new Map() }
    if (opts.skipSmt || !opts.runZ3Smt2) {
      const assignment = sampleModel(variables, valid)
      return assignment
        ? { status: "sat", level: "bounded-model-checked", assignment }
        : { status: "unknown", reason: "SMT was skipped and bounded replay did not decide this render obligation." }
    }

    const logic = "ALL"
    const header = [
      `(set-logic ${logic})`,
      ...(opts.provenance ? [`; ${opts.provenance.replace(/[\r\n]/g, " ")}`] : []),
      ...new Set(
        operations
          .filter((o) => o.code === "number_as_text" || o.code.startsWith("uf_"))
          .map((o) => `(declare-fun ${o.code} (${o.args.map((arg) => encodeSort(arg.sort)).join(" ")}) ${encodeSort(o.sort)})`)
      ),
      ...variables.flatMap((v) => [`; ${v.world ? `env_${v.world}.` : ""}${v.label.replace(/[\r\n]/g, " ")}`, `(declare-const ${v.id} ${encodeSort(v.sort)})`]),
      ...assumptions.map((condition) => `(assert ${encode(condition)})`),
    ]
    const assertionCount = assumptions.length + 1
    const query = [...header, `(assert ${encode(violation)})`, "(check-sat)", "(get-model)", ""].join("\n")
    const previous = evidence.get(query)
    const solved = previous ?? (await opts.runZ3Smt2(query, { ...opts, ruleId, logic, skipVacuityCheck: true }))
    if ((solved.status === "sat" || solved.status === "unsat") && solved.assertionCount !== assertionCount) {
      return { status: "unknown", reason: "The solver did not check the full render obligation.", query }
    }
    if (solved.status === "sat" || solved.status === "unsat") {
      const authenticated = verifyEngineReceipt(solved.receipt, ruleId, ["smt"])
      if (
        !authenticated.ok ||
        authenticated.meta.queryDigest !== computeDigest(query) ||
        authenticated.meta.assertionCount !== assertionCount ||
        authenticated.meta.status !== solved.status
      ) {
        return { status: "unknown", reason: "The solver decision lacks evidence bound to this render query.", query }
      }
      if (!previous) {
        if (evidence.size >= 1024) evidence.delete(evidence.keys().next().value!)
        evidence.set(query, solved)
      }
      const receipt = solved.receipt!
      if (solved.status === "unsat") return { status: "unsat", level: "smt-proved", query, receipt }
      const model = solved.model && modelValues(variables, solved.model)
      const assignment = model && valid(model) ? model : sampleModel(variables, valid)
      if (assignment) return { status: "sat", level: "smt-proved", assignment, query, receipt }
      return { status: "unknown", reason: "The SMT assignment did not replay through the JavaScript render model.", query }
    }
    return { status: "unknown", reason: solved.reason ?? `Render SMT status: ${solved.status}.`, query }
  }
}

export const formatAssignment = (root: Term, assignment: ReadonlyMap<string, Scalar>): string =>
  collectTerms([root])
    .variables.map((variable) => {
      const label = variable.origin
        ? `${variable.origin.label}@${variable.origin.file}:${variable.origin.line}`
        : variable.label.replace(/:index:.*$/, " render index").replace(/\[(v\d+)\]/g, (full: string, index: string) => {
            const value = assignment.get(index)
            return typeof value === "bigint" ? `[${value}]` : full
          })
      const value = assignment.get(variable.id)
      return `${variable.world ? variable.world + "." : ""}${label}=${typeof value === "string" ? JSON.stringify(value) : String(value)}`
    })
    .join(", ")
