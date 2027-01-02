import type { ProofLevel } from "../../receipt"
import { describeValue, literal, type Choice, type Rule, type RunState, type Value } from "./model"
import { calc, concrete, valueKey } from "./values"
import type { ReactFinding, ReactRuleCheck } from "./types"

const LEVELS: readonly ProofLevel[] = ["unverified", "ast-pattern", "oracle-checked", "bounded-model-checked", "static-ir-proved", "smt-proved"]
export const weakestLevel = (a: ProofLevel, b: ProofLevel): ProofLevel => (LEVELS.indexOf(a) <= LEVELS.indexOf(b) ? a : b)

export class ReactEvidence {
  readonly findings: ReactFinding[] = []
  private readonly seen = new Set<string>()
  private readonly checks = new Map<string, { count: number; level: ProofLevel; reasons: Set<string> }>()

  add(finding: ReactFinding): void {
    const id = `${finding.fileName ?? ""}:${finding.component}:${finding.line}:${finding.column ?? ""}:${finding.code}:${finding.message}`
    if (this.seen.has(id)) return
    this.seen.add(id)
    this.findings.push(finding)
  }

  checked(rule: Rule, count = 1, level: ProofLevel = "static-ir-proved"): void {
    if (count === 0) return
    const current = this.checks.get(rule)
    if (current === undefined) this.checks.set(rule, { count, level, reasons: new Set() })
    else {
      current.count += count
      current.level = weakestLevel(current.level, level)
    }
  }

  incomplete(rule: Rule, reason: string): void {
    const existing = this.checks.get(rule) ?? { count: 0, level: "unverified" as const, reasons: new Set<string>() }
    existing.reasons.add(reason)
    this.checks.set(rule, existing)
  }

  gaps(states: readonly RunState[], applicable: readonly Rule[]): void {
    for (const s of states)
      for (const { rule, reason } of s.gaps.values()) {
        if (rule !== undefined) this.incomplete(rule, reason)
        else for (const item of applicable) this.incomplete(item, reason)
      }
  }

  get report(): readonly ReactRuleCheck[] {
    return [...this.checks].map(([ruleId, check]) => ({
      ruleId,
      count: check.count,
      level: check.reasons.size > 0 ? "unverified" : check.level,
      ...(check.reasons.size > 0 ? { incomplete: true, reasons: [...check.reasons] } : {}),
    }))
  }
}

export const mergeChecks = (reports: readonly (readonly ReactRuleCheck[])[]): readonly ReactRuleCheck[] => {
  const checks = new Map<string, ReactRuleCheck>()
  for (const report of reports)
    for (const check of report) {
      const prev = checks.get(check.ruleId)
      if (prev === undefined) checks.set(check.ruleId, check)
      else
        checks.set(check.ruleId, {
          ruleId: check.ruleId,
          count: prev.count + check.count,
          level: weakestLevel(prev.level, check.level),
          ...(prev.incomplete || check.incomplete ? { incomplete: true, reasons: [...new Set([...(prev.reasons ?? []), ...(check.reasons ?? [])])] } : {}),
        })
    }
  return [...checks.values()]
}

export const pathText = (choices: Iterable<Choice>): string => [...choices].map((c) => `${describeValue(c.test)}=${String(c.positive)}`).join(", ")

const primitivePool: readonly Value[] = [
  { kind: "literal", value: undefined },
  { kind: "literal", value: null },
  { kind: "literal", value: false },
  { kind: "literal", value: true },
  // Prefer zero before nonzero witnesses so that simple arithmetic
  // counterexamples start at the additive identity when possible.
  { kind: "literal", value: 0 },
  { kind: "literal", value: 1 },
  { kind: "literal", value: 2 },
  { kind: "literal", value: -1 },
  { kind: "literal", value: -0 },
  { kind: "literal", value: 0.5 },
  { kind: "literal", value: -0.5 },
  { kind: "literal", value: NaN },
  { kind: "literal", value: Infinity },
  { kind: "literal", value: -Infinity },
  { kind: "literal", value: 2 ** 53 - 2 },
  { kind: "literal", value: 2 ** 53 },
  { kind: "literal", value: Number.MIN_VALUE },
  { kind: "literal", value: "" },
  { kind: "literal", value: "a" },
  { kind: "literal", value: "b" },
]

export const isV4Uuid = (text: string): boolean => text.length === 36 && /^[a-f0-9]{8}-[a-f0-9]{4}-4[a-f0-9]{3}-[89ab][a-f0-9]{3}-[a-f0-9]{12}$/.test(text)

export interface PathWitness {
  readonly inputs: string
  readonly assignments: ReadonlyMap<string, Value>
}

export const replayValue = (v: Value, assignments: ReadonlyMap<string, Value>): Value => {
  if (v.kind === "atom") return assignments.get(v.id) ?? v
  if (v.kind === "state-read" || v.kind === "context-read") return replayValue(v.current, assignments)
  if (v.kind === "calc") return calc(v.op, ...v.args.map((arg) => replayValue(arg, assignments)))
  return v
}

/** Replay a path under concrete ECMAScript scalar assignments. Finite search refutes, never certifies absence. */
export const findPathWitness = (choices: Iterable<Choice>, goals: readonly Choice[] = []): PathWitness | undefined => {
  const predicates = [...choices, ...goals]
  const symbols = new Map<string, Extract<Value, { kind: "atom" }>>()
  const literals = new Map<string, Value>()
  const collect = (v: Value): void => {
    if (v.kind === "calc") for (const arg of v.args) collect(arg)
    else if (v.kind === "state-read" || v.kind === "context-read") collect(v.current)
    else if (v.kind === "atom") symbols.set(v.id, v)
    else if (v.kind === "literal") {
      literals.set(valueKey(v), v)
      if (typeof v.value === "number" && Number.isFinite(v.value))
        for (const extra of [v.value - 1, v.value + 1, v.value - 0.5, v.value + 0.5]) {
          const atom: Value = { kind: "literal", value: extra }
          literals.set(valueKey(atom), atom)
        }
    }
  }
  for (const p of predicates) collect(p.test)
  const assignments = new Map<string, Value>()
  const residual = (v: Value) => replayValue(v, assignments)
  const vars = [...symbols.values()]
  let fuel = 4500
  const enumerate = (i: number): boolean => {
    if (fuel-- <= 0) return false
    for (const pred of predicates) {
      const v = concrete(residual(pred.test))
      if (v.kind === "literal" && Boolean(v.value) !== pred.positive) return false
      if (i === vars.length && v.kind !== "literal") return false
    }
    const sym = vars[i]
    if (sym === undefined) return true
    let values: readonly Value[] = [...primitivePool, ...literals.values()]
    if (sym.intrinsic === "uuid-v4") {
      const uuids = ["00000000-0000-4000-8000-000000000000", "b31cf566-007a-4b4d-b791-b08fe7a302cd"].map(literal)
      for (const extra of literals.values()) if (extra.kind === "literal" && typeof extra.value === "string" && isV4Uuid(extra.value)) uuids.push(extra)
      values = uuids
    } else if (sym.domain) values = sym.domain.flatMap((x) => (x === 0 ? [literal(0), literal(-0)] : [literal(x)]))
    else if (sym.intrinsic === "response-status" || sym.intrinsic === "filtered-status") {
      values = [
        ...[200, 204, 205, 299, 300, 304, 404, 500, 999].map(literal),
        ...[...literals.values()].filter((v) => v.kind === "literal" && typeof v.value === "number" && Number.isInteger(v.value) && v.value >= 200 && v.value <= 999),
      ]
      if (sym.intrinsic === "filtered-status") values = [...values, literal(0)]
    } else if (sym.nullable) {
      const { present, absent } = sym.nullable
      const valid =
        present === "object" || present === "function"
          ? [0, 1].map((i): Value => (present === "function" ? { kind: "api", name: "input function #" + i } : { kind: "heap", type: "object", id: "input object #" + i }))
          : values.filter((v) => v.kind === "literal" && typeof v.value === present)
      values = [...valid, ...absent.map(literal)]
    } else if (sym.type === "object" || sym.type === "function") {
      values = [0, 1].map((i) => (sym.type === "function" ? { kind: "api", name: `input function #${i}` } : { kind: "heap", type: "object", id: `input object #${i}` }))
    } else if (sym.type !== "unknown") values = values.filter((v) => v.kind === "literal" && typeof v.value === sym.type)
    if (sym.intrinsic === "random") values = values.filter((v) => v.kind === "literal" && typeof v.value === "number" && v.value >= 0 && v.value < 1 && !Object.is(v.value, -0))
    if (sym.intrinsic === "clock") values = values.filter((v) => v.kind === "literal" && typeof v.value === "number" && Number.isInteger(v.value) && Math.abs(v.value) <= 8.64e15)
    if (sym.origin === "index")
      values = values.filter(
        (v) => v.kind === "literal" && typeof v.value === "number" && Number.isSafeInteger(v.value) && v.value >= 0 && v.value < 0xffff_ffff && !Object.is(v.value, -0)
      )
    for (const value of values) {
      assignments.set(sym.id, value)
      if (enumerate(i + 1)) return true
    }
    assignments.delete(sym.id)
    return false
  }
  if (vars.length > 12 || !enumerate(0)) return undefined
  return { inputs: vars.map((v) => `${v.label}=${describeValue(assignments.get(v.id)!)}`).join(", "), assignments }
}
