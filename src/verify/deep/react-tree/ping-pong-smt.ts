// Single-edge Z3 QF_LIA/QF_S/QF_SLIA/QF_UF guard checks for ping-pong edges: a divergence needs consecutive real state changes.
import type { EngineReceipt } from "../../../receipt"
import { runZ3Smt2 } from "../../smt"
import { buildSmtOpts, type ReactTreeDeepOptions } from "./index"
import type { Edge } from "./ping-pong-check"
import type { Guard, Op, StateUpd } from "./ping-pong-helpers"

export type SmtVerdict = { readonly diverges: boolean; readonly level: "smt-proved"; readonly receipt?: EngineReceipt; readonly reason: string }
export type JointSort = "Int" | "Bool" | "String"

export const fieldTail = (field: string): string => field.split(".").pop() ?? field
const fieldHead = (field: string): string => field.split(".")[0] ?? field

export const smtStr = (s: string): string => {
  let out = '"'
  for (let i = 0; i < s.length; i += 1) {
    const ch = s.charAt(i)
    const code = s.charCodeAt(i)
    out += ch === '"' ? '""' : ch === "\\" || code < 0x20 ? `\\u{${code.toString(16)}}` : ch
  }
  return `${out}"`
}

export const isIntUpd = (u: StateUpd): u is Extract<StateUpd, { kind: "int-const" | "int-delta" | "int-sym" }> =>
  u.kind === "int-const" || u.kind === "int-delta" || u.kind === "int-sym"
export const isStrUpd = (u: StateUpd): u is Extract<StateUpd, { kind: "str-const" | "str-append" | "str-prepend" | "str-trim" }> =>
  u.kind === "str-const" || u.kind === "str-append" || u.kind === "str-prepend" || u.kind === "str-trim"
export const isBoolUpd = (u: StateUpd): u is Extract<StateUpd, { kind: "bool-const" | "bool-not" }> => u.kind === "bool-const" || u.kind === "bool-not"

const fmtGuardDesc = (g: Guard): string => {
  const lhs = g.transform === "len" ? `${g.lhs}.length` : g.transform === "trim" ? `${g.lhs}.trim()` : g.transform === "trimLen" ? `${g.lhs}.trim().length` : g.lhs
  if (g.op === "truthy") return lhs
  if (g.op === "falsy") return `!${lhs}`
  const rhs = g.rhs?.kind === "str" ? JSON.stringify(g.rhs.value) : g.rhs?.kind === "sym" ? g.rhs.name : String(g.rhs?.value ?? "")
  return `${lhs} ${g.op} ${rhs}`
}

export const smtInt = (n: number): string => (n < 0 ? `(- ${-n})` : String(n))

export const intCmpTerm = (op: Op, a: string, b: string): string => {
  if (op === "truthy") return `(not (= ${a} 0))`
  if (op === "falsy") return `(= ${a} 0)`
  if (op === "==") return `(= ${a} ${b})`
  if (op === "!=") return `(not (= ${a} ${b}))`
  return `(${op} ${a} ${b})`
}

const intCmp = (op: Op, a: string, b: number): string => intCmpTerm(op, a, smtInt(b))

export const isInvariantSym = (name: string, e: Edge, writtenTargets: ReadonlySet<string>): boolean => {
  const root = fieldHead(name)
  return !e.effectLocals?.has(root) && !writtenTargets.has(name) && !writtenTargets.has(root)
}

export const mkSymEnv = () => {
  const map = new Map<string, string>()
  const sym = (name: string): string => {
    const existing = map.get(name)
    if (existing !== undefined) return existing
    const next = `p${map.size}`
    map.set(name, next)
    return next
  }
  return { sym, decls: (): string[] => [...map.values()].map((s) => `(declare-const ${s} Int)`) }
}

export const strCmp = (op: Op, a: string, b: string): string => {
  if (op === "truthy") return `(not (= ${a} ""))`
  if (op === "falsy") return `(= ${a} "")`
  const lit = smtStr(b)
  return op === "==" ? `(= ${a} ${lit})` : `(not (= ${a} ${lit}))`
}

export const boolCmp = (op: Op, a: string, b: boolean): string => {
  if (op === "truthy") return a
  if (op === "falsy") return `(not ${a})`
  const lit = b ? "true" : "false"
  return op === "==" ? `(= ${a} ${lit})` : `(not (= ${a} ${lit}))`
}

const withReceipt = (res: Awaited<ReturnType<typeof runZ3Smt2>>): { receipt?: EngineReceipt } => (res.receipt ? { receipt: res.receipt } : {})

const interpretSmt = (res: Awaited<ReturnType<typeof runZ3Smt2>>, u: StateUpd, g: Guard): SmtVerdict | undefined => {
  const desc = fmtGuardDesc(g)
  if (res.status === "unsat")
    return { diverges: false, level: "smt-proved", ...withReceipt(res), reason: `guard falsified or write reaches a fixed point after 1 transition (${desc})` }
  if (res.status === "sat")
    return { diverges: true, level: "smt-proved", ...withReceipt(res), reason: `guard stays satisfiable across consecutive state-changing ticks (${desc} -> ${u.field})` }
  return undefined
}

/** Build the two-tick query: assume guard(x0), x1 = f(x0), x2 = f(x1); the goal asks for x1 != x0, guard(x1), and x2 != x1. */
const twoTickQuery = (logic: string, decls: readonly string[], guard: (i: number) => string, step: (i: number) => readonly string[], changed: (i: number) => string): string =>
  [
    `(set-logic ${logic})`,
    ...decls,
    `(assert ${guard(0)})`,
    ...step(0).map((s) => `(assert ${s})`),
    ...step(1).map((s) => `(assert ${s})`),
    "; @goal",
    `(assert (and ${changed(0)} ${guard(1)} ${changed(1)}))`,
    "(check-sat)",
  ].join("\n")

/** A fresh allocation without a functional bailout changes identity on every write, so only primitive writes must change the tracked field. */
const changeTerm =
  (edge: Edge) =>
  (i: number): string =>
    edge.fresh && !edge.bailout ? "true" : `(not (= x${i + 1} x${i}))`

const checkNumericGuard = async (u: StateUpd, g: Guard, opts: ReactTreeDeepOptions, ruleId: string, edge: Edge, writtenTargets: ReadonlySet<string>) => {
  if (!isIntUpd(u)) return undefined
  if (u.kind === "int-sym" && !isInvariantSym(u.name, edge, writtenTargets)) return undefined
  if (g.rhs?.kind === "sym" && !isInvariantSym(g.rhs.name, edge, writtenTargets)) return undefined
  const env = mkSymEnv()
  const bTerm = g.op === "truthy" || g.op === "falsy" ? "0" : g.rhs?.kind === "int" ? smtInt(g.rhs.value) : g.rhs?.kind === "sym" ? env.sym(g.rhs.name) : undefined
  if (bTerm === undefined) return undefined
  const bLabel = g.rhs?.kind === "sym" ? g.rhs.name : g.rhs?.kind === "int" ? String(g.rhs.value) : "0"
  const next = (x: string): string => (u.kind === "int-const" ? smtInt(u.value) : u.kind === "int-sym" ? env.sym(u.name) : `(+ ${x} ${smtInt(u.value)})`)
  const nextExpr = next("x0")
  if (u.kind === "int-delta" && ((u.value < 0 && (g.op === ">" || g.op === ">=")) || (u.value > 0 && (g.op === "<" || g.op === "<=")))) {
    const [r0, r1] = u.value < 0 ? [`(- x0 ${bTerm})`, `(- x1 ${bTerm})`] : [`(- ${bTerm} x0)`, `(- ${bTerm} x1)`]
    const res = await runZ3Smt2(
      `(set-logic QF_LIA)\n(declare-const x0 Int)\n(declare-const x1 Int)\n${env.decls().join("\n")}\n(assert (${g.op} x0 ${bTerm}))\n(assert (= x1 ${nextExpr}))\n; @goal\n(assert (not (and (< ${r1} ${r0}) (>= ${r0} 0))))\n(check-sat)`,
      buildSmtOpts("QF_LIA", ruleId, opts)
    )
    if (res.status === "unsat")
      return { diverges: false, level: "smt-proved" as const, ...withReceipt(res), reason: `strictly ranked numeric loop terminates toward bound ${bLabel}` }
  }
  const decls = ["(declare-const x0 Int)", "(declare-const x1 Int)", "(declare-const x2 Int)", ...env.decls()]
  const query = twoTickQuery(
    "QF_LIA",
    decls,
    (i) => intCmpTerm(g.op, `x${i}`, bTerm),
    (i) => [`(= x${i + 1} ${next(`x${i}`)})`],
    changeTerm(edge)
  )
  return interpretSmt(await runZ3Smt2(query, buildSmtOpts("QF_LIA", ruleId, opts)), u, g)
}

const strStep = (u: StateUpd, isTrim: boolean, i: number): readonly string[] | undefined => {
  const [x0, x1, t0, t1] = [`x${i}`, `x${i + 1}`, `t${i}`, `t${i + 1}`]
  if (u.kind === "str-const") return isTrim ? [`(= ${x1} ${smtStr(u.value)})`, `(= ${t1} ${smtStr(u.value.trim())})`] : [`(= ${x1} ${smtStr(u.value)})`]
  if (u.kind === "str-append" || u.kind === "str-prepend") {
    const lit = smtStr(u.value)
    const upd = `(= ${x1} ${u.kind === "str-append" ? `(str.++ ${x0} ${lit})` : `(str.++ ${lit} ${x0})`})`
    if (!isTrim) return [upd]
    const trimmedLen = u.value.trim().length
    return [upd, trimmedLen > 0 ? `(>= (str.len ${t1}) ${trimmedLen})` : `(= ${t1} ${t0})`]
  }
  if (u.kind === "str-trim" && isTrim) return [`(= ${x1} ${t0})`, `(= ${t1} ${t0})`]
  return undefined
}

const checkStringGuard = async (u: StateUpd, g: Guard, opts: ReactTreeDeepOptions, ruleId: string, edge: Edge) => {
  if (!isStrUpd(u)) return undefined
  const isTrim = g.transform === "trim" || g.transform === "trimLen"
  const isLen = g.transform === "len" || g.transform === "trimLen"
  const [s0, s1] = [strStep(u, isTrim, 0), strStep(u, isTrim, 1)]
  if (s0 === undefined || s1 === undefined) return undefined
  const v = (i: number): string => (isTrim ? `t${i}` : `x${i}`)
  const decls = [0, 1, 2].flatMap((i) => [`(declare-const x${i} String)`, ...(isTrim ? [`(declare-const t${i} String)`] : [])])
  const logic = isLen || [...s0, ...s1].some((l) => l.includes("str.len")) ? "QF_SLIA" : "QF_S"
  let guard: (i: number) => string
  if (isLen) {
    const b = g.op === "truthy" || g.op === "falsy" ? 0 : g.rhs?.kind === "int" ? g.rhs.value : undefined
    if (b === undefined) return undefined
    if (!isTrim && (u.kind === "str-append" || u.kind === "str-prepend") && u.value.length > 0 && (g.op === "<" || g.op === "<=")) {
      const [r0, r1] = [`(- ${b} (str.len x0))`, `(- ${b} (str.len x1))`]
      const rankRes = await runZ3Smt2(
        `(set-logic QF_SLIA)\n${decls.slice(0, 2).join("\n")}\n(assert ${intCmp(g.op, "(str.len x0)", b)})\n${s0.map((l) => `(assert ${l})`).join("\n")}\n; @goal\n(assert (not (and (< ${r1} ${r0}) (>= ${r0} 0))))\n(check-sat)`,
        buildSmtOpts("QF_SLIA", ruleId, opts)
      )
      if (rankRes.status === "unsat")
        return { diverges: false, level: "smt-proved" as const, ...withReceipt(rankRes), reason: `strictly ranked string length loop terminates toward bound ${b}` }
    }
    guard = (i) => intCmp(g.op, `(str.len ${v(i)})`, b)
  } else {
    const b = g.op === "truthy" || g.op === "falsy" ? "" : g.rhs?.kind === "str" ? g.rhs.value : undefined
    if (b === undefined) return undefined
    guard = (i) => strCmp(g.op, v(i), b)
  }
  const query = twoTickQuery(logic, decls, guard, (i) => (i === 0 ? s0 : s1), changeTerm(edge))
  return interpretSmt(await runZ3Smt2(query, buildSmtOpts(logic, ruleId, opts)), u, g)
}

const checkBoolGuard = async (u: StateUpd, g: Guard, opts: ReactTreeDeepOptions, ruleId: string, edge: Edge) => {
  if (!isBoolUpd(u)) return undefined
  const b = g.op === "truthy" || g.op === "falsy" ? true : g.rhs?.kind === "bool" ? g.rhs.value : undefined
  if (b === undefined) return undefined
  const next = (x: string): string => (u.kind === "bool-const" ? (u.value ? "true" : "false") : `(not ${x})`)
  const decls = ["(declare-const x0 Bool)", "(declare-const x1 Bool)", "(declare-const x2 Bool)"]
  const query = twoTickQuery(
    "QF_UF",
    decls,
    (i) => boolCmp(g.op, `x${i}`, b),
    (i) => [`(= x${i + 1} ${next(`x${i}`)})`],
    changeTerm(edge)
  )
  return interpretSmt(await runZ3Smt2(query, buildSmtOpts("QF_UF", ruleId, opts)), u, g)
}

/** Check one guarded update: `unsat` proves the edge stops changing state after one transition, `sat` exhibits two consecutive state changes. */
export const checkGuard = (u: StateUpd, g: Guard, opts: ReactTreeDeepOptions, ruleId: string, edge: Edge, writtenTargets: ReadonlySet<string>) => {
  if (isIntUpd(u)) return checkNumericGuard(u, g, opts, ruleId, edge, writtenTargets)
  if (isStrUpd(u)) return checkStringGuard(u, g, opts, ruleId, edge)
  return checkBoolGuard(u, g, opts, ruleId, edge)
}

/** Check whether repeated application of an update reaches a fixed point (`x2 == x1`), the Object.is bailout that stops a re-render. */
export const checkBailoutFixedPoint = async (
  u: StateUpd,
  opts: ReactTreeDeepOptions,
  ruleId: string,
  edge: Edge,
  writtenTargets: ReadonlySet<string>
): Promise<SmtVerdict | undefined> => {
  const env = mkSymEnv()
  let logic: "QF_LIA" | "QF_UF" | "QF_S"
  let sort: JointSort
  let step: (a: string, b: string) => string | undefined
  if (isIntUpd(u)) {
    if (u.kind === "int-sym" && !isInvariantSym(u.name, edge, writtenTargets)) return undefined
    ;[logic, sort] = ["QF_LIA", "Int"]
    step = (a, b) => `(= ${b} ${u.kind === "int-const" ? smtInt(u.value) : u.kind === "int-sym" ? env.sym(u.name) : `(+ ${a} ${smtInt(u.value)})`})`
  } else if (isBoolUpd(u)) {
    ;[logic, sort] = ["QF_UF", "Bool"]
    step = (a, b) => `(= ${b} ${u.kind === "bool-const" ? (u.value ? "true" : "false") : `(not ${a})`})`
  } else if (u.kind === "str-const" || u.kind === "str-append" || u.kind === "str-prepend") {
    ;[logic, sort] = ["QF_S", "String"]
    step = (a, b) => `(= ${b} ${u.kind === "str-const" ? smtStr(u.value) : u.kind === "str-append" ? `(str.++ ${a} ${smtStr(u.value)})` : `(str.++ ${smtStr(u.value)} ${a})`})`
  } else return undefined
  const [s1, s2] = [step("x0", "x1"), step("x1", "x2")]
  if (!s1 || !s2) return undefined
  const decls = [`(declare-const x0 ${sort})`, `(declare-const x1 ${sort})`, `(declare-const x2 ${sort})`, ...env.decls()].join("\n")
  const res = await runZ3Smt2(`(set-logic ${logic})\n${decls}\n(assert ${s1})\n(assert ${s2})\n; @goal\n(assert (not (= x1 x2)))\n(check-sat)`, buildSmtOpts(logic, ruleId, opts))
  const fld = fieldTail(u.field)
  if (res.status === "unsat")
    return { diverges: false, level: "smt-proved", ...withReceipt(res), reason: `functional setter bailout reaches fixed point after 1 transition (${fld})` }
  if (res.status === "sat") return { diverges: true, level: "smt-proved", ...withReceipt(res), reason: `functional setter bailout never matches across consecutive ticks (${fld})` }
  return undefined
}
