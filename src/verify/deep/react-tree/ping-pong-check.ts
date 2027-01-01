// Graph edge types and Z3 QF_LIA/QF_S/QF_SLIA/QF_UF SCC termination checks for inter-component ping-pong verification.
import { runZ3Smt2 } from "../../smt"
import { buildSmtOpts, type ReactTreeDeepOptions } from "./index"
import type { Guard, Op, StateUpd } from "./ping-pong-helpers"

export type Scope = readonly [name: string, field: string | undefined]

export type Meta = {
  file: string
  line: number
  hasDeps: boolean
  deps: readonly string[]
  guards: readonly Guard[]
  guardText: string
  fresh: boolean
  allocId?: string
  bailout: boolean
  bounded?: boolean
  upds: readonly StateUpd[]
}

export type Write = Meta & { target: string; kind: "state" | "cb" | "ctx" | "store"; scope?: string; phase: "render" | "useEffect" | "useLayoutEffect" }
export type Edge = Meta & { from: string; to: string; kind: "effect-write" | "render-write" | "prop-flow" | "callback-write"; component: string }
export type JsxEdge = {
  child: string
  file: string
  line: number
  props: readonly (readonly [string, string | undefined, boolean, string | undefined])[]
  cbs: readonly (readonly [string, string | undefined, boolean, string | undefined, boolean])[]
}
export type Comp = {
  name: string
  file: string
  props: ReadonlySet<string>
  states: ReadonlyMap<string, string>
  setters: ReadonlyMap<string, string>
  ctxs: ReadonlyMap<string, Scope>
  storeR: ReadonlyMap<string, Scope>
  storeW: ReadonlyMap<string, Scope>
  writes: readonly Write[]
  edges: readonly JsxEdge[]
}

export const low0 = (s: string): string => (s.length > 0 ? s.charAt(0).toLowerCase() + s.slice(1) : s)

export const mkEdge = (from: string, to: string, kind: Edge["kind"], component: string, file: string, line: number, extra: Partial<Edge> = {}): Edge => ({
  from,
  to,
  kind,
  component,
  file,
  line,
  fresh: false,
  hasDeps: true,
  deps: [],
  guards: [],
  guardText: "",
  bailout: false,
  upds: [],
  ...extra,
})

const smtStr = (s: string): string => {
  let out = '"'
  for (let i = 0; i < s.length; i += 1) {
    const ch = s.charAt(i)
    const code = s.charCodeAt(i)
    out += ch === '"' ? '""' : ch === "\\" || code < 0x20 ? `\\u{${code.toString(16)}}` : ch
  }
  return `${out}"`
}

const isIntUpd = (u: StateUpd): boolean => u.kind === "int-const" || u.kind === "int-delta"
const isStrUpd = (u: StateUpd): boolean => u.kind === "str-const" || u.kind === "str-append" || u.kind === "str-prepend" || u.kind === "str-trim"
const isBoolUpd = (u: StateUpd): boolean => u.kind === "bool-const" || u.kind === "bool-not"

const isCompatible = (u: StateUpd, g: Guard): boolean => {
  if (isIntUpd(u)) return g.transform === undefined && (g.op === "truthy" || g.op === "falsy" || g.rhs?.kind === "int")
  if (isBoolUpd(u)) return g.transform === undefined && (g.op === "truthy" || g.op === "falsy" || g.rhs?.kind === "bool")
  if (isStrUpd(u)) {
    if (g.transform === "len" || g.transform === "trimLen") return g.op === "truthy" || g.op === "falsy" || g.rhs?.kind === "int"
    return g.op === "truthy" || g.op === "falsy" || g.rhs?.kind === "str"
  }
  return false
}

const findGuardMatches = (e: Edge): readonly (readonly [StateUpd, Guard])[] => {
  const out: (readonly [StateUpd, Guard])[] = []
  for (const u of e.upds) {
    const fieldName = u.field.split(".").pop()!
    const exact = e.guards.filter((g) => isCompatible(u, g) && (g.lhs === u.field || g.lhs === fieldName || g.lhs.endsWith(`.${fieldName}`)))
    for (const g of exact) out.push([u, g])
    if (exact.length > 0 || u.field.includes(".")) continue
    const stem = low0(u.field.replace(/^(?:on|set)/, "").replace(/(?:Change|Update|Changed)$/, ""))
    const fallback = e.guards.filter((g) => isCompatible(u, g) && ((stem.length > 0 && g.lhs === stem) || (e.deps.length === 1 && e.deps[0] === g.lhs)))
    for (const g of fallback) out.push([u, g])
  }
  return out
}

const fmtGuardDesc = (g: Guard): string => {
  const lhs = g.transform === "len" ? `${g.lhs}.length` : g.transform === "trim" ? `${g.lhs}.trim()` : g.transform === "trimLen" ? `${g.lhs}.trim().length` : g.lhs
  if (g.op === "truthy") return lhs
  if (g.op === "falsy") return `!${lhs}`
  const rhs = g.rhs?.kind === "str" ? JSON.stringify(g.rhs.value) : String(g.rhs?.value ?? "")
  return `${lhs} ${g.op} ${rhs}`
}

const intCmp = (op: Op, a: string, b: number): string => {
  if (op === "truthy") return `(not (= ${a} 0))`
  if (op === "falsy") return `(= ${a} 0)`
  if (op === "==") return `(= ${a} ${b})`
  if (op === "!=") return `(not (= ${a} ${b}))`
  return `(${op} ${a} ${b})`
}

const strCmp = (op: Op, a: string, b: string): string => {
  if (op === "truthy") return `(not (= ${a} ""))`
  if (op === "falsy") return `(= ${a} "")`
  const lit = smtStr(b)
  return op === "==" ? `(= ${a} ${lit})` : `(not (= ${a} ${lit}))`
}

const boolCmp = (op: Op, a: string, b: boolean): string => {
  if (op === "truthy") return a
  if (op === "falsy") return `(not ${a})`
  const lit = b ? "true" : "false"
  return op === "==" ? `(= ${a} ${lit})` : `(not (= ${a} ${lit}))`
}

const checkNumericGuard = async (u: StateUpd, g: Guard, opts: ReactTreeDeepOptions, ruleId: string) => {
  if (u.kind !== "int-const" && u.kind !== "int-delta") return undefined
  const b = g.op === "truthy" || g.op === "falsy" ? 0 : g.rhs?.kind === "int" ? g.rhs.value : undefined
  if (b === undefined) return undefined
  if (u.kind === "int-delta" && ((u.value < 0 && (g.op === ">" || g.op === ">=")) || (u.value > 0 && (g.op === "<" || g.op === "<=")))) {
    const [r0, r1] = u.value < 0 ? [`(- x0 ${b})`, `(- x1 ${b})`] : [`(- ${b} x0)`, `(- ${b} x1)`]
    const res = await runZ3Smt2(
      `(set-logic QF_LIA)\n(declare-const x0 Int)\n(declare-const x1 Int)\n(assert (${g.op} x0 ${b}))\n(assert (= x1 (+ x0 ${u.value})))\n; @goal\n(assert (not (and (< ${r1} ${r0}) (>= ${r0} 0))))\n(check-sat)`,
      buildSmtOpts("QF_LIA", ruleId, opts)
    )
    if (res.status === "unsat")
      return {
        diverges: false,
        level: "smt-proved" as const,
        ...(res.receipt ? { receipt: res.receipt } : {}),
        reason: `strictly ranked numeric loop terminates toward bound ${b}`,
      }
  }
  const nextExpr = u.kind === "int-const" ? String(u.value) : `(+ x0 ${u.value})`
  const res = await runZ3Smt2(
    `(set-logic QF_LIA)\n(declare-const x0 Int)\n(declare-const x1 Int)\n(assert ${intCmp(g.op, "x0", b)})\n(assert (= x1 ${nextExpr}))\n; @goal\n(assert ${intCmp(g.op, "x1", b)})\n(check-sat)`,
    buildSmtOpts("QF_LIA", ruleId, opts)
  )
  return interpretSmt(res, u, g)
}

const checkStringGuard = async (u: StateUpd, g: Guard, opts: ReactTreeDeepOptions, ruleId: string) => {
  if (!isStrUpd(u)) return undefined
  const isTrim = g.transform === "trim" || g.transform === "trimLen"
  const isLen = g.transform === "len" || g.transform === "trimLen"
  const logic = isLen ? "QF_SLIA" : "QF_S"
  const decls = isTrim
    ? `(declare-const x0 String)\n(declare-const x1 String)\n(declare-const t0 String)\n(declare-const t1 String)`
    : `(declare-const x0 String)\n(declare-const x1 String)`
  const [v0, v1] = isTrim ? ["t0", "t1"] : ["x0", "x1"]
  const transLines: string[] = []
  if (u.kind === "str-const") {
    transLines.push(`(assert (= x1 ${smtStr(u.value)}))`)
    if (isTrim) transLines.push(`(assert (= t1 ${smtStr(u.value.trim())}))`)
  } else if (u.kind === "str-append" || u.kind === "str-prepend") {
    const lit = smtStr(u.value)
    transLines.push(`(assert (= x1 ${u.kind === "str-append" ? `(str.++ x0 ${lit})` : `(str.++ ${lit} x0)`}))`)
    if (isTrim) {
      const trimmedLen = u.value.trim().length
      transLines.push(trimmedLen > 0 ? `(assert (>= (str.len t1) ${trimmedLen}))` : `(assert (= t1 t0))`)
    }
  } else if (u.kind === "str-trim") {
    if (isTrim) transLines.push(`(assert (= t1 t0))`)
    else return undefined
  }
  const actualLogic = transLines.some((l) => l.includes("str.len")) ? "QF_SLIA" : logic
  if (isLen) {
    const b = g.op === "truthy" || g.op === "falsy" ? 0 : g.rhs?.kind === "int" ? g.rhs.value : undefined
    if (b === undefined) return undefined
    if (!isTrim && (u.kind === "str-append" || u.kind === "str-prepend") && u.value.length > 0 && (g.op === "<" || g.op === "<=")) {
      const [r0, r1] = [`(- ${b} (str.len x0))`, `(- ${b} (str.len x1))`]
      const rankRes = await runZ3Smt2(
        `(set-logic QF_SLIA)\n${decls}\n(assert ${intCmp(g.op, `(str.len ${v0})`, b)})\n${transLines.join("\n")}\n; @goal\n(assert (not (and (< ${r1} ${r0}) (>= ${r0} 0))))\n(check-sat)`,
        buildSmtOpts("QF_SLIA", ruleId, opts)
      )
      if (rankRes.status === "unsat")
        return {
          diverges: false,
          level: "smt-proved" as const,
          ...(rankRes.receipt ? { receipt: rankRes.receipt } : {}),
          reason: `strictly ranked string length loop terminates toward bound ${b}`,
        }
    }
    const res = await runZ3Smt2(
      `(set-logic ${actualLogic})\n${decls}\n(assert ${intCmp(g.op, `(str.len ${v0})`, b)})\n${transLines.join("\n")}\n; @goal\n(assert ${intCmp(g.op, `(str.len ${v1})`, b)})\n(check-sat)`,
      buildSmtOpts(actualLogic, ruleId, opts)
    )
    return interpretSmt(res, u, g)
  }
  const b = g.op === "truthy" || g.op === "falsy" ? "" : g.rhs?.kind === "str" ? g.rhs.value : undefined
  if (b === undefined) return undefined
  const res = await runZ3Smt2(
    `(set-logic ${actualLogic})\n${decls}\n(assert ${strCmp(g.op, v0, b)})\n${transLines.join("\n")}\n; @goal\n(assert ${strCmp(g.op, v1, b)})\n(check-sat)`,
    buildSmtOpts(actualLogic, ruleId, opts)
  )
  return interpretSmt(res, u, g)
}

const checkBoolGuard = async (u: StateUpd, g: Guard, opts: ReactTreeDeepOptions, ruleId: string) => {
  if (u.kind !== "bool-const" && u.kind !== "bool-not") return undefined
  const b = g.op === "truthy" || g.op === "falsy" ? true : g.rhs?.kind === "bool" ? g.rhs.value : undefined
  if (b === undefined) return undefined
  const nextExpr = u.kind === "bool-const" ? (u.value ? "true" : "false") : "(not x0)"
  const res = await runZ3Smt2(
    `(set-logic QF_UF)\n(declare-const x0 Bool)\n(declare-const x1 Bool)\n(assert ${boolCmp(g.op, "x0", b)})\n(assert (= x1 ${nextExpr}))\n; @goal\n(assert ${boolCmp(g.op, "x1", b)})\n(check-sat)`,
    buildSmtOpts("QF_UF", ruleId, opts)
  )
  return interpretSmt(res, u, g)
}

const interpretSmt = (res: Awaited<ReturnType<typeof runZ3Smt2>>, u: StateUpd, g: Guard) => {
  const desc = fmtGuardDesc(g)
  if (res.status === "unsat")
    return { diverges: false, level: "smt-proved" as const, ...(res.receipt ? { receipt: res.receipt } : {}), reason: `guard falsified after 1 transition (${desc})` }
  if (res.status === "sat")
    return {
      diverges: true,
      level: "smt-proved" as const,
      ...(res.receipt ? { receipt: res.receipt } : {}),
      reason: `guard remains satisfiable across consecutive ticks (${desc} -> ${u.field})`,
    }
  return undefined
}

const checkGuard = (u: StateUpd, g: Guard, opts: ReactTreeDeepOptions, ruleId: string) => {
  if (isIntUpd(u)) return checkNumericGuard(u, g, opts, ruleId)
  if (isStrUpd(u)) return checkStringGuard(u, g, opts, ruleId)
  return checkBoolGuard(u, g, opts, ruleId)
}

/** Decide whether a strongly connected component of state/effect/prop edges diverges or terminates. */
export const checkScc = async (es: readonly Edge[], opts: ReactTreeDeepOptions, ruleId: string) => {
  const noDeps = es.some((e) => (e.kind === "effect-write" && !e.hasDeps && !e.bounded) || e.kind === "render-write")
  if (noDeps) return { diverges: true, level: "static-ir-proved" as const, reason: "unguarded render or dep-less effect cycle" }
  const effWrites = es.filter((e) => e.kind === "effect-write")
  const hasGuardedOther = (target: Edge): boolean => effWrites.some((o) => o !== target && o.fresh && !o.bailout && findGuardMatches(o).length === 0)
  for (const e of effWrites) {
    const matches = findGuardMatches(e)
    if (matches.length === 0) continue
    let firstSat: Awaited<ReturnType<typeof checkGuard>>
    let unsat: Awaited<ReturnType<typeof checkGuard>>
    for (const [u, g] of matches) {
      const smt = await checkGuard(u, g, opts, ruleId)
      if (!smt) continue
      if (!smt.diverges) {
        unsat = smt
        break
      }
      firstSat ??= smt
    }
    if (unsat) {
      if (!hasGuardedOther(e)) return unsat
      continue
    }
    if (firstSat) return firstSat
  }
  if (es.some((e) => e.fresh && !e.bailout))
    return { diverges: true, level: "static-ir-proved" as const, reason: "fresh object/array/closure allocation breaks Object.is bailout every commit" }
  return { diverges: false, level: "static-ir-proved" as const, reason: "no unguarded fresh allocation or persistent numeric/string/boolean guard detected" }
}
