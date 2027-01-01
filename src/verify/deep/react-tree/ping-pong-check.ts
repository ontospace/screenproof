// Graph edge types and Z3 QF_LIA/QF_S/QF_UF joint SCC termination checks for inter-component ping-pong verification.
import { runZ3Smt2 } from "../../smt"
import { buildSmtOpts, type ReactTreeDeepOptions } from "./index"
import type { Guard, StateUpd } from "./ping-pong-helpers"
import {
  boolCmp,
  checkBailoutFixedPoint,
  checkGuard,
  fieldTail,
  intCmpTerm,
  isBoolUpd,
  isIntUpd,
  isInvariantSym,
  isStrUpd,
  mkSymEnv,
  smtInt,
  smtStr,
  strCmp,
  type JointSort,
  type SmtVerdict,
} from "./ping-pong-smt"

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
  bailoutFields?: readonly string[]
  spreadSrc?: string
  bounded?: boolean
  upds: readonly StateUpd[]
  effectLocals?: ReadonlySet<string>
}

export type Write = Meta & { target: string; kind: "state" | "cb" | "ctx" | "store"; scope?: string; phase: "render" | "useEffect" | "useLayoutEffect" }
export type Edge = Meta & { from: string; to: string; kind: "effect-write" | "render-write" | "prop-flow" | "callback-write"; component: string }
export type JsxEdge = {
  child: string
  file: string
  line: number
  props: readonly (readonly [string, string | undefined, boolean, string | undefined])[]
  cbs: readonly (readonly [string, string | undefined, boolean, string | undefined, boolean, readonly string[] | undefined])[]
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
  memoDeps?: ReadonlyMap<string, readonly string[]>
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

const isCompatible = (u: StateUpd, g: Guard): boolean => {
  if (isIntUpd(u)) return g.transform === undefined && (g.op === "truthy" || g.op === "falsy" || g.rhs?.kind === "int" || g.rhs?.kind === "sym")
  if (isBoolUpd(u)) return g.transform === undefined && (g.op === "truthy" || g.op === "falsy" || g.rhs?.kind === "bool")
  if (isStrUpd(u)) {
    if (g.transform === "len" || g.transform === "trimLen") return g.op === "truthy" || g.op === "falsy" || g.rhs?.kind === "int"
    return g.op === "truthy" || g.op === "falsy" || g.rhs?.kind === "str"
  }
  return false
}

const canonicalFieldOf = (e: Edge, u: StateUpd, canonicalTo: (to: string) => string): string =>
  u.field.includes(".") ? fieldTail(u.field) : (canonicalTo(e.to).split(":").pop() ?? fieldTail(u.field))

const findGuardMatches = (e: Edge, uOverride?: StateUpd, canonicalField?: string, canonicalFromField?: string): readonly (readonly [StateUpd, Guard])[] => {
  const out: (readonly [StateUpd, Guard])[] = []
  const upds = uOverride !== undefined ? [uOverride] : e.upds
  for (const u of upds) {
    const fieldName = fieldTail(u.field)
    const exact = e.guards.filter((g) => isCompatible(u, g) && (g.lhs === u.field || g.lhs === fieldName || g.lhs.endsWith(`.${fieldName}`)))
    for (const g of exact) out.push([u, g])
    if (exact.length > 0 || u.field.includes(".")) continue
    const stem = low0(u.field.replace(/^(?:on|set)/, "").replace(/(?:Change|Update|Changed)$/, ""))
    const fallback = e.guards.filter(
      (g) =>
        isCompatible(u, g) &&
        ((stem.length > 0 && g.lhs === stem) ||
          (canonicalField !== undefined && g.lhs === canonicalField) ||
          (canonicalFromField !== undefined && g.lhs === canonicalFromField) ||
          (e.deps.length === 1 && e.deps[0] === g.lhs))
    )
    for (const g of fallback) out.push([u, g])
  }
  return out
}

const parseModelStates = (model: string | undefined, sort: JointSort, count: number): string[] | undefined => {
  if (!model) return undefined
  const found = new Map<number, string>()
  const re =
    sort === "Int"
      ? /\(define-fun\s+x(\d+)\s*\(\s*\)\s*Int\s+(?:\(\s*-\s+(\d+)\s*\)|(\d+))\s*\)/g
      : sort === "Bool"
        ? /\(define-fun\s+x(\d+)\s*\(\s*\)\s*Bool\s+(true|false)\s*\)/g
        : /\(define-fun\s+x(\d+)\s*\(\s*\)\s*String\s+"((?:[^"]|"")*)"\s*\)/g
  for (let m = re.exec(model); m !== null; m = re.exec(model)) {
    const [, idx, g2, g3] = m
    if (idx === undefined) continue
    const val = sort === "Int" ? (g2 !== undefined ? `-${g2}` : g3) : sort === "Bool" ? g2 : g2 !== undefined ? JSON.stringify(g2.replace(/""/g, '"')) : undefined
    if (val !== undefined) found.set(Number(idx), val)
  }
  const vals: string[] = []
  for (let i = 0; i < count; i += 1) {
    const v = found.get(i)
    if (v === undefined) return undefined
    vals.push(v)
  }
  return vals
}

const formatLasso = (vals: readonly string[] | undefined): string => {
  if (!vals) return "cycle repeats"
  for (let k = 2; k < vals.length; k += 1) {
    for (let j = 0; j < k - 1; j += 1) {
      if (vals[k] === vals[j] && vals.slice(j, k).every((v, idx) => v !== vals[j + idx + 1])) return vals.slice(j, k + 1).join(" -> ")
    }
  }
  return vals.join(" -> ")
}

const encodeJointTransition = (
  u: StateUpd,
  gs: readonly Guard[],
  sort: JointSort,
  x0: string,
  x1: string,
  env: ReturnType<typeof mkSymEnv>,
  edge: Edge,
  writtenTargets: ReadonlySet<string>
): string | undefined => {
  const parts: string[] = []
  for (const g of gs) {
    if (sort === "Int") {
      if (g.rhs?.kind === "sym" && !isInvariantSym(g.rhs.name, edge, writtenTargets)) return undefined
      const b = g.op === "truthy" || g.op === "falsy" ? "0" : g.rhs?.kind === "int" ? smtInt(g.rhs.value) : g.rhs?.kind === "sym" ? env.sym(g.rhs.name) : undefined
      if (b === undefined) return undefined
      parts.push(intCmpTerm(g.op, x0, b))
    } else if (sort === "Bool") {
      const b = g.op === "truthy" || g.op === "falsy" ? true : g.rhs?.kind === "bool" ? g.rhs.value : undefined
      if (b === undefined) return undefined
      parts.push(boolCmp(g.op, x0, b))
    } else {
      if (g.transform !== undefined) return undefined
      const b = g.op === "truthy" || g.op === "falsy" ? "" : g.rhs?.kind === "str" ? g.rhs.value : undefined
      if (b === undefined) return undefined
      parts.push(strCmp(g.op, x0, b))
    }
  }
  if (sort === "Int") {
    if (!isIntUpd(u)) return undefined
    if (u.kind === "int-sym" && !isInvariantSym(u.name, edge, writtenTargets)) return undefined
    const next = u.kind === "int-const" ? smtInt(u.value) : u.kind === "int-sym" ? env.sym(u.name) : `(+ ${x0} ${smtInt(u.value)})`
    parts.push(`(= ${x1} ${next})`)
  } else if (sort === "Bool") {
    if (!isBoolUpd(u)) return undefined
    parts.push(`(= ${x1} ${u.kind === "bool-const" ? (u.value ? "true" : "false") : `(not ${x0})`})`)
  } else {
    if (u.kind === "str-const") parts.push(`(= ${x1} ${smtStr(u.value)})`)
    else if (u.kind === "str-append") parts.push(`(= ${x1} (str.++ ${x0} ${smtStr(u.value)}))`)
    else if (u.kind === "str-prepend") parts.push(`(= ${x1} (str.++ ${smtStr(u.value)} ${x0}))`)
    else return undefined
  }
  return parts.length === 1 ? parts[0] : `(and ${parts.join(" ")})`
}

const buildStrictLassoPairs = (steps: number): string[] => {
  const pairs: string[] = []
  for (let k = 2; k <= steps; k += 1) {
    for (let j = 0; j < k - 1; j += 1) {
      const changed: string[] = []
      for (let i = j; i < k; i += 1) changed.push(`(not (= x${i + 1} x${i}))`)
      pairs.push(`(and (= x${k} x${j}) ${changed.join(" ")})`)
    }
  }
  return pairs
}

type GroupEntry = { readonly edge: Edge; readonly upd: StateUpd; readonly fromField?: string }

const checkJointTransitions = async (field: string, entries: readonly GroupEntry[], opts: ReactTreeDeepOptions, ruleId: string, writtenTargets: ReadonlySet<string>) => {
  const items = entries.map(({ edge: e, upd: u, fromField }) => {
    const gs = findGuardMatches(e, u, u.field.includes(".") ? undefined : field, fromField)
      .filter(([mu]) => mu === u)
      .map(([, g]) => g)
    return e.guards.length > 0 && gs.length === 0 ? undefined : { e, u, gs }
  })
  if (items.some((x) => x === undefined)) return undefined
  const valid = items.filter((x): x is { e: Edge; u: StateUpd; gs: Guard[] } => x !== undefined)
  const sort: JointSort | undefined = valid.every((x) => isIntUpd(x.u))
    ? "Int"
    : valid.every((x) => isBoolUpd(x.u))
      ? "Bool"
      : valid.every((x) => isStrUpd(x.u))
        ? "String"
        : undefined
  if (!sort) return undefined
  const logic = sort === "Int" ? "QF_LIA" : sort === "Bool" ? "QF_UF" : "QF_S"
  const steps = Math.min(8, Math.max(4, valid.length + 2))
  const hasFresh = valid.some((x) => x.e.fresh && !x.e.bailout)
  const env = mkSymEnv()
  const stepClauses: string[] = []
  for (let i = 0; i < steps; i += 1) {
    const alts: string[] = []
    for (const item of valid) {
      const t = encodeJointTransition(item.u, item.gs, sort, `x${i}`, `x${i + 1}`, env, item.e, writtenTargets)
      if (!t) return undefined
      alts.push(t)
    }
    const base = alts.length === 1 ? (alts[0] ?? "true") : `(or ${alts.join(" ")})`
    stepClauses.push(hasFresh ? base : `(and ${base} (not (= x${i + 1} x${i})))`)
  }
  const lassoPairs = buildStrictLassoPairs(steps)
  for (let k = 2; k <= steps; k += 1) {
    const kDecls = [...Array.from({ length: k + 1 }, (_, i) => `(declare-const x${i} ${sort})`), ...env.decls()]
    const pre = stepClauses.slice(0, k - 1).map((s) => `(assert ${s})`)
    const kClause = stepClauses[k - 1]
    if (kClause === undefined) return undefined
    const kRes = await runZ3Smt2(
      [`(set-logic ${logic})`, ...kDecls, ...pre, "; @goal", `(assert ${kClause})`, "(check-sat)", "(get-model)"].join("\n"),
      buildSmtOpts(logic, ruleId, opts)
    )
    if (kRes.status === "unsat")
      return {
        diverges: false,
        level: "smt-proved" as const,
        ...(kRes.receipt ? { receipt: kRes.receipt } : {}),
        reason: `joint SCC terminates in at most ${k - 1} transitions (${field})`,
      }
    if (kRes.status !== "sat") return undefined
  }
  const decls = [...Array.from({ length: steps + 1 }, (_, i) => `(declare-const x${i} ${sort})`), ...env.decls()]
  const lassoQuery = [`(set-logic ${logic})`, ...decls, ...stepClauses.map((s) => `(assert ${s})`), `(assert (or ${lassoPairs.join(" ")}))`, "(check-sat)", "(get-model)"].join(
    "\n"
  )
  const lassoRes = await runZ3Smt2(lassoQuery, buildSmtOpts(logic, ruleId, opts))
  if (lassoRes.status === "sat")
    return { diverges: true, level: "smt-proved" as const, reason: `joint SCC cycle detected (${field}: ${formatLasso(parseModelStates(lassoRes.model, sort, steps + 1))})` }
  return undefined
}

/** Prove that a non-fresh whole-value write (`set(c)`, `set(p)`, `set(!x)`) stops changing state, so repeating it is not a cycle. */
const primitiveFixedPoint = async (e: Edge, opts: ReactTreeDeepOptions, ruleId: string, writtenTargets: ReadonlySet<string>): Promise<SmtVerdict | undefined> => {
  const u = e.upds.length === 1 ? e.upds[0] : undefined
  if (e.fresh || u === undefined || u.field.includes(".")) return undefined
  return checkBailoutFixedPoint(u, opts, ruleId, e, writtenTargets)
}

/** Decide whether a strongly connected component of state/effect/prop edges diverges or terminates. */
export const checkScc = async (es: readonly Edge[], opts: ReactTreeDeepOptions, ruleId: string) => {
  if (es.some((e) => e.kind === "render-write")) return { diverges: true, level: "static-ir-proved" as const, reason: "unguarded render-phase state update cycle" }
  const effWrites = es.filter((e) => e.kind === "effect-write")
  const cbTarget = new Map<string, string | null>()
  const cbBailout = new Map<string, readonly string[]>()
  const propSrc = new Map<string, string | null>()
  const setUnique = (m: Map<string, string | null>, k: string, v: string): void => {
    const prev = m.get(k)
    m.set(k, prev === undefined || prev === v ? v : null)
  }
  for (const e of es) {
    if (e.kind === "callback-write") {
      setUnique(cbTarget, e.from, e.to)
      if (e.bailoutFields && e.bailoutFields.length > 0) cbBailout.set(e.from, e.bailoutFields)
    } else if (e.kind === "prop-flow") {
      setUnique(propSrc, e.to, e.from)
    }
  }
  const canonicalTo = (to: string): string => cbTarget.get(to) ?? to
  const canonicalFrom = (from: string): string | undefined => {
    let cur = from
    const seen = new Set<string>()
    while (!seen.has(cur)) {
      seen.add(cur)
      const prev = propSrc.get(cur)
      if (prev === null) return undefined
      if (prev === undefined) break
      cur = prev
    }
    return cur
  }
  const writtenTargets = new Set<string>()
  for (const e of effWrites) {
    const tail = canonicalTo(e.to).split(":").pop()
    if (tail) writtenTargets.add(tail)
    for (const u of e.upds) if (u.field.includes(".") && tail) writtenTargets.add(`${tail}.${fieldTail(u.field)}`)
  }
  for (const e of effWrites) {
    if (e.hasDeps || e.bounded) continue
    const fp = await primitiveFixedPoint(e, opts, ruleId, writtenTargets)
    if (fp === undefined || fp.diverges) return { diverges: true, level: "static-ir-proved" as const, reason: "dep-less effect writes a changing value on every commit" }
  }
  const groups = new Map<string, { field: string; entries: GroupEntry[] }>()
  const multiEdgeTos = new Set<string>()
  let allSafe = effWrites.length > 0
  for (const e of effWrites) {
    if (e.upds.length === 0) {
      allSafe = false
      continue
    }
    const targetNode = canonicalTo(e.to)
    const fromField = canonicalFrom(e.from) === targetNode ? e.from.split(":").pop() : undefined
    for (const u of e.upds) {
      const field = canonicalFieldOf(e, u, canonicalTo)
      const key = `${targetNode}#${field}`
      let grp = groups.get(key)
      if (!grp) groups.set(key, (grp = { field, entries: [] }))
      if (!grp.entries.some((x) => x.edge === e && x.upd === u)) grp.entries.push({ edge: e, upd: u, ...(fromField !== undefined ? { fromField } : {}) })
      if (grp.entries.length >= 2) multiEdgeTos.add(targetNode)
    }
  }
  const bailoutSafeEdges = new Set<Edge>()
  let safeVerdict: SmtVerdict | undefined
  for (const grp of groups.values()) {
    if (grp.entries.length >= 2) {
      const joint = await checkJointTransitions(grp.field, grp.entries, opts, ruleId, writtenTargets)
      if (joint?.diverges) return joint
      if (joint) {
        safeVerdict = joint
        continue
      }
      allSafe = false
      for (const { edge: e, upd: eu, fromField } of grp.entries)
        for (const [u, g] of findGuardMatches(e, eu, eu.field.includes(".") ? undefined : grp.field, fromField)) {
          const smt = await checkGuard(u, g, opts, ruleId, e, writtenTargets)
          if (smt?.diverges) return smt
        }
      continue
    }
    const firstEntry = grp.entries[0]
    const e = firstEntry?.edge
    if (firstEntry === undefined || e === undefined || bailoutSafeEdges.has(e)) continue
    const matches = findGuardMatches(e, firstEntry.upd, firstEntry.upd.field.includes(".") ? undefined : grp.field, firstEntry.fromField)
    let firstSat: Awaited<ReturnType<typeof checkGuard>>
    let unsat: Awaited<ReturnType<typeof checkGuard>>
    for (const [u, g] of matches) {
      const smt = await checkGuard(u, g, opts, ruleId, e, writtenTargets)
      if (!smt) continue
      if (!smt.diverges) {
        unsat = smt
        break
      }
      firstSat ??= smt
    }
    if (unsat) {
      safeVerdict = unsat
      continue
    }
    const bFields = !multiEdgeTos.has(canonicalTo(e.to)) ? cbBailout.get(e.to) : undefined
    if (bFields) {
      const preservesOthers = e.spreadSrc !== undefined && e.from.endsWith(`:${e.spreadSrc}`)
      let bOk = true
      let bSat: Awaited<ReturnType<typeof checkBailoutFixedPoint>>
      let bUnsat: Awaited<ReturnType<typeof checkBailoutFixedPoint>>
      for (const bf of bFields) {
        const bu = e.upds.find((x) => fieldTail(x.field) === bf)
        if (!bu) {
          if (!preservesOthers) bOk = false
          continue
        }
        const bv = await checkBailoutFixedPoint(bu, opts, ruleId, e, writtenTargets)
        if (!bv) bOk = false
        else if (bv.diverges) {
          bOk = false
          bSat ??= bv
        } else bUnsat = bv
      }
      if (bOk && bUnsat) {
        bailoutSafeEdges.add(e)
        safeVerdict = bUnsat
        continue
      }
      if (bSat) return bSat
    }
    if (firstSat) return firstSat
    const fp = matches.length === 0 ? await primitiveFixedPoint(e, opts, ruleId, writtenTargets) : undefined
    if (fp !== undefined && !fp.diverges) {
      safeVerdict = fp
      continue
    }
    allSafe = false
  }
  if (allSafe && safeVerdict) return safeVerdict
  if (es.some((e) => e.fresh && !e.bailout))
    return { diverges: true, level: "static-ir-proved" as const, reason: "fresh object/array/closure allocation breaks Object.is bailout every commit" }
  return { diverges: false, level: "static-ir-proved" as const, reason: "no unguarded fresh allocation or persistent numeric/string/boolean guard detected" }
}
