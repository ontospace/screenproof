// Unconstrained symbolic Z3 QF_FP (IEEE-754 Float64, RNE) verifier and refuter for TypeScript number contracts.
import { computeDigest } from "../../receipt"
import type { VcCache } from "../cache"
import { runZ3Smt2 } from "../smt"
import type { ContractFinding, IrExpr, IrFunction, IrStmt } from "./types"

const FP_SORT = "(_ FloatingPoint 11 53)"
const f64Buf = new ArrayBuffer(8)
const f64View = new DataView(f64Buf)
const MIN_SAFE_INT_SMT = "(-9007199254740991)"
const MAX_SAFE_INT_SMT = "9007199254740991"

/** Encode a JS IEEE-754 Float64 as an exact SMT-LIB2 `(_ FloatingPoint 11 53)` literal. */
const encodeFloat64Smt = (n: number): string => {
  if (Number.isNaN(n)) return "(_ NaN 11 53)"
  if (n === Number.POSITIVE_INFINITY) return "(_ +oo 11 53)"
  if (n === Number.NEGATIVE_INFINITY) return "(_ -oo 11 53)"
  if (n === 0) return Object.is(n, -0) ? "(_ -zero 11 53)" : "(_ +zero 11 53)"
  f64View.setFloat64(0, n, false)
  const bits = f64View.getBigUint64(0, false)
  const sign = (bits >> 63n) & 1n
  const exp = ((bits >> 52n) & 0x7ffn).toString(2).padStart(11, "0")
  const man = (bits & 0xfffffffffffffn).toString(16).padStart(13, "0")
  return `(fp #b${sign} #b${exp} #x${man})`
}

const MIN_SAFE_INT_FP = encodeFloat64Smt(-9007199254740991)
const MAX_SAFE_INT_FP = encodeFloat64Smt(9007199254740991)

const parseBitVec = (tok: string): bigint | undefined => {
  if (tok.startsWith("#b")) return BigInt(`0b${tok.slice(2)}`)
  if (tok.startsWith("#x")) return BigInt(`0x${tok.slice(2)}`)
  return undefined
}

/** Decode an SMT-LIB2 Float64 literal back to a readable JS number string. */
const decodeFloat64Smt = (raw: string): string => {
  const s = raw.replace(/\s+/g, " ").trim()
  if (/^(?:true|false)$/i.test(s)) return s.toLowerCase()
  if (s.includes("NaN")) return "NaN"
  if (s.includes("+oo")) return "Infinity"
  if (s.includes("-oo")) return "-Infinity"
  if (s.includes("-zero")) return "-0"
  if (s.includes("+zero")) return "0"
  const m = /\(fp\s+(#[bx][0-9a-fA-F]+)\s+(#[bx][0-9a-fA-F]+)\s+(#[bx][0-9a-fA-F]+)\)/.exec(s)
  if (m === null) return s
  const sign = parseBitVec(m[1]!)
  const exp = parseBitVec(m[2]!)
  const man = parseBitVec(m[3]!)
  if (sign === undefined || exp === undefined || man === undefined) return s
  const bits = (sign << 63n) | (exp << 52n) | man
  f64View.setBigUint64(0, bits, false)
  const val = f64View.getFloat64(0, false)
  return Object.is(val, -0) ? "-0" : String(val)
}

interface FpCtx {
  readonly numVars: ReadonlySet<string>
  readonly boolVars: ReadonlySet<string>
  readonly resultExpr?: string
}

const encBool = (e: IrExpr, ctx: FpCtx): string | undefined => {
  if (e.kind === "bool") return e.value ? "true" : "false"
  if (e.kind === "var" && ctx.boolVars.has(e.name)) return `fpv_${e.name}`
  if (e.kind === "result" && ctx.resultExpr !== undefined) return ctx.resultExpr
  if (e.kind === "unop" && e.op === "!") {
    const x = encBool(e.expr, ctx)
    return x !== undefined ? `(not ${x})` : undefined
  }
  if (e.kind === "call" && e.name === "IsSafeInt" && e.args.length === 1) {
    const arg = encNum(e.args[0]!, ctx)
    if (arg === undefined) return undefined
    return `(and (fp.geq ${arg} ${MIN_SAFE_INT_FP}) (fp.leq ${arg} ${MAX_SAFE_INT_FP}) (fp.eq ${arg} (fp.roundToIntegral RTZ ${arg})))`
  }
  if (e.kind === "binop") {
    if (e.op === "&&" || e.op === "||" || e.op === "==>" || e.op === "<==>") {
      const l = encBool(e.left, ctx)
      const r = encBool(e.right, ctx)
      if (l === undefined || r === undefined) return undefined
      const op = e.op === "&&" ? "and" : e.op === "||" ? "or" : e.op === "==>" ? "=>" : "="
      return `(${op} ${l} ${r})`
    }
    if (e.op === "==" || e.op === "!=" || e.op === "<" || e.op === "<=" || e.op === ">" || e.op === ">=") {
      const lf = encNum(e.left, ctx)
      const rf = encNum(e.right, ctx)
      if (lf !== undefined && rf !== undefined) {
        if (e.op === "==") return `(fp.eq ${lf} ${rf})`
        if (e.op === "!=") return `(not (fp.eq ${lf} ${rf}))`
        const op = e.op === "<" ? "fp.lt" : e.op === "<=" ? "fp.leq" : e.op === ">" ? "fp.gt" : "fp.geq"
        return `(${op} ${lf} ${rf})`
      }
      if (e.op === "==" || e.op === "!=") {
        const lb = encBool(e.left, ctx)
        const rb = encBool(e.right, ctx)
        if (lb !== undefined && rb !== undefined) return e.op === "==" ? `(= ${lb} ${rb})` : `(not (= ${lb} ${rb}))`
      }
    }
  }
  if (e.kind === "ternary") {
    const c = encBool(e.cond, ctx)
    const t = encBool(e.thenExpr, ctx)
    const f = encBool(e.elseExpr, ctx)
    return c !== undefined && t !== undefined && f !== undefined ? `(ite ${c} ${t} ${f})` : undefined
  }
  return undefined
}

const encNum = (e: IrExpr, ctx: FpCtx): string | undefined => {
  switch (e.kind) {
    case "int":
    case "real":
      return encodeFloat64Smt(e.value)
    case "result":
      return ctx.resultExpr
    case "var":
      return ctx.numVars.has(e.name) ? `fpv_${e.name}` : undefined
    case "unop": {
      if (e.op !== "-") return undefined
      const x = encNum(e.expr, ctx)
      return x !== undefined ? `(fp.neg ${x})` : undefined
    }
    case "binop": {
      const l = encNum(e.left, ctx)
      const r = encNum(e.right, ctx)
      if (l === undefined || r === undefined) return undefined
      const op = e.op === "+" ? "fp.add" : e.op === "-" ? "fp.sub" : e.op === "*" ? "fp.mul" : e.op === "/" ? "fp.div" : undefined
      return op !== undefined ? `(${op} RNE ${l} ${r})` : undefined
    }
    case "call": {
      if (e.args.length !== 1) return undefined
      const a0 = encNum(e.args[0]!, ctx)
      if (a0 === undefined) return undefined
      if (e.name === "MathFloor") return `(fp.roundToIntegral RTN ${a0})`
      if (e.name === "MathCeil") return `(fp.roundToIntegral RTP ${a0})`
      if (e.name === "MathTrunc") return `(fp.roundToIntegral RTZ ${a0})`
      if (e.name === "MathAbs") return `(fp.abs ${a0})`
      if (e.name === "MathSqrt") return `(fp.sqrt RNE ${a0})`
      return undefined
    }
    case "ternary": {
      const c = encBool(e.cond, ctx)
      const t = encNum(e.thenExpr, ctx)
      const f = encNum(e.elseExpr, ctx)
      return c !== undefined && t !== undefined && f !== undefined ? `(ite ${c} ${t} ${f})` : undefined
    }
    default:
      return undefined
  }
}

const substSimple = (e: IrExpr, env: ReadonlyMap<string, IrExpr>): IrExpr => {
  if (env.size === 0) return e
  if (e.kind === "var") return env.get(e.name) ?? e
  if (e.kind === "unop") return { ...e, expr: substSimple(e.expr, env) }
  if (e.kind === "binop") return { ...e, left: substSimple(e.left, env), right: substSimple(e.right, env) }
  if (e.kind === "call") return { ...e, args: e.args.map((a) => substSimple(a, env)) }
  if (e.kind === "ternary") return { ...e, cond: substSimple(e.cond, env), thenExpr: substSimple(e.thenExpr, env), elseExpr: substSimple(e.elseExpr, env) }
  return e
}

const extractPureReturn = (stmts: readonly IrStmt[], env: ReadonlyMap<string, IrExpr>): IrExpr | undefined => {
  if (stmts.length === 0) return undefined
  const [first, ...rest] = stmts
  if (first!.kind === "varDecl" && !first!.mutable && first!.init !== undefined) {
    const next = new Map(env)
    next.set(first!.name, substSimple(first!.init, env))
    return extractPureReturn(rest, next)
  }
  if (first!.kind === "return" && first!.value !== undefined) return substSimple(first!.value, env)
  if (first!.kind === "if") {
    const t = extractPureReturn(first!.thenBranch, env)
    const e = extractPureReturn(first!.elseBranch && first!.elseBranch.length > 0 ? first!.elseBranch : rest, env)
    if (t === undefined || e === undefined) return undefined
    return { kind: "ternary", cond: substSimple(first!.cond, env), thenExpr: t, elseExpr: e }
  }
  return undefined
}

const skipWs = (s: string, i: number): number => {
  let idx = i
  while (idx < s.length && /\s/.test(s[idx]!)) idx += 1
  return idx
}

const readSexpForm = (s: string, start: number): { readonly text: string; readonly end: number } | undefined => {
  const i = skipWs(s, start)
  if (i >= s.length) return undefined
  if (s[i] !== "(") {
    let j = i
    while (j < s.length && !/[\s()]/.test(s[j]!)) j += 1
    return { text: s.slice(i, j), end: j }
  }
  let depth = 0
  let j = i
  while (j < s.length) {
    if (s[j] === "(") depth += 1
    else if (s[j] === ")") {
      depth -= 1
      if (depth === 0) return { text: s.slice(i, j + 1), end: j + 1 }
    }
    j += 1
  }
  return undefined
}

const parseModelBindings = (model: string, params: readonly string[]): string | undefined => {
  const map = new Map<string, string>()
  const headRe = /\(define-fun\s+(fpv_[A-Za-z0-9_]+|fp_result)\s+/g
  let m: RegExpExecArray | null
  while ((m = headRe.exec(model)) !== null) {
    const sym = m[1]!
    const argsForm = readSexpForm(model, m.index + m[0].length)
    if (argsForm === undefined) continue
    const sortForm = readSexpForm(model, argsForm.end)
    if (sortForm === undefined) continue
    const valForm = readSexpForm(model, sortForm.end)
    if (valForm === undefined) continue
    map.set(sym, decodeFloat64Smt(valForm.text))
  }
  const parts: string[] = []
  for (const p of params) {
    const v = map.get(`fpv_${p}`)
    if (v !== undefined) parts.push(`${p} = ${v}`)
  }
  return parts.length > 0 ? parts.join(", ") : undefined
}

const buildDeclLines = (fn: IrFunction): string[] => {
  const lines = ["(set-logic QF_FP)"]
  for (const p of fn.params) {
    const sort = p.type.kind === "prim" && p.type.name === "bool" ? "Bool" : FP_SORT
    lines.push(`(declare-const fpv_${p.name} ${sort})`)
  }
  return lines
}

const buildSymbolicFpQuery = (fn: IrFunction, reqs: readonly string[], ens: readonly string[], resultEnc: string): string => {
  const lines = buildDeclLines(fn)
  lines.push(`(declare-const fp_result ${fn.returnType.kind === "prim" && fn.returnType.name === "bool" ? "Bool" : FP_SORT})`)
  lines.push(`(assert (= fp_result ${resultEnc}))`)
  for (const r of reqs) lines.push(`(assert ${r})`)
  const post = ens.length === 1 ? ens[0]! : `(and ${ens.join(" ")})`
  lines.push(`(assert (not ${post}))`)
  lines.push("(check-sat)", "(get-model)")
  return lines.join("\n")
}

const buildPrecondSatQuery = (fn: IrFunction, reqs: readonly string[]): string => {
  const lines = buildDeclLines(fn)
  for (const r of reqs) lines.push(`(assert ${r})`)
  lines.push("(check-sat)")
  return lines.join("\n")
}

export type FpProbeVerdict = "proved" | "refuted" | "inconclusive"

export interface FpProbeOutcome {
  readonly functionName: string
  readonly filePath: string
  readonly line: number
  readonly verdict: FpProbeVerdict
  readonly counterexample?: string
  readonly reason?: string
  readonly finding?: ContractFinding
  readonly queryDigest?: string
  readonly assertionCount?: number
}

export interface FpProbeOptions {
  readonly z3Path?: string
  readonly cache?: VcCache
  readonly signal?: AbortSignal
  readonly timeoutMs?: number
}

const makeInconclusive = (fn: IrFunction, reason: string): FpProbeOutcome => ({
  functionName: fn.name,
  filePath: fn.filePath,
  line: fn.line,
  verdict: "inconclusive",
  reason,
  finding: {
    ruleId: "ts/contract-error",
    severity: "inconclusive",
    message: `Cannot soundly verify "${fn.name}" under IEEE-754 Float64 semantics: ${reason}`,
    filePath: fn.filePath,
    line: fn.line,
    column: 1,
    functionName: fn.name,
  },
})

/** Run unconstrained symbolic Z3 `QF_FP` IEEE-754 Float64 verification on float-flagged contract functions. */
export const probeFloat64Contracts = async (fns: readonly IrFunction[], opts: FpProbeOptions = {}): Promise<readonly FpProbeOutcome[]> => {
  const outcomes: FpProbeOutcome[] = []
  const runOpts = {
    logic: "QF_FP",
    ruleId: "ts-dafny/fp-probe",
    skipVacuityCheck: true,
    ...(opts.timeoutMs !== undefined ? { timeoutMs: opts.timeoutMs } : {}),
    ...(opts.z3Path !== undefined ? { z3Path: opts.z3Path } : {}),
    ...(opts.cache !== undefined ? { cache: opts.cache } : {}),
    ...(opts.signal !== undefined ? { signal: opts.signal } : {}),
  }
  for (const fn of fns) {
    if (fn.ensures.length === 0) continue
    const numParams = fn.params.filter((p) => p.type.kind === "prim" && (p.type.name === "int" || p.type.name === "real")).map((p) => p.name)
    const boolParams = fn.params.filter((p) => p.type.kind === "prim" && p.type.name === "bool").map((p) => p.name)
    if (numParams.length === 0 || numParams.length + boolParams.length !== fn.params.length) {
      outcomes.push(makeInconclusive(fn, "unsupported parameter types for symbolic QF_FP encoding."))
      continue
    }
    const bodyIr = fn.bodyExpr ?? extractPureReturn(fn.body, new Map())
    if (bodyIr === undefined) {
      outcomes.push(makeInconclusive(fn, "function body is outside the pure symbolic QF_FP fragment."))
      continue
    }
    const baseCtx: FpCtx = { numVars: new Set(numParams), boolVars: new Set(boolParams) }
    const isBoolRet = fn.returnType.kind === "prim" && fn.returnType.name === "bool"
    const resEnc = isBoolRet ? encBool(bodyIr, baseCtx) : encNum(bodyIr, baseCtx)
    if (resEnc === undefined) {
      outcomes.push(makeInconclusive(fn, "function body expression is outside the symbolic QF_FP fragment."))
      continue
    }
    const postCtx: FpCtx = { ...baseCtx, resultExpr: "fp_result" }
    const reqEnc = fn.requires.map((r) => encBool(r, baseCtx))
    const ensEnc = fn.ensures.map((e) => encBool(e, postCtx))
    if (reqEnc.some((x) => x === undefined) || ensEnc.some((x) => x === undefined)) {
      outcomes.push(makeInconclusive(fn, "contract expression is outside the symbolic QF_FP fragment."))
      continue
    }

    const reqList = reqEnc as string[]
    const ensList = ensEnc as string[]
    const smt2 = buildSymbolicFpQuery(fn, reqList, ensList, resEnc)
    const res = await runZ3Smt2(smt2, runOpts)
    if (res.status === "sat") {
      const bindings = res.model
        ? parseModelBindings(
            res.model,
            fn.params.map((p) => p.name)
          )
        : undefined
      const ensText = fn.ensuresText?.length ? ` ensures ${fn.ensuresText.join(" && ")}` : ""
      const ceText = bindings !== undefined ? ` (IEEE-754 Float64 counterexample: ${bindings})` : ""
      const message = `Contract violated in ${fn.name} under IEEE-754 Float64 semantics:${ensText}${ceText}`
      outcomes.push({
        functionName: fn.name,
        filePath: fn.filePath,
        line: fn.line,
        verdict: "refuted",
        ...(bindings !== undefined ? { counterexample: bindings } : {}),
        reason: message,
        finding: {
          ruleId: "ts/contract-violation",
          severity: "error",
          message,
          filePath: fn.filePath,
          line: fn.line,
          column: 1,
          functionName: fn.name,
          ...(bindings !== undefined ? { counterexample: bindings } : {}),
        },
      })
      continue
    }
    if (res.status === "unsat") {
      if (reqList.length > 0) {
        const preRes = await runZ3Smt2(buildPrecondSatQuery(fn, reqList), runOpts)
        if (preRes.status === "unsat") {
          outcomes.push(
            makeInconclusive(fn, `vacuous contract rejected: preconditions are unsatisfiable (range outside [${MIN_SAFE_INT_SMT}, ${MAX_SAFE_INT_SMT}] or contradictory).`)
          )
          continue
        }
        if (preRes.status !== "sat") {
          outcomes.push(makeInconclusive(fn, preRes.reason ?? `precondition satisfiability check returned ${preRes.status}.`))
          continue
        }
      }
      outcomes.push({
        functionName: fn.name,
        filePath: fn.filePath,
        line: fn.line,
        verdict: "proved",
        queryDigest: computeDigest(smt2),
        assertionCount: Math.max(1, res.assertionCount),
      })
      continue
    }
    outcomes.push(makeInconclusive(fn, res.reason ?? `Z3 QF_FP returned ${res.status}.`))
  }
  return outcomes
}
