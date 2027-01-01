// Z3 QF_S query builders and memoized witness synthesis helpers for HTTP SSRF and path traversal guards.
import type { ProofLevel } from "../../receipt"
import { unwrapExpr, type TsExpression, type TsModule } from "../../verify/ast-utils"
import type { VcCache } from "../../verify/cache"
import { runZ3Smt2, type SmtRunResult } from "../../verify/smt"

export type HttpGuardRuleId = "http/ssrf-url-bypass" | "http/path-traversal-bypass"

export interface WeakStringGuard {
  readonly kind: "startsWith" | "includes" | "endsWith" | "notIncludes"
  readonly value: string
}

export interface HttpGuardOptions {
  readonly skipSmt?: boolean
  readonly cache?: VcCache
  readonly timeoutMs?: number
  readonly signal?: AbortSignal
}

const escapeSmt = (s: string): string => s.replaceAll('"', '""')

const GUARD_SMT_OPS: Readonly<Record<WeakStringGuard["kind"], (v: string, lit: string) => string>> = {
  startsWith: (v, lit) => `(assert (str.prefixof "${lit}" ${v}))`,
  endsWith: (v, lit) => `(assert (str.suffixof "${lit}" ${v}))`,
  includes: (v, lit) => `(assert (str.contains ${v} "${lit}"))`,
  notIncludes: (v, lit) => `(assert (not (str.contains ${v} "${lit}")))`,
}

const guardClauseSmt = (v: string, g: WeakStringGuard): string => GUARD_SMT_OPS[g.kind](v, escapeSmt(g.value))

/** Extract a string variable assignment from a Z3 `(get-model)` output. */
export const extractSmtModelVar = (model: string | undefined, name: string): string | undefined => {
  if (model === undefined) return undefined
  const raw = model.match(new RegExp(`\\(define-fun\\s+${name}\\s+\\(\\)\\s+String\\s+"((?:""|[^"])*)"\\)`))?.[1]
  return raw?.replaceAll('""', '"')
}

const extractTrustedHost = (guards: readonly WeakStringGuard[]): string | undefined => {
  for (const g of guards) {
    if (g.kind !== "startsWith") continue
    const m = /^https?:\/\/([^/?#@:\s]+)\//.exec(g.value)
    if (m?.[1] !== undefined && m[1].length > 0) return m[1]
  }
  return undefined
}

// RFC 3986 printable ASCII authority characters excluding "/", "?", "#", whitespace, and quote.
const AUTH_CHAR_RE = '(re.union (re.range "!" "!") (re.range "$" ".") (re.range "0" ">") (re.range "@" "~"))'
const AUTH_START_RE = '(re.union (re.range "!" "!") (re.range "$" "-") (re.range "0" ">") (re.range "@" "~"))'
const REST_RE = '(re.union (str.to_re "") (re.++ (re.union (str.to_re "/") (str.to_re "?") (str.to_re "#")) (re.* (re.range " " "~"))))'

const guardRegexSmt = (g: WeakStringGuard): string => {
  const lit = `(str.to_re "${escapeSmt(g.value)}")`
  if (g.kind === "startsWith") return `(re.++ ${lit} (re.* re.allchar))`
  if (g.kind === "endsWith") return `(re.++ (re.* re.allchar) ${lit})`
  if (g.kind === "includes") return `(re.++ (re.* re.allchar) ${lit} (re.* re.allchar))`
  return `(re.comp (re.++ (re.* re.allchar) ${lit} (re.* re.allchar)))`
}

/** Build a single pure-regex QF_S SMT query seeking an attacker-controlled RFC 3986 URL authority bypassing weak string guards. */
export const buildSsrfSmt = (guards: readonly WeakStringGuard[]): string => {
  const isHttp = guards.some((g) => g.kind === "startsWith" && g.value.startsWith("http://"))
  const scheme = isHttp ? "http://" : "https://"
  const trustedHost = escapeSmt(extractTrustedHost(guards) ?? "trusted.example")
  const urlRe = `(re.++ (str.to_re "${scheme}") (re.diff (re.++ ${AUTH_START_RE} (re.* ${AUTH_CHAR_RE})) (str.to_re "${trustedHost}")) ${REST_RE})`
  const targetRe = guards.length === 0 ? urlRe : `(re.inter ${urlRe} ${guards.map(guardRegexSmt).join(" ")})`
  return ["(set-logic QF_S)", "(declare-const u String)", `(assert (str.in_re u ${targetRe}))`, "(check-sat)", "(get-model)"].join("\n")
}

/** Build a QF_S SMT query seeking a path escaping `base` despite weak prefix/contains guards. */
export const buildPathSmt = (base: string, guards: readonly WeakStringGuard[], usesResolve: boolean): string => {
  const b = escapeSmt(base.endsWith("/") ? base.slice(0, -1) : base)
  const esc = usesResolve ? `(assert (or (str.prefixof "${b}-secret/" p) (str.prefixof "/etc/" p)))` : `(assert (or (str.prefixof "${b}-secret/" p) (str.contains p "/../")))`
  return ["(set-logic QF_S)", "(declare-const p String)", esc, ...guards.map((g) => guardClauseSmt("p", g)), "(check-sat)", "(get-model)"].join("\n")
}

const optSmtFields = (opts: HttpGuardOptions): { readonly timeoutMs?: number; readonly cache?: VcCache; readonly signal?: AbortSignal } => ({
  ...(opts.timeoutMs !== undefined ? { timeoutMs: opts.timeoutMs } : {}),
  ...(opts.cache !== undefined ? { cache: opts.cache } : {}),
  ...(opts.signal !== undefined ? { signal: opts.signal } : {}),
})

export interface HttpGuardObligation {
  readonly ruleId: HttpGuardRuleId
  readonly file: string
  readonly line: number
  readonly symbol: string
  readonly safe: boolean
  readonly message: string
  readonly counterexample?: string
  readonly proofLevel?: ProofLevel
}

/** Run a QF_S SMT query with per-file memoization. */
export const runHttpGuardSmtMemo = async (smt2: string, ruleId: HttpGuardRuleId, memo: Map<string, SmtRunResult>, opts: HttpGuardOptions): Promise<SmtRunResult> => {
  const hit = memo.get(smt2)
  if (hit !== undefined) return hit
  const res = await runZ3Smt2(smt2, { logic: "QF_S", ruleId, ...optSmtFields(opts) })
  memo.set(smt2, res)
  return res
}

const polishSsrfWitness = (raw: string, guards: readonly WeakStringGuard[]): string => {
  const requiresQuestion = guards.some((g) => (g.kind === "includes" && g.value.includes("?")) || (g.kind === "endsWith" && g.value.endsWith("?")))
  if (!requiresQuestion && raw.endsWith("?")) return raw.slice(0, -1)
  return raw
}

/** Solve SSRF URL allowlist bypass obligation with Z3 QF_S and append finding/proof. */
export const solveSsrfObs = async (
  filePath: string,
  line: number,
  exprText: string,
  guards: readonly WeakStringGuard[],
  memo: Map<string, SmtRunResult>,
  opts: HttpGuardOptions,
  out: HttpGuardObligation[]
): Promise<void> => {
  if (opts.skipSmt) {
    out.push({
      ruleId: "http/ssrf-url-bypass",
      file: filePath,
      line,
      symbol: exprText,
      safe: false,
      message: `Request-derived URL "${exprText}" reaches outbound HTTP call without strict origin check.`,
    })
    return
  }
  const res = await runHttpGuardSmtMemo(buildSsrfSmt(guards), "http/ssrf-url-bypass", memo, opts)
  const proofLevel: ProofLevel = res.status === "unsat" || res.status === "sat" ? "smt-proved" : "static-ir-proved"
  if (res.status === "unsat") {
    out.push({
      ruleId: "http/ssrf-url-bypass",
      file: filePath,
      line,
      symbol: exprText,
      safe: true,
      proofLevel,
      message: `Z3 QF_S proved URL guard on "${exprText}" blocks URL authority spoofing.`,
    })
    return
  }
  const rawWitness = extractSmtModelVar(res.model, "u") ?? "https://trusted.example@evil.example/"
  const witness = polishSsrfWitness(rawWitness, guards)
  out.push({
    ruleId: "http/ssrf-url-bypass",
    file: filePath,
    line,
    symbol: exprText,
    safe: false,
    proofLevel,
    message: `SSRF URL allowlist bypass on "${exprText}": weak string guard allows attacker-controlled authority.`,
    counterexample: witness,
  })
}

/** Solve path traversal guard bypass obligation with Z3 QF_S and append finding/proof. */
export const solvePathObs = async (
  filePath: string,
  line: number,
  exprText: string,
  baseDir: string,
  guards: readonly WeakStringGuard[],
  usesResolve: boolean,
  memo: Map<string, SmtRunResult>,
  opts: HttpGuardOptions,
  out: HttpGuardObligation[]
): Promise<void> => {
  if (opts.skipSmt) {
    out.push({
      ruleId: "http/path-traversal-bypass",
      file: filePath,
      line,
      symbol: exprText,
      safe: false,
      message: `Path "${exprText}" lacks path.resolve() + trailing-separator containment check.`,
    })
    return
  }
  const res = await runHttpGuardSmtMemo(buildPathSmt(baseDir, guards, usesResolve), "http/path-traversal-bypass", memo, opts)
  const proofLevel: ProofLevel = res.status === "unsat" || res.status === "sat" ? "smt-proved" : "static-ir-proved"
  if (res.status === "unsat") {
    out.push({
      ruleId: "http/path-traversal-bypass",
      file: filePath,
      line,
      symbol: exprText,
      safe: true,
      proofLevel,
      message: `Z3 QF_S proved path guard on "${exprText}" prevents directory escape.`,
    })
    return
  }
  const witness = extractSmtModelVar(res.model, "p") ?? "/srv/uploads/../etc/passwd"
  out.push({
    ruleId: "http/path-traversal-bypass",
    file: filePath,
    line,
    symbol: exprText,
    safe: false,
    proofLevel,
    message: `Path traversal guard bypass on "${exprText}": weak check permits escaping base directory.`,
    counterexample: witness,
  })
}

const isNewUrlExpr = (ts: TsModule, raw: TsExpression): raw is import("typescript").NewExpression => {
  const e = unwrapExpr(ts, raw)
  return ts.isNewExpression(e) && ts.isIdentifier(e.expression) && e.expression.text === "URL"
}

const rootIdentOf = (ts: TsModule, raw: TsExpression): string | undefined => {
  const e = unwrapExpr(ts, raw)
  if (ts.isIdentifier(e)) return e.text
  return ts.isPropertyAccessExpression(e) ? rootIdentOf(ts, e.expression) : undefined
}

const originTargetOfExpr = (ts: TsModule, raw: TsExpression): string | undefined => {
  const e = unwrapExpr(ts, raw)
  if (!ts.isPropertyAccessExpression(e)) return undefined
  if (e.name.text !== "origin" && e.name.text !== "hostname") return undefined
  const obj = unwrapExpr(ts, e.expression)
  if (ts.isIdentifier(obj)) return obj.text
  if (isNewUrlExpr(ts, obj) && obj.arguments?.[0] !== undefined) {
    const arg0 = unwrapExpr(ts, obj.arguments[0])
    return ts.isIdentifier(arg0) ? arg0.text : arg0.getText()
  }
  return rootIdentOf(ts, obj)
}

const originOpPolarity = (ts: TsModule, op: import("typescript").SyntaxKind): boolean | undefined => {
  if (op === ts.SyntaxKind.EqualsEqualsEqualsToken || op === ts.SyntaxKind.EqualsEqualsToken) return true
  if (op === ts.SyntaxKind.ExclamationEqualsEqualsToken || op === ts.SyntaxKind.ExclamationEqualsToken) return false
  return undefined
}

/** Return the URL variable proven equal to an allowlist origin/hostname under branch polarity `invert`. */
export const matchSafeOriginTarget = (ts: TsModule, cond: TsExpression, invert: boolean): string | undefined => {
  if (!ts.isBinaryExpression(cond)) return undefined
  const opIsEq = originOpPolarity(ts, cond.operatorToken.kind)
  if (opIsEq === undefined || opIsEq === invert) return undefined
  return originTargetOfExpr(ts, cond.left) ?? originTargetOfExpr(ts, cond.right)
}

/** Check whether a `startsWith(lit)` literal is a non-root trailing-slash prefix matching the resolved base dir. */
export const matchesResolvedBaseDir = (recv: string, lit: string, resolvedBases: ReadonlyMap<string, string>): boolean => {
  if (lit.length <= 1 || !lit.endsWith("/")) return false
  const base = resolvedBases.get(recv)
  if (base === undefined) return /^\/[^/]+\//.test(lit)
  const expected = base.endsWith("/") ? base : `${base}/`
  return lit === expected
}
