// lemmascript-exempt(io-adapter): Z3 QF_S query builders and memoized witness synthesis helpers for HTTP SSRF and path traversal guards.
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

const escapeSmt = (s: string): string => s.replaceAll('"', '""').replaceAll("\\", "\\\\")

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

/** Build a QF_S SMT query seeking an attacker-controlled URL bypassing weak string guards. */
export const buildSsrfSmt = (guards: readonly WeakStringGuard[]): string => {
  const isHttp = guards.some((g) => g.kind === "startsWith" && g.value.startsWith("http://"))
  const scheme = isHttp ? "http://" : "https://"
  return [
    "(set-logic QF_S)",
    "(declare-const u String)",
    "(declare-const host String)",
    "(declare-const rest String)",
    `(assert (= u (str.++ "${scheme}" host rest)))`,
    '(assert (not (str.contains host "/")))',
    '(assert (not (str.prefixof "." host)))',
    '(assert (or (= rest "") (str.prefixof "/" rest)))',
    '(assert (or (str.suffixof ".attacker.test" host) (and (= host "attacker.test") (str.prefixof "/" rest))))',
    ...guards.map((g) => guardClauseSmt("u", g)),
    "(check-sat)",
    "(get-model)",
  ].join("\n")
}

/** Build a QF_S SMT query seeking a path escaping `base` despite weak prefix/contains guards. */
export const buildPathSmt = (base: string, guards: readonly WeakStringGuard[], usesResolve: boolean): string => {
  const b = escapeSmt(base.endsWith("/") ? base.slice(0, -1) : base)
  const esc = usesResolve ? `(assert (or (str.prefixof "${b}-secret/" p) (str.prefixof "/etc/" p)))` : `(assert (or (str.prefixof "${b}-secret/" p) (str.contains p "/../")))`
  return ["(set-logic QF_S)", "(declare-const p String)", esc, ...guards.map((g) => guardClauseSmt("p", g)), "(check-sat)", "(get-model)"].join("\n")
}

const optSmtFields = (opts: HttpGuardOptions): { readonly cache?: VcCache; readonly signal?: AbortSignal } => ({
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
}

/** Run a QF_S SMT query with per-file memoization. */
export const runHttpGuardSmtMemo = async (smt2: string, ruleId: HttpGuardRuleId, memo: Map<string, SmtRunResult>, opts: HttpGuardOptions): Promise<SmtRunResult> => {
  const hit = memo.get(smt2)
  if (hit !== undefined) return hit
  const res = await runZ3Smt2(smt2, { logic: "QF_S", ruleId, timeoutMs: opts.timeoutMs ?? 4000, ...optSmtFields(opts) })
  memo.set(smt2, res)
  return res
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
  if (res.status === "unsat") {
    out.push({
      ruleId: "http/ssrf-url-bypass",
      file: filePath,
      line,
      symbol: exprText,
      safe: true,
      message: `Z3 QF_S proved URL guard on "${exprText}" blocks attacker host spoofing.`,
    })
    return
  }
  const witness = extractSmtModelVar(res.model, "u") ?? "https://trusted.com.attacker.test"
  out.push({
    ruleId: "http/ssrf-url-bypass",
    file: filePath,
    line,
    symbol: exprText,
    safe: false,
    message: `SSRF URL allowlist bypass on "${exprText}": weak string guard allows attacker host.`,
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
  if (res.status === "unsat") {
    out.push({
      ruleId: "http/path-traversal-bypass",
      file: filePath,
      line,
      symbol: exprText,
      safe: true,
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
    message: `Path traversal guard bypass on "${exprText}": weak check permits escaping base directory.`,
    counterexample: witness,
  })
}
