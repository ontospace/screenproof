// Z3 QF_S query builders and memoized witness synthesis helpers for HTTP SSRF and path traversal guards.
import { readSmtString } from "../../verify/smt-output"
import type * as tsM from "../../lang/ts"
import type { ProofLevel } from "../../receipt"
import { unwrapExpr, type TsExpression, type TsModule } from "../../verify/ast-utils"
import type { VcCache } from "../../verify/cache"
import { runZ3Smt2, type SmtRunResult } from "../../verify/smt"
import { extractTrustedHosts, validateDynamicBaseWitness, validatePathWitness, validateSsrfWitness } from "./witness-replay"

export type HttpGuardRuleId = "http/ssrf-url-bypass" | "http/path-traversal-bypass"

export interface WeakStringGuard {
  readonly kind: "startsWith" | "includes" | "endsWith" | "notIncludes"
  readonly value: string
}

export interface HttpGuardOptions {
  readonly enabledRuleIds?: ReadonlySet<string>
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
export const extractSmtModelVar = readSmtString

const extractTrustedHost = (guards: readonly WeakStringGuard[]): string | undefined => extractTrustedHosts(guards)[0]

// RFC 3986 printable ASCII authority characters (exclude uppercase to avoid case-aliasing trusted host).
const ALNUM_RE = '(re.union (re.range "0" "9") (re.range "a" "z"))'
const LABEL_RE = `(re.union ${ALNUM_RE} (re.++ ${ALNUM_RE} (re.* (re.union ${ALNUM_RE} (str.to_re "-"))) ${ALNUM_RE}))`
const TLD_RE = '(re.++ (re.range "a" "z") (re.+ (re.range "a" "z")))'
const DIGITS_RE = '(re.+ (re.range "0" "9"))'
const DOTTED_HOST_RE = `(re.++ (re.+ (re.++ ${LABEL_RE} (str.to_re "."))) ${TLD_RE})`
const IPV4_HOST_RE = `(re.++ ${DIGITS_RE} (str.to_re ".") ${DIGITS_RE} (str.to_re ".") ${DIGITS_RE} (str.to_re ".") ${DIGITS_RE})`
const USERINFO_RE = `(re.union (str.to_re "") (re.++ (re.+ (re.union ${ALNUM_RE} (str.to_re "-") (str.to_re ".") (str.to_re "_"))) (str.to_re "@")))`
const PORT_RE = `(re.union (str.to_re "") (re.++ (str.to_re ":") ${DIGITS_RE}))`
const REST_RE = '(re.union (str.to_re "") (re.++ (re.union (str.to_re "/") (str.to_re "?") (str.to_re "#")) (re.* (re.range "!" "~"))))'

const excludedAuthoritiesRe = (hosts: readonly string[]): string => {
  const items: string[] = []
  for (const h of hosts) {
    const e = escapeSmt(h)
    items.push(`(str.to_re "${e}")`, `(str.to_re "${e}:80")`, `(str.to_re "${e}:443")`)
  }
  return items.length === 1 ? items[0]! : `(re.union ${items.join(" ")})`
}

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
  const hosts = extractTrustedHosts(guards)
  const trustedHosts = hosts.length > 0 ? hosts : ["trusted.example"]
  const hostRe = `(re.diff (re.union ${DOTTED_HOST_RE} ${IPV4_HOST_RE}) ${excludedAuthoritiesRe(trustedHosts)})`
  const authRe = `(re.++ ${USERINFO_RE} ${hostRe} ${PORT_RE})`
  const urlRe = `(re.++ (str.to_re "${scheme}") ${authRe} ${REST_RE})`
  const targetRe = guards.length === 0 ? urlRe : `(re.inter ${urlRe} ${guards.map(guardRegexSmt).join(" ")})`
  return ["(set-logic QF_S)", "(declare-const u String)", `(assert (str.in_re u ${targetRe}))`, "(check-sat)", "(get-model)"].join("\n")
}

/** Build a QF_S SMT query seeking a path escaping `base` despite weak prefix/contains guards. */
export const buildPathSmt = (base: string, guards: readonly WeakStringGuard[], isNormalized: boolean): string => {
  const b = escapeSmt(base.endsWith("/") ? base.slice(0, -1) : base)
  if (isNormalized) {
    const segChar = '(re.union (re.range "a" "z") (re.range "0" "9") (str.to_re "-") (str.to_re "_"))'
    const segRe = `(re.+ ${segChar})`
    const normEscapeRe = `(re.++ (re.union (str.to_re "${b}-secret/") (str.to_re "/etc/")) ${segRe} (re.* (re.++ (str.to_re "/") ${segRe})))`
    const targetRe = guards.length === 0 ? normEscapeRe : `(re.inter ${normEscapeRe} ${guards.map(guardRegexSmt).join(" ")})`
    return ["(set-logic QF_S)", "(declare-const p String)", `(assert (str.in_re p ${targetRe}))`, "(check-sat)", "(get-model)"].join("\n")
  }
  const esc = `(assert (or (str.prefixof "${b}-secret/" p) (str.contains p "/../")))`
  return ["(set-logic QF_S)", "(declare-const p String)", esc, ...guards.map((g) => guardClauseSmt("p", g)), "(check-sat)", "(get-model)"].join("\n")
}

/** Build a QF_S SMT query proving an attacker-controlled base dir satisfies `startsWith(base + "/")` while escaping `intendedBase`. */
export const buildDynamicBasePathSmt = (intendedBase: string | undefined): string => {
  const safeSeg = '(re.+ (re.union (re.range "a" "z") (re.range "0" "9") (str.to_re "-") (str.to_re "_")))'
  const baseRe = `(re.++ (str.to_re "/") ${safeSeg})`
  const escapeClause =
    intendedBase !== undefined
      ? (() => {
          const b = escapeSmt(intendedBase.endsWith("/") ? intendedBase.slice(0, -1) : intendedBase)
          return `(assert (and (not (= (str.++ base "/" name) "${b}")) (not (str.prefixof "${b}/" (str.++ base "/" name)))))`
        })()
      : '(assert (not (= base "/")))'
  return [
    "(set-logic QF_S)",
    "(declare-const base String)",
    "(declare-const name String)",
    `(assert (str.in_re base ${baseRe}))`,
    `(assert (str.in_re name ${safeSeg}))`,
    escapeClause,
    '(assert (str.prefixof (str.++ base "/") (str.++ base "/" name)))',
    "(check-sat)",
    "(get-model)",
  ].join("\n")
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
  readonly inconclusive?: boolean
  readonly message: string
  readonly counterexample?: string
  readonly proofLevel?: ProofLevel
  readonly defensiveEvidence?: string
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
  if (res.status === "unsat") {
    out.push({
      ruleId: "http/ssrf-url-bypass",
      file: filePath,
      line,
      symbol: exprText,
      safe: true,
      proofLevel: "smt-proved",
      message: `Z3 QF_S proved URL guard on "${exprText}" blocks URL authority spoofing.`,
    })
    return
  }
  if (res.status === "sat") {
    const rawWitness = extractSmtModelVar(res.model, "u")
    const witness = rawWitness !== undefined ? polishSsrfWitness(rawWitness, guards) : undefined
    if (witness === undefined || !validateSsrfWitness(witness, guards)) {
      out.push({
        ruleId: "http/ssrf-url-bypass",
        file: filePath,
        line,
        symbol: exprText,
        safe: false,
        inconclusive: true,
        message: `SSRF URL allowlist check on "${exprText}" is inconclusive (solver candidate failed concrete URL replay validation).`,
      })
      return
    }
    out.push({
      ruleId: "http/ssrf-url-bypass",
      file: filePath,
      line,
      symbol: exprText,
      safe: false,
      proofLevel: "smt-proved",
      message: `SSRF URL allowlist bypass on "${exprText}": weak string guard allows attacker-controlled authority.`,
      counterexample: witness,
    })
    return
  }
  out.push({
    ruleId: "http/ssrf-url-bypass",
    file: filePath,
    line,
    symbol: exprText,
    safe: false,
    inconclusive: true,
    message: `SSRF URL allowlist check on "${exprText}" is inconclusive (Z3 status: ${res.status}).`,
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
      proofLevel: "smt-proved",
      message: `Z3 QF_S proved path guard on "${exprText}" prevents directory escape.`,
    })
    return
  }
  if (res.status === "sat") {
    const witness = extractSmtModelVar(res.model, "p")
    if (witness === undefined || !validatePathWitness(witness, baseDir, guards, usesResolve)) {
      out.push({
        ruleId: "http/path-traversal-bypass",
        file: filePath,
        line,
        symbol: exprText,
        safe: false,
        inconclusive: true,
        message: `Path traversal guard check on "${exprText}" is inconclusive (solver candidate failed concrete path replay validation).`,
      })
      return
    }
    out.push({
      ruleId: "http/path-traversal-bypass",
      file: filePath,
      line,
      symbol: exprText,
      safe: false,
      proofLevel: "smt-proved",
      message: `Path traversal guard bypass on "${exprText}": weak check permits escaping base directory.`,
      counterexample: witness,
    })
    return
  }
  out.push({
    ruleId: "http/path-traversal-bypass",
    file: filePath,
    line,
    symbol: exprText,
    safe: false,
    inconclusive: true,
    message: `Path traversal guard check on "${exprText}" is inconclusive (Z3 status: ${res.status}).`,
  })
}

/** Solve dynamic attacker-controlled base directory path traversal obligation with Z3 QF_S and replay validation. */
export const solveDynamicBasePathObs = async (
  filePath: string,
  line: number,
  exprText: string,
  intendedBase: string | undefined,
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
      message: `Path "${exprText}" checks containment against an attacker-controlled base directory.`,
    })
    return
  }
  const res = await runHttpGuardSmtMemo(buildDynamicBasePathSmt(intendedBase), "http/path-traversal-bypass", memo, opts)
  if (res.status === "sat") {
    const base = extractSmtModelVar(res.model, "base")
    const name = extractSmtModelVar(res.model, "name")
    if (base !== undefined && name !== undefined && validateDynamicBaseWitness(base, name, intendedBase)) {
      out.push({
        ruleId: "http/path-traversal-bypass",
        file: filePath,
        line,
        symbol: exprText,
        safe: false,
        proofLevel: "smt-proved",
        message: `Path traversal guard bypass on "${exprText}": attacker-controlled base directory satisfies startsWith(base + "/") while escaping intended root.`,
        counterexample: `${base}/${name}`,
      })
      return
    }
  }
  out.push({
    ruleId: "http/path-traversal-bypass",
    file: filePath,
    line,
    symbol: exprText,
    safe: false,
    inconclusive: true,
    message: `Path traversal guard check on "${exprText}" is inconclusive (dynamic base directory; Z3 status: ${res.status}).`,
  })
}

export { extractTrustedHost }

/** Constant allowlist contents plus the symbol keys whose immutability the allowlist depends on. */
export interface AllowlistInfo {
  readonly kind: "set" | "array"
  readonly entries: readonly string[]
  readonly keys: readonly string[]
}

/** Symbol-aware resolution hooks used by guard condition matchers. */
export interface GuardResolver {
  readonly keyOf: (node: TsExpression) => Promise<string | undefined>
  readonly constStr: (node: TsExpression) => Promise<string | undefined>
  readonly allowlist?: (node: TsExpression) => Promise<AllowlistInfo | undefined>
  readonly isStandard?: (node: TsExpression, name: "URL" | "Set") => Promise<boolean>
  readonly isParsedUrl?: (node: TsExpression) => Promise<boolean>
}

const HOSTNAME_RE = /^[a-zA-Z0-9](?:[a-zA-Z0-9-]{0,61}[a-zA-Z0-9])?(?:\.[a-zA-Z0-9](?:[a-zA-Z0-9-]{0,61}[a-zA-Z0-9])?)*$/
const ORIGIN_RE = /^https?:\/\/([a-zA-Z0-9](?:[a-zA-Z0-9-]{0,61}[a-zA-Z0-9])?(?:\.[a-zA-Z0-9](?:[a-zA-Z0-9-]{0,61}[a-zA-Z0-9])?)*)(?::(\d{1,5}))?$/

const isStrLitLike = (ts: TsModule, e: tsM.Node | undefined): e is tsM.StringLiteralLike => e !== undefined && (ts.isStringLiteral(e) || ts.isNoSubstitutionTemplateLiteral(e))

/** Resolver keyed by identifier text that only trusts inline string literals. */
export const syntacticResolver = (ts: TsModule): GuardResolver => ({
  keyOf: async (n) => {
    const e = unwrapExpr(ts, n)
    return ts.isIdentifier(e) ? e.text : undefined
  },
  constStr: async (n) => {
    const e = unwrapExpr(ts, n)
    return isStrLitLike(ts, e) ? e.text : undefined
  },
})

/** Validate a single allowlist hostname or origin literal (rejecting wildcards, empty strings, and leading dots). */
export const isValidAllowlistEntry = (val: string, kind: "hostname" | "origin"): boolean => {
  if (val.length === 0 || val.trim() !== val || val.includes("*") || val.startsWith(".")) return false
  if (kind === "hostname") return HOSTNAME_RE.test(val) && !val.includes("..")
  const m = ORIGIN_RE.exec(val)
  if (m === null || m[1] === undefined || m[1].includes("..")) return false
  return m[2] === undefined || Number(m[2]) <= 65535
}

const arrayEntries = async (ts: TsModule, arr: tsM.ArrayLiteralExpression, r: GuardResolver): Promise<readonly string[] | undefined> => {
  const out: string[] = []
  for (const elem of arr.elements) {
    if (ts.isSpreadElement(elem) || ts.isOmittedExpression(elem)) return undefined
    const str = await r.constStr(elem)
    if (str === undefined) return undefined
    out.push(str)
  }
  return out.length > 0 ? out : undefined
}

/** Extract a constant Set or Array allowlist from an inline initializer or a resolver-bound reference. */
export const extractAllowlistInit = async (ts: TsModule, raw: TsExpression, r: GuardResolver): Promise<AllowlistInfo | undefined> => {
  const e = unwrapExpr(ts, raw)
  if (ts.isArrayLiteralExpression(e)) {
    const entries = await arrayEntries(ts, e, r)
    return entries !== undefined ? { kind: "array", entries, keys: [] } : undefined
  }
  if (ts.isNewExpression(e) && ((await r.isStandard?.(e.expression, "Set")) ?? (ts.isIdentifier(e.expression) && e.expression.text === "Set")) && e.arguments?.length === 1) {
    const arg = unwrapExpr(ts, e.arguments[0]!)
    if (ts.isArrayLiteralExpression(arg)) {
      const entries = await arrayEntries(ts, arg, r)
      return entries !== undefined ? { kind: "set", entries, keys: [] } : undefined
    }
    const ref = await r.allowlist?.(arg)
    return ref !== undefined ? { kind: "set", entries: ref.entries, keys: ref.keys } : undefined
  }
  return await r.allowlist?.(e)
}

const isNewUrlExpr = async (ts: TsModule, raw: TsExpression, r: GuardResolver): Promise<boolean> => {
  const e = unwrapExpr(ts, raw)
  return ts.isNewExpression(e) && ((await r.isStandard?.(e.expression, "URL")) ?? (ts.isIdentifier(e.expression) && e.expression.text === "URL"))
}

const rootNodeOf = (ts: TsModule, raw: TsExpression): TsExpression | undefined => {
  const e = unwrapExpr(ts, raw)
  if (ts.isIdentifier(e)) return e
  return ts.isPropertyAccessExpression(e) ? rootNodeOf(ts, e.expression) : undefined
}

const originAccessOfExpr = async (ts: TsModule, raw: TsExpression, r: GuardResolver): Promise<{ readonly target: string; readonly kind: "hostname" | "origin" } | undefined> => {
  const e = unwrapExpr(ts, raw)
  if (!ts.isPropertyAccessExpression(e) || (e.name.text !== "origin" && e.name.text !== "hostname")) return undefined
  const kind = e.name.text
  const obj = unwrapExpr(ts, e.expression)
  if (ts.isNewExpression(obj) && (await isNewUrlExpr(ts, obj, r))) {
    if (obj.arguments?.length !== 1) return undefined
    const arg0 = obj.arguments?.[0]
    const key = arg0 !== undefined ? await r.keyOf(arg0) : undefined
    return key !== undefined ? { target: key, kind } : undefined
  }
  if (r.isParsedUrl !== undefined && !(await r.isParsedUrl(obj))) return undefined
  const root = rootNodeOf(ts, obj)
  const key = root !== undefined ? await r.keyOf(root) : undefined
  return key !== undefined ? { target: key, kind } : undefined
}

const originOpPolarity = (ts: TsModule, op: tsM.SyntaxKind): boolean | undefined => {
  if (op === ts.SyntaxKind.EqualsEqualsEqualsToken || op === ts.SyntaxKind.EqualsEqualsToken) return true
  if (op === ts.SyntaxKind.ExclamationEqualsEqualsToken || op === ts.SyntaxKind.ExclamationEqualsToken) return false
  return undefined
}

const isTrustedOriginConst = async (raw: TsExpression, kind: "hostname" | "origin", r: GuardResolver): Promise<boolean> => {
  const val = await r.constStr(raw)
  return val !== undefined && isValidAllowlistEntry(val, kind)
}

/** Return the URL key proven equal to a trusted constant origin/hostname under branch polarity `invert`. */
export const matchSafeOriginTarget = async (ts: TsModule, cond: TsExpression, invert: boolean, r: GuardResolver = syntacticResolver(ts)): Promise<string | undefined> => {
  if (!ts.isBinaryExpression(cond)) return undefined
  const opIsEq = originOpPolarity(ts, cond.operatorToken.kind)
  if (opIsEq === undefined || opIsEq === invert) return undefined
  const lhs = await originAccessOfExpr(ts, cond.left, r)
  if (lhs !== undefined && (await isTrustedOriginConst(cond.right, lhs.kind, r))) return lhs.target
  const rhs = await originAccessOfExpr(ts, cond.right, r)
  return rhs !== undefined && (await isTrustedOriginConst(cond.left, rhs.kind, r)) ? rhs.target : undefined
}

/** Return the URL key and allowlist proven by a positive `Set.has` / `Array.includes` hostname or origin check. */
export const matchSafeOriginAllowlistCall = async (
  ts: TsModule,
  call: tsM.CallExpression,
  invert: boolean,
  r: GuardResolver
): Promise<{ readonly target: string; readonly info: AllowlistInfo } | undefined> => {
  if (invert || !ts.isPropertyAccessExpression(call.expression) || call.arguments.length !== 1) return undefined
  const method = call.expression.name.text
  if (method !== "has" && method !== "includes") return undefined
  const access = await originAccessOfExpr(ts, call.arguments[0]!, r)
  const info = access !== undefined ? await extractAllowlistInit(ts, call.expression.expression, r) : undefined
  if (access === undefined || info === undefined) return undefined
  if ((method === "has") !== (info.kind === "set")) return undefined
  return info.entries.every((e) => isValidAllowlistEntry(e, access.kind)) ? { target: access.target, info } : undefined
}

/** Check whether a `startsWith(lit)` literal is a non-root trailing-slash prefix matching the resolved base dir. */
export const matchesResolvedBaseDir = (recv: string, lit: string, resolvedBases: ReadonlyMap<string, string>): boolean => {
  if (lit.length <= 1 || !lit.endsWith("/")) return false
  const base = resolvedBases.get(recv)
  if (base === undefined || base.length <= 1) return false
  return lit === (base.endsWith("/") ? base : `${base}/`)
}
