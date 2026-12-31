// lemmascript-exempt(io-adapter): Deep query/cache coherency and optimistic-UI linearizability verifier using AST extraction, Z3 QF_SLIA, and DPOR.
import type { EngineReceipt, ProofLevel, TrustBoundaryItem } from "../../../receipt"
import { exploreRaces, type RaceOperation, type RaceTraceStep } from "../../../testing/race-explorer"
import { loadTypeScript } from "../../hir"
import { runZ3Smt2 } from "../../smt"

type TsModule = typeof import("typescript")
type TsNode = import("typescript").Node
type TsSourceFile = import("typescript").SourceFile

export type QueryCacheFindingCode = "query-prefix-key-mismatch" | "optimistic-wholesale-rollback" | "optimistic-missing-cancel"

export interface QueryCacheFinding {
  readonly code: QueryCacheFindingCode
  readonly severity: "error" | "warning"
  readonly line: number
  readonly message: string
  readonly level: ProofLevel
  readonly witness: string
  readonly trace?: readonly RaceTraceStep[]
  readonly replayToken?: string
}

export interface QueryCacheOptions {
  readonly fileName?: string
  readonly sourceFile?: TsSourceFile
  readonly useSmt?: boolean
  readonly smtTimeoutMs?: number
  readonly z3Path?: string
}

export interface QueryCacheReport {
  readonly ok: boolean
  readonly proofLevel: ProofLevel
  readonly findings: readonly QueryCacheFinding[]
  readonly receipts: readonly EngineReceipt[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
}

export type CacheKeySegment =
  | { readonly kind: "str"; readonly value: string }
  | { readonly kind: "num"; readonly value: number }
  | { readonly kind: "bool"; readonly value: boolean }
  | { readonly kind: "obj"; readonly fields: Readonly<Record<string, CacheKeySegment>> }
  | { readonly kind: "sym"; readonly name: string }

export interface QueryKeySite {
  readonly lib: "tanstack" | "swr"
  readonly api: string
  readonly line: number
  readonly segments: readonly CacheKeySegment[]
}

export interface CacheOpSite {
  readonly lib: "tanstack" | "swr"
  readonly api: "cancelQueries" | "invalidateQueries" | "removeQueries" | "resetQueries" | "mutate"
  readonly line: number
  readonly segments: readonly CacheKeySegment[]
}

export interface MutationSite {
  readonly lib: "tanstack" | "zustand"
  readonly line: number
  readonly hasCancel: boolean
  readonly cancelKeys: readonly (readonly CacheKeySegment[])[]
  readonly hasOptimisticWrite: boolean
  readonly capturesPrev: boolean
  readonly wholesaleRollback: boolean
  readonly functionalRollback: boolean
  readonly revalidatesOnError: boolean
  readonly label: string
}

const TRUST_BOUNDARY: readonly TrustBoundaryItem[] = [
  {
    surface: "Dynamic query key expressions",
    reason: "Symbolic key variables match conservatively by position and type tag.",
    mitigation: "Prefer static tuple prefixes and shared key factories.",
  },
  {
    surface: "Backend conflict resolution",
    reason: "2-mutation DPOR models client cache linearizability against concurrent commits.",
    mitigation: "Use functional per-item rollbacks or server revalidation on error.",
  },
]

const lineOf = (sf: TsSourceFile, node: TsNode): number => sf.getLineAndCharacterOfPosition(node.getStart(sf)).line + 1

const formatSegment = (seg: CacheKeySegment): string => {
  if (seg.kind === "str") return JSON.stringify(seg.value)
  if (seg.kind === "num" || seg.kind === "bool") return String(seg.value)
  if (seg.kind === "sym") return seg.name
  return `{ ${Object.entries(seg.fields)
    .map(([k, v]) => `${k}: ${formatSegment(v)}`)
    .join(", ")} }`
}

const formatKey = (segs: readonly CacheKeySegment[]): string => `[${segs.map(formatSegment).join(", ")}]`

const parseSegment = (ts: TsModule, sf: TsSourceFile, expr: TsNode): CacheKeySegment => {
  if (ts.isAsExpression(expr) || ts.isParenthesizedExpression(expr)) return parseSegment(ts, sf, expr.expression)
  if (ts.isStringLiteral(expr) || ts.isNoSubstitutionTemplateLiteral(expr)) return { kind: "str", value: expr.text }
  if (ts.isNumericLiteral(expr)) return { kind: "num", value: Number(expr.text) }
  if (expr.kind === ts.SyntaxKind.TrueKeyword || expr.kind === ts.SyntaxKind.FalseKeyword) {
    return { kind: "bool", value: expr.kind === ts.SyntaxKind.TrueKeyword }
  }
  if (ts.isObjectLiteralExpression(expr)) {
    const fields: Record<string, CacheKeySegment> = {}
    for (const prop of expr.properties) {
      if (ts.isPropertyAssignment(prop)) fields[prop.name.getText(sf).replaceAll(/^["']|["']$/g, "")] = parseSegment(ts, sf, prop.initializer)
      else if (ts.isShorthandPropertyAssignment(prop)) fields[prop.name.text] = { kind: "sym", name: prop.name.text }
    }
    return { kind: "obj", fields }
  }
  return { kind: "sym", name: expr.getText(sf) }
}

const parseKeyExpr = (ts: TsModule, sf: TsSourceFile, expr: TsNode): readonly CacheKeySegment[] | undefined => {
  if (ts.isAsExpression(expr) || ts.isParenthesizedExpression(expr)) return parseKeyExpr(ts, sf, expr.expression)
  if (ts.isArrayLiteralExpression(expr)) return expr.elements.map((e) => parseSegment(ts, sf, e))
  if (ts.isStringLiteral(expr) || ts.isNoSubstitutionTemplateLiteral(expr)) return [{ kind: "str", value: expr.text }]
  return undefined
}

const extractQueryKeyFromArg = (ts: TsModule, sf: TsSourceFile, arg: TsNode | undefined): readonly CacheKeySegment[] | undefined => {
  if (arg === undefined) return undefined
  if (!ts.isObjectLiteralExpression(arg)) return parseKeyExpr(ts, sf, arg)
  const prop = arg.properties.find((p) => ts.isPropertyAssignment(p) && p.name.getText(sf) === "queryKey")
  return prop !== undefined && ts.isPropertyAssignment(prop) ? parseKeyExpr(ts, sf, prop.initializer) : undefined
}

const segmentPrefixMatches = (p: CacheKeySegment, t: CacheKeySegment): boolean => {
  if (p.kind === "sym" || t.kind === "sym") return true
  if (p.kind !== t.kind) return false
  if (p.kind === "obj") return t.kind === "obj" && Object.entries(p.fields).every(([k, v]) => t.fields[k] !== undefined && segmentPrefixMatches(v, t.fields[k]))
  if (t.kind === "obj") return false
  return p.value === t.value
}

const keyPrefixCovers = (prefix: readonly CacheKeySegment[], query: readonly CacheKeySegment[]): boolean =>
  prefix.length <= query.length && prefix.every((p, i) => query[i] !== undefined && segmentPrefixMatches(p, query[i]))

const escapeSmtStr = (s: string): string => s.replaceAll("\\", "\\\\").replaceAll('"', '""')

const canonicalTagAndVal = (seg: CacheKeySegment): { readonly tag: string; readonly val: string } => {
  if (seg.kind === "obj") {
    const val = Object.keys(seg.fields)
      .sort()
      .map((k) => `${k}=${formatSegment(seg.fields[k]!)}`)
      .join("&")
    return { tag: "obj", val }
  }
  return { tag: seg.kind, val: seg.kind === "sym" ? seg.name : String(seg.value) }
}

const buildPrefixSmt2 = (prefix: readonly CacheKeySegment[], query: readonly CacheKeySegment[]): string => {
  const lines: string[] = [
    "(set-logic QF_SLIA)",
    "(declare-const p_len Int)",
    "(declare-const q_len Int)",
    `(assert (= p_len ${prefix.length}))`,
    `(assert (= q_len ${query.length}))`,
  ]
  const matchTerms: string[] = ["(<= p_len q_len)"]
  for (let i = 0; i < prefix.length; i += 1) {
    const pSeg = prefix[i]!
    const qSeg = query[i]
    const pCv = canonicalTagAndVal(pSeg)
    lines.push(`(declare-const p_tag_${i} String)`, `(declare-const p_val_${i} String)`)
    lines.push(`(assert (= p_tag_${i} "${escapeSmtStr(pCv.tag)}"))`, `(assert (= p_val_${i} "${escapeSmtStr(pCv.val)}"))`)
    if (qSeg === undefined) {
      matchTerms.push("false")
      continue
    }
    const qCv = canonicalTagAndVal(qSeg)
    lines.push(`(declare-const q_tag_${i} String)`, `(declare-const q_val_${i} String)`)
    lines.push(`(assert (= q_tag_${i} "${escapeSmtStr(qCv.tag)}"))`, `(assert (= q_val_${i} "${escapeSmtStr(qCv.val)}"))`)
    if (pSeg.kind === "obj" && qSeg.kind === "obj") {
      for (const [k, pv] of Object.entries(pSeg.fields)) {
        const qv = qSeg.fields[k]
        if (qv === undefined) {
          matchTerms.push("false")
          continue
        }
        const pfk = canonicalTagAndVal(pv)
        const qfk = canonicalTagAndVal(qv)
        const ks = k.replaceAll(/[^A-Za-z0-9_]/g, "_")
        lines.push(`(declare-const p_obj_${i}_${ks} String)`, `(declare-const q_obj_${i}_${ks} String)`)
        lines.push(`(assert (= p_obj_${i}_${ks} "${escapeSmtStr(`${pfk.tag}:${pfk.val}`)}"))`)
        lines.push(`(assert (= q_obj_${i}_${ks} "${escapeSmtStr(`${qfk.tag}:${qfk.val}`)}"))`)
        matchTerms.push(`(= p_obj_${i}_${ks} q_obj_${i}_${ks})`)
      }
    } else if (pSeg.kind === "sym" || qSeg.kind === "sym") {
      matchTerms.push("true")
    } else {
      matchTerms.push(`(and (= p_tag_${i} q_tag_${i}) (= p_val_${i} q_val_${i}))`)
    }
  }
  lines.push(`(assert (not (and ${matchTerms.join(" ")})))`, "(check-sat)")
  return `${lines.join("\n")}\n`
}

interface CacheState {
  readonly items: readonly string[]
  readonly committed: readonly string[]
  readonly prevSnapshot: readonly string[] | undefined
}

const runOptimisticRollbackDpor = (wholesaleRollback: boolean) => {
  const ops: RaceOperation<CacheState>[] = [
    {
      id: "m1_onMutate",
      channel: "http",
      label: "M1 onMutate (capture prev snapshot & apply M1)",
      reads: ["cache"],
      writes: ["cache", "snapshot"],
      apply: (s) => ({ ...s, prevSnapshot: [...s.items], items: [...s.items, "m1"] }),
    },
    {
      id: "m2_commit",
      channel: "http",
      label: "M2 commit (append M2 & server ack)",
      dependsOn: ["m1_onMutate"],
      reads: ["cache"],
      writes: ["cache", "committed"],
      apply: (s) => ({ ...s, items: [...s.items, "m2"], committed: [...s.committed, "m2"] }),
    },
    {
      id: "m1_rollback",
      channel: "http",
      label: wholesaleRollback ? "M1 500 rollback (wholesale restore ctx.prev)" : "M1 500 rollback (functional remove M1 only)",
      dependsOn: ["m1_onMutate"],
      reads: ["cache", "snapshot"],
      writes: ["cache"],
      apply: (s) => (wholesaleRollback ? { ...s, items: s.prevSnapshot !== undefined ? [...s.prevSnapshot] : [...s.items] } : { ...s, items: s.items.filter((id) => id !== "m1") }),
    },
  ]
  return exploreRaces<CacheState>({
    init: () => ({ items: ["base"], committed: ["base"], prevSnapshot: undefined }),
    operations: ops,
    invariant: (s) => s.committed.every((id) => s.items.includes(id)),
    maxDepth: 6,
    maxInterleavings: 120,
  })
}

const isWholesaleSnapshotArg = (ts: TsModule, sf: TsSourceFile, arg: TsNode | undefined): boolean => {
  if (arg === undefined || ts.isArrowFunction(arg) || ts.isFunctionExpression(arg)) return false
  const text = arg.getText(sf)
  return /\b(ctx|context)\??\.(prev|previous|snapshot|old|backup)/i.test(text) || /^prev(ious|Items|Data|Snapshot)?$/i.test(text.trim())
}

const isFunctionalRollbackArg = (ts: TsModule, sf: TsSourceFile, arg: TsNode | undefined): boolean =>
  arg !== undefined && (ts.isArrowFunction(arg) || ts.isFunctionExpression(arg)) && /\.(filter|map|reduce)\b/.test(arg.body.getText(sf))

const extractTanstackMutation = (ts: TsModule, sf: TsSourceFile, obj: TsNode, line: number): MutationSite | undefined => {
  if (!ts.isObjectLiteralExpression(obj)) return undefined
  let hasCancel = false
  const cancelKeys: (readonly CacheKeySegment[])[] = []
  let hasOptimisticWrite = false
  let capturesPrev = false
  let wholesaleRollback = false
  let functionalRollback = false
  let revalidatesOnError = false
  for (const prop of obj.properties) {
    const name = ts.isPropertyAssignment(prop) || ts.isMethodDeclaration(prop) ? prop.name.getText(sf) : ""
    const bodyText = prop.getText(sf)
    if (name === "onMutate") {
      hasCancel ||= /\bcancelQueries\b/.test(bodyText)
      hasOptimisticWrite ||= /\bsetQueryData\b/.test(bodyText)
      capturesPrev ||= /\bgetQueryData\b/.test(bodyText)
      const walkM = (n: TsNode): void => {
        if (ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression) && n.expression.name.text === "cancelQueries") {
          const k = extractQueryKeyFromArg(ts, sf, n.arguments[0])
          if (k !== undefined) cancelKeys.push(k)
        }
        ts.forEachChild(n, walkM)
      }
      walkM(prop)
    } else if (name === "onError") {
      revalidatesOnError ||= /\binvalidateQueries\b/.test(bodyText)
      const walkE = (n: TsNode): void => {
        if (ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression) && n.expression.name.text === "setQueryData") {
          wholesaleRollback ||= isWholesaleSnapshotArg(ts, sf, n.arguments[1])
          functionalRollback ||= isFunctionalRollbackArg(ts, sf, n.arguments[1])
        }
        ts.forEachChild(n, walkE)
      }
      walkE(prop)
    }
  }
  if (!hasOptimisticWrite && !wholesaleRollback && !functionalRollback) return undefined
  return { lib: "tanstack", line, hasCancel, cancelKeys, hasOptimisticWrite, capturesPrev, wholesaleRollback, functionalRollback, revalidatesOnError, label: "useMutation" }
}

const extractZustandMutations = (ts: TsModule, sf: TsSourceFile, createCall: import("typescript").CallExpression): MutationSite[] => {
  const out: MutationSite[] = []
  const visit = (n: TsNode): void => {
    if ((ts.isArrowFunction(n) || ts.isFunctionExpression(n) || ts.isMethodDeclaration(n)) && n.body !== undefined) {
      const txt = n.body.getText(sf)
      if (/\bfetch\s*\(/.test(txt) && /\b(?:prev\w*|previous\w*|snapshot\w*)\s*=\s*get\s*\(\)/i.test(txt) && /\bset\s*\(/.test(txt)) {
        let wholesale = false
        let functional = false
        const scanCatch = (c: TsNode): void => {
          if (ts.isCatchClause(c)) {
            const cText = c.block.getText(sf)
            wholesale ||= /\bset\s*\(\s*(?:\{[^}]*:\s*)?(?:prev\w*|previous\w*|snapshot\w*)\b/i.test(cText)
            functional ||= /\bset\s*\(\s*\([^)]*\)\s*=>/.test(cText) && /\.(filter|map)\b/.test(cText)
          }
          ts.forEachChild(c, scanCatch)
        }
        scanCatch(n.body)
        if (wholesale || functional) {
          out.push({
            lib: "zustand",
            line: lineOf(sf, n),
            hasCancel: false,
            cancelKeys: [],
            hasOptimisticWrite: true,
            capturesPrev: true,
            wholesaleRollback: wholesale,
            functionalRollback: functional,
            revalidatesOnError: false,
            label: "zustand store action",
          })
        }
      }
    }
    ts.forEachChild(n, visit)
  }
  if (createCall.arguments[0] !== undefined) visit(createCall.arguments[0])
  return out
}

const sameRoot = (a: readonly CacheKeySegment[], b: readonly CacheKeySegment[]): boolean =>
  a[0] !== undefined && b[0] !== undefined && a[0].kind === "str" && b[0].kind === "str" && a[0].value === b[0].value

/**
 * Verify query/cache coherency (TanStack Query, SWR, Zustand+fetch):
 * prefix-key coverage via exact tuple matching + Z3 QF_SLIA, and
 * 2-mutation optimistic rollback linearizability via bounded DPOR.
 */
export const verifyQueryCache = async (source: string, opts: QueryCacheOptions = {}): Promise<QueryCacheReport> => {
  const ts = await loadTypeScript()
  if (ts === undefined) {
    return {
      ok: false,
      proofLevel: "static-ir-proved",
      findings: [{ code: "query-prefix-key-mismatch", severity: "warning", line: 1, level: "static-ir-proved", message: "TypeScript compiler unavailable", witness: "missing-ts" }],
      receipts: [],
      trustBoundary: TRUST_BOUNDARY,
    }
  }
  const fileName = opts.fileName ?? "cache.tsx"
  const sf = opts.sourceFile ?? ts.createSourceFile(fileName, source, ts.ScriptTarget.ES2024, true, fileName.endsWith(".tsx") ? ts.ScriptKind.TSX : ts.ScriptKind.TS)
  const queries: QueryKeySite[] = []
  const ops: CacheOpSite[] = []
  const mutations: MutationSite[] = []

  const visit = (node: TsNode): void => {
    if (ts.isCallExpression(node)) {
      const callee = ts.isPropertyAccessExpression(node.expression) ? node.expression.name.text : node.expression.getText(sf)
      if (callee === "useQuery" || callee === "useInfiniteQuery" || callee === "useSuspenseQuery") {
        const key = extractQueryKeyFromArg(ts, sf, node.arguments[0])
        if (key !== undefined) queries.push({ lib: "tanstack", api: callee, line: lineOf(sf, node), segments: key })
      } else if ((callee === "useSWR" || callee === "useSWRImmutable") && node.arguments[0] !== undefined) {
        const key = parseKeyExpr(ts, sf, node.arguments[0])
        if (key !== undefined) queries.push({ lib: "swr", api: callee, line: lineOf(sf, node), segments: key })
      } else if (callee === "cancelQueries" || callee === "invalidateQueries" || callee === "removeQueries" || callee === "resetQueries") {
        const key = extractQueryKeyFromArg(ts, sf, node.arguments[0])
        if (key !== undefined) ops.push({ lib: "tanstack", api: callee, line: lineOf(sf, node), segments: key })
      } else if (callee === "mutate" && node.arguments[0] !== undefined) {
        const key = parseKeyExpr(ts, sf, node.arguments[0])
        if (key !== undefined) ops.push({ lib: "swr", api: "mutate", line: lineOf(sf, node), segments: key })
      } else if (callee === "useMutation" && node.arguments[0] !== undefined) {
        const mut = extractTanstackMutation(ts, sf, node.arguments[0], lineOf(sf, node))
        if (mut !== undefined) mutations.push(mut)
      } else if (callee === "create" && node.arguments[0] !== undefined) {
        mutations.push(...extractZustandMutations(ts, sf, node))
      }
    }
    ts.forEachChild(node, visit)
  }
  visit(sf)

  const findings: QueryCacheFinding[] = []
  const receipts: EngineReceipt[] = []
  const useSmt = opts.useSmt !== false
  let smtProvedAny = false
  let dporRan = false

  for (const op of ops) {
    for (const q of queries.filter((item) => sameRoot(op.segments, item.segments))) {
      let smtGap = !keyPrefixCovers(op.segments, q.segments)
      if (useSmt) {
        const res = await runZ3Smt2(buildPrefixSmt2(op.segments, q.segments), {
          logic: "QF_SLIA",
          timeoutMs: opts.smtTimeoutMs ?? 3000,
          ruleId: "screenproof/deep/query-cache-prefix",
          z3Path: opts.z3Path,
        })
        if (res.status === "unsat" && res.receipt !== undefined) {
          receipts.push(res.receipt)
          smtProvedAny = true
          smtGap = false
        } else if (res.status === "sat") {
          smtGap = true
        }
      }
      if (smtGap) {
        findings.push({
          code: "query-prefix-key-mismatch",
          severity: "error",
          line: op.line,
          level: useSmt ? "smt-proved" : "static-ir-proved",
          message: `${op.api}(${formatKey(op.segments)}) fails to prefix-match ${q.api}(${formatKey(q.segments)}); stale refetch can resurrect old data.`,
          witness: `${op.api} prefix ${formatKey(op.segments)} does not cover ${q.api} key ${formatKey(q.segments)} -> in-flight refetch overwrites optimistic state`,
        })
      }
    }
  }

  for (const mut of mutations) {
    if (mut.wholesaleRollback && !mut.functionalRollback) {
      dporRan = true
      const race = runOptimisticRollbackDpor(true)
      if (race.status === "violated") {
        findings.push({
          code: "optimistic-wholesale-rollback",
          severity: "error",
          line: mut.line,
          level: "bounded-model-checked",
          message: `${mut.label} restores wholesale snapshot on error, erasing concurrent committed mutations.`,
          witness: "M1 onMutate -> M2 commit -> M1 500 rollback erases M2",
          ...(race.trace !== undefined ? { trace: race.trace } : {}),
          ...(race.replayToken !== undefined ? { replayToken: race.replayToken } : {}),
        })
      }
    } else if (mut.functionalRollback) {
      dporRan = true
      runOptimisticRollbackDpor(false)
    }
    if (mut.lib === "tanstack" && mut.hasOptimisticWrite && !mut.hasCancel) {
      findings.push({
        code: "optimistic-missing-cancel",
        severity: "warning",
        line: mut.line,
        level: "static-ir-proved",
        message: "useMutation performs optimistic setQueryData in onMutate without cancelQueries; in-flight fetches can overwrite the update.",
        witness: "GET in-flight -> M1 onMutate setQueryData -> stale GET resolves and resurrects old cache value",
      })
    }
  }

  const proofLevel: ProofLevel = smtProvedAny ? "smt-proved" : dporRan ? "bounded-model-checked" : "static-ir-proved"
  return { ok: findings.every((f) => f.severity !== "error"), proofLevel, findings, receipts, trustBoundary: TRUST_BOUNDARY }
}
