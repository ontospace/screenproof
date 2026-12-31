// Worst-case frame-budget cost extractor and Z3 QF_LRA solver finding exact threshold N*.
import type { EngineReceipt, ProofLevel, TrustBoundaryItem } from "../../../receipt"
import { getCachedAst, loadTypeScript, type SharedAstCache } from "../../ast-utils"
import type { VcCache } from "../../cache"
import { runZ3Smt2 } from "../../smt"
import { analyzeLayoutThrash } from "./layout-thrash"

type TsModule = typeof import("typescript")
type TsNode = import("typescript").Node
type TsSourceFile = import("typescript").SourceFile

/** Configurable per-operation cost weights (milliseconds) for frame-budget projection. */
export interface FrameCostModel {
  readonly baseScriptMs: number
  readonly loopIterationMs: number
  readonly nestedLoopIterationMs: number
  readonly layoutReflowMs: number
  readonly paintPerMutationMs: number
  readonly jsonParseMs: number
  readonly storageAccessMs: number
  readonly querySelectorAllMs: number
  readonly setStateMs: number
}

/** Default calibrated 60Hz/120Hz frame cost weights (milliseconds). */
export const DEFAULT_FRAME_COST_MODEL: FrameCostModel = {
  baseScriptMs: 0.5,
  loopIterationMs: 0.01,
  nestedLoopIterationMs: 0.03,
  layoutReflowMs: 0.35,
  paintPerMutationMs: 0.05,
  jsonParseMs: 0.8,
  storageAccessMs: 0.4,
  querySelectorAllMs: 0.6,
  setStateMs: 1.2,
}

/** Options controlling `analyzeFrameBudget`. */
export interface FrameBudgetOptions {
  readonly sourceFile?: TsSourceFile
  readonly astCache?: SharedAstCache
  /** Target frame budget in milliseconds (default `16.67` for 60Hz; pass `8.33` for 120Hz). */
  readonly budgetMs?: number
  /** Target refresh rate shortcut (`60` => `16.67ms`, `120` => `8.33ms`). */
  readonly targetFps?: 60 | 120
  /** Upper bound on item count `N` checked against the budget (default `1000`). */
  readonly maxItems?: number
  /** Optional custom cost model overrides. */
  readonly costModel?: Partial<FrameCostModel>
  /** Optional explicit `z3` binary path. */
  readonly z3Path?: string
  /** Timeout per Z3 query in milliseconds (default `5000`). */
  readonly timeoutMs?: number
  /** Optional VC cache shared across verification calls. */
  readonly cache?: VcCache
  /** Optional AbortSignal for cancelling Z3 queries. */
  readonly signal?: AbortSignal
}

/** Symbolic frame-time breakdown extracted for one hot execution scope. */
export interface FrameBudgetHotspot {
  readonly kind: "raf" | "event-handler" | "useLayoutEffect" | "render"
  readonly name: string
  readonly line: number
  readonly nestedLoopCount: number
  readonly reflowConst: number
  readonly reflowLinear: number
  readonly blockerTerms: readonly string[]
  readonly baseMs: number
  readonly linearMsPerItem: number
  readonly quadMsPerItemSq: number
}

/** Structured finding emitted when Z3 proves a frame budget violation at `N*`. */
export interface FrameBudgetFinding {
  readonly code: "frame-budget-exceeded" | "nested-loop-hot-path" | "sync-blocker-hot-path"
  readonly severity: "error" | "warning"
  readonly file: string
  readonly line: number
  readonly hotspot: string
  readonly thresholdN?: number
  readonly projectedFrameMs?: number
  readonly budgetMs: number
  readonly breakdown?: { readonly scriptMs: number; readonly reflowMs: number; readonly paintMs: number }
  readonly message: string
  readonly level: ProofLevel
  readonly witness?: string
}

/** Structured report returned by `analyzeFrameBudget`. */
export interface FrameBudgetReport {
  readonly ok: boolean
  readonly file: string
  readonly budgetMs: number
  readonly maxItems: number
  readonly proofLevel: ProofLevel
  readonly solverStatus: "unsat" | "sat" | "unavailable" | "unknown" | "timeout"
  readonly thresholdN?: number
  readonly projectedAtThresholdMs?: number
  readonly smtQuery?: string
  readonly hotspots: readonly FrameBudgetHotspot[]
  readonly findings: readonly FrameBudgetFinding[]
  readonly receipts: readonly EngineReceipt[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
}
const FRAME_TRUST_BOUNDARY: readonly TrustBoundaryItem[] = [
  {
    surface: "Calibrated linear/quadratic operation cost weights",
    reason: "Z3 QF_LRA solves exact symbolic inequalities over modeled per-operation millisecond weights rather than CPU microarchitecture cycles.",
    mitigation: "Calibrate costModel from real profiles or confirm frame timings via auditPageJank.",
  },
]
const HIGH_FREQ_EVENTS = new Set(["scroll", "wheel", "mousemove", "pointermove", "touchmove", "resize"])
const NON_STATE_BLOCKERS = new Set(["setTimeout", "setInterval", "setImmediate"])
const ITER_METHODS = new Set(["forEach", "map", "filter", "reduce", "some", "every", "flatMap"])
const DOM_WRITE_PROPS = new Set(["innerHTML", "outerHTML", "textContent", "innerText", "className"])
const DOM_WRITE_METHODS = new Set(["appendChild", "insertBefore", "removeChild", "replaceChild", "append", "prepend"])
const UI_CUE_RE = /(?:\b(?:document|window|requestAnimationFrame|style|classList|getBoundingClientRect|offsetWidth|offsetHeight|scrollTop|set[A-Z]\w*\s*\()|<[A-Za-z])/
const fmtReal = (v: number): string => Math.max(0, v).toFixed(4)
const round2 = (v: number): number => Math.round(v * 100) / 100
const lineOf = (ts: TsModule, sf: TsSourceFile, node: TsNode): number => sf.getLineAndCharacterOfPosition(node.getStart(sf)).line + 1
const unwrap = (ts: TsModule, expr: import("typescript").Expression): import("typescript").Expression => {
  let cur = expr
  while (ts.isParenthesizedExpression(cur) || ts.isAsExpression(cur) || ts.isNonNullExpression(cur)) cur = cur.expression
  return cur
}
interface RawTerms {
  baseMs: number
  scriptLin: number
  scriptQuad: number
  paintConst: number
  paintLin: number
  paintQuad: number
  nestedLoopCount: number
  blockers: string[]
}
const addScaled = (terms: RawTerms, depth: number, ms: number, paintMs: number): void => {
  if (depth === 0) {
    terms.baseMs += ms
    terms.paintConst += paintMs
  } else if (depth === 1) {
    terms.scriptLin += ms
    terms.paintLin += paintMs
  } else {
    terms.scriptQuad += ms
    terms.paintQuad += paintMs
  }
}

const extractScopeTerms = (ts: TsModule, sf: TsSourceFile, body: TsNode, model: FrameCostModel): RawTerms => {
  const terms: RawTerms = { baseMs: model.baseScriptMs, scriptLin: 0, scriptQuad: 0, paintConst: 0, paintLin: 0, paintQuad: 0, nestedLoopCount: 0, blockers: [] }
  const seenBlockers = new Set<string>()
  const noteBlocker = (label: string, depth: number): void => {
    const key = `${label}@d${depth}`
    if (!seenBlockers.has(key)) {
      seenBlockers.add(key)
      terms.blockers.push(depth > 0 ? `${label} (loop depth ${depth})` : label)
    }
  }

  const walk = (node: TsNode, depth: number): void => {
    if (ts.isForStatement(node) || ts.isForOfStatement(node) || ts.isForInStatement(node) || ts.isWhileStatement(node) || ts.isDoStatement(node)) {
      const nextDepth = depth + 1
      if (nextDepth >= 2) {
        terms.nestedLoopCount += 1
        addScaled(terms, 2, model.nestedLoopIterationMs, 0)
      } else {
        addScaled(terms, 1, model.loopIterationMs, 0)
      }
      walk(node.statement, nextDepth)
      return
    }
    if (ts.isCallExpression(node)) {
      const callee = unwrap(ts, node.expression)
      if (ts.isPropertyAccessExpression(callee)) {
        const objText = unwrap(ts, callee.expression).getText(sf)
        const method = callee.name.text
        if (objText === "JSON" && method === "parse") {
          addScaled(terms, depth, model.jsonParseMs, 0)
          noteBlocker("JSON.parse", depth)
        } else if ((objText === "localStorage" || objText === "sessionStorage") && (method === "getItem" || method === "setItem")) {
          addScaled(terms, depth, model.storageAccessMs, 0)
          noteBlocker(`${objText}.${method}`, depth)
        } else if (objText === "document" && method === "querySelectorAll") {
          addScaled(terms, depth, model.querySelectorAllMs, 0)
          noteBlocker("document.querySelectorAll", depth)
        } else if (DOM_WRITE_METHODS.has(method) || method === "add" || method === "remove" || method === "toggle") {
          addScaled(terms, depth, 0, model.paintPerMutationMs)
        }
        if (ITER_METHODS.has(method) && node.arguments[0] && (ts.isArrowFunction(node.arguments[0]) || ts.isFunctionExpression(node.arguments[0]))) {
          const nextDepth = depth + 1
          if (nextDepth >= 2) {
            terms.nestedLoopCount += 1
            addScaled(terms, 2, model.nestedLoopIterationMs, 0)
          } else {
            addScaled(terms, 1, model.loopIterationMs, 0)
          }
          walk(node.arguments[0].body, nextDepth)
          return
        }
      } else if (ts.isIdentifier(callee) && /^set[A-Z]/.test(callee.text) && !NON_STATE_BLOCKERS.has(callee.text)) {
        addScaled(terms, depth, model.setStateMs, model.paintPerMutationMs)
        noteBlocker(`unthrottled ${callee.text}()`, depth)
      }
    }
    if (ts.isBinaryExpression(node) && node.operatorToken.kind === ts.SyntaxKind.EqualsToken) {
      const left = unwrap(ts, node.left)
      if (ts.isPropertyAccessExpression(left)) {
        const prop = left.name.text
        const recv = unwrap(ts, left.expression)
        if ((ts.isPropertyAccessExpression(recv) && recv.name.text === "style") || DOM_WRITE_PROPS.has(prop)) {
          addScaled(terms, depth, 0, model.paintPerMutationMs)
        }
      }
    }
    if (ts.isJsxOpeningElement(node) || ts.isJsxSelfClosingElement(node)) {
      if (depth > 0) addScaled(terms, depth, 0, model.paintPerMutationMs)
    }
    ts.forEachChild(node, (c) => walk(c, depth))
  }
  walk(body, 0)
  return terms
}

const collectHotScopes = (ts: TsModule, sf: TsSourceFile): { kind: FrameBudgetHotspot["kind"]; name: string; line: number; body: TsNode }[] => {
  const scopes: { kind: FrameBudgetHotspot["kind"]; name: string; line: number; body: TsNode }[] = []
  const fnBodies = new Map<string, { body: TsNode; line: number }>()
  const index = (n: TsNode): void => {
    if (ts.isFunctionDeclaration(n) && n.name && n.body) fnBodies.set(n.name.text, { body: n.body, line: lineOf(ts, sf, n) })
    else if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name) && n.initializer && (ts.isArrowFunction(n.initializer) || ts.isFunctionExpression(n.initializer))) {
      fnBodies.set(n.name.text, { body: n.initializer.body, line: lineOf(ts, sf, n) })
    }
    ts.forEachChild(n, index)
  }
  index(sf)

  const visit = (n: TsNode): void => {
    if (ts.isCallExpression(n)) {
      const callee = unwrap(ts, n.expression)
      if ((ts.isIdentifier(callee) && callee.text === "requestAnimationFrame") || (ts.isPropertyAccessExpression(callee) && callee.name.text === "requestAnimationFrame")) {
        const cb = n.arguments[0]
        if (cb && (ts.isArrowFunction(cb) || ts.isFunctionExpression(cb))) scopes.push({ kind: "raf", name: "requestAnimationFrame", line: lineOf(ts, sf, n), body: cb.body })
        else if (cb && ts.isIdentifier(cb) && fnBodies.has(cb.text))
          scopes.push({ kind: "raf", name: cb.text, line: fnBodies.get(cb.text)!.line, body: fnBodies.get(cb.text)!.body })
      }
      if (ts.isIdentifier(callee) && callee.text === "useLayoutEffect") {
        const cb = n.arguments[0]
        if (cb && (ts.isArrowFunction(cb) || ts.isFunctionExpression(cb))) scopes.push({ kind: "useLayoutEffect", name: "useLayoutEffect", line: lineOf(ts, sf, n), body: cb.body })
      }
      if (ts.isPropertyAccessExpression(callee) && callee.name.text === "addEventListener" && n.arguments[0]) {
        const ev = unwrap(ts, n.arguments[0])
        if ((ts.isStringLiteral(ev) || ts.isNoSubstitutionTemplateLiteral(ev)) && HIGH_FREQ_EVENTS.has(ev.text)) {
          const cb = n.arguments[1]
          if (cb && (ts.isArrowFunction(cb) || ts.isFunctionExpression(cb)))
            scopes.push({ kind: "event-handler", name: `${ev.text} handler`, line: lineOf(ts, sf, n), body: cb.body })
          else if (cb && ts.isIdentifier(cb) && fnBodies.has(cb.text))
            scopes.push({ kind: "event-handler", name: `${ev.text}:${cb.text}`, line: fnBodies.get(cb.text)!.line, body: fnBodies.get(cb.text)!.body })
        }
      }
    }
    ts.forEachChild(n, visit)
  }
  visit(sf)
  if (scopes.length === 0) {
    for (const [name, info] of fnBodies.entries())
      if (UI_CUE_RE.test(info.body.getText(sf)) && /(?:render|frame|tick|paint|scroll)/i.test(name)) scopes.push({ kind: "render", name, line: info.line, body: info.body })
  }
  return scopes
}

const buildLinearQuery = (baseMs: number, linMs: number, budgetMs: number, maxItems: number, exactN?: number): string => {
  const lines = ["(set-logic QF_LRA)", "(declare-const N Real)"]
  if (exactN !== undefined) lines.push(`(assert (= N ${exactN}.0))`)
  else lines.push("(assert (>= N 1.0))", `(assert (<= N ${Math.max(1, maxItems)}.0))`)
  const lhs = `(+ ${fmtReal(baseMs)} (* ${fmtReal(linMs)} N))`
  lines.push(`(assert (> ${lhs} ${fmtReal(budgetMs)}))`, "(check-sat)")
  return `${lines.join("\n")}\n`
}

const buildQuadPointQuery = (baseMs: number, linMs: number, quadMs: number, budgetMs: number, k: number): string => {
  const k2 = k * k
  return [
    "(set-logic QF_LRA)",
    "(declare-const N Real)",
    "(declare-const N2 Real)",
    `(assert (= N ${k}.0))`,
    `(assert (= N2 ${k2}.0))`,
    `(assert (> (+ ${fmtReal(baseMs)} (* ${fmtReal(linMs)} N) (* ${fmtReal(quadMs)} N2)) ${fmtReal(budgetMs)}))`,
    "(check-sat)",
    "",
  ].join("\n")
}

const computeCandidateN = (baseMs: number, linMs: number, quadMs: number, budgetMs: number, maxItems: number): number | undefined => {
  const rhs = budgetMs - baseMs
  if (rhs < 0) return 1
  const evalAt = (n: number): number => baseMs + linMs * n + quadMs * n * n
  let cand: number
  if (quadMs > 0) {
    const disc = linMs * linMs + 4 * quadMs * rhs
    cand = Math.max(1, Math.floor((-linMs + Math.sqrt(Math.max(0, disc))) / (2 * quadMs)) + 1)
  } else if (linMs > 0) {
    cand = Math.max(1, Math.floor(rhs / linMs) + 1)
  } else {
    return undefined
  }
  while (cand > 1 && evalAt(cand - 1) > budgetMs) cand -= 1
  while (cand <= maxItems && evalAt(cand) <= budgetMs) cand += 1
  return cand <= maxItems ? cand : undefined
}

/** Encode frame-time inequalities in Z3 `QF_LRA` and solve for exact budget-overflow threshold `N*`. */
export const analyzeFrameBudget = async (source: string, fileName = "module.ts", opts: FrameBudgetOptions = {}): Promise<FrameBudgetReport> => {
  const budgetMs = opts.budgetMs ?? (opts.targetFps === 120 ? 8.33 : 16.67)
  const maxItems = Math.max(1, opts.maxItems ?? 1000)
  const model: FrameCostModel = { ...DEFAULT_FRAME_COST_MODEL, ...opts.costModel }
  const ts = await loadTypeScript()
  if (ts === undefined) {
    return {
      ok: true,
      file: fileName,
      budgetMs,
      maxItems,
      proofLevel: "property-checked",
      solverStatus: "unavailable",
      hotspots: [],
      findings: [],
      receipts: [],
      trustBoundary: FRAME_TRUST_BOUNDARY,
    }
  }
  const sf = opts.sourceFile ?? getCachedAst(ts, opts.astCache, fileName, source)
  const thrash = await analyzeLayoutThrash(source, fileName, { sourceFile: sf, ...(opts.astCache ? { astCache: opts.astCache } : {}) })
  const z3Opts = {
    logic: "QF_LRA",
    ruleId: "screenproof/frame-budget",
    z3Path: opts.z3Path,
    timeoutMs: opts.timeoutMs ?? 5000,
    ...(opts.cache !== undefined ? { cache: opts.cache } : {}),
    ...(opts.signal !== undefined ? { signal: opts.signal } : {}),
  }
  const scopes = collectHotScopes(ts, sf)
  const hotspots: FrameBudgetHotspot[] = []
  const findings: FrameBudgetFinding[] = []
  const receipts: EngineReceipt[] = []
  let overallStatus: FrameBudgetReport["solverStatus"] = "unsat"
  let hadIncompleteScope = false
  let worstThresholdN: number | undefined
  let worstProjectedMs: number | undefined
  let primaryQuery: string | undefined

  for (const scope of scopes) {
    const raw = extractScopeTerms(ts, sf, scope.body, model)
    const scopeStart = scope.line
    const scopeEnd = sf.getLineAndCharacterOfPosition(scope.body.getEnd()).line + 1
    const scopeThrash = thrash.findings.filter((f) => f.line >= scopeStart && f.line <= scopeEnd)
    const reflowLin = scopeThrash.filter((f) => f.context === "loop").length
    const reflowConst = scopeThrash.filter((f) => f.context === scope.kind).length
    const baseMsRaw = raw.baseMs + reflowConst * model.layoutReflowMs + raw.paintConst
    const linearMsPerItemRaw = raw.scriptLin + reflowLin * model.layoutReflowMs + raw.paintLin
    const quadMsPerItemSqRaw = raw.scriptQuad + raw.paintQuad
    const baseMs = round2(baseMsRaw)
    const linearMsPerItem = round2(linearMsPerItemRaw)
    const quadMsPerItemSq = round2(quadMsPerItemSqRaw)
    hotspots.push({
      kind: scope.kind,
      name: scope.name,
      line: scope.line,
      nestedLoopCount: raw.nestedLoopCount,
      reflowConst,
      reflowLinear: reflowLin,
      blockerTerms: raw.blockers,
      baseMs,
      linearMsPerItem,
      quadMsPerItemSq,
    })

    if (raw.nestedLoopCount > 0) {
      findings.push({
        code: "nested-loop-hot-path",
        severity: "warning",
        file: fileName,
        line: scope.line,
        hotspot: scope.name,
        budgetMs,
        message: `Hot scope "${scope.name}" contains ${raw.nestedLoopCount} nested loop(s), adding O(N^2) frame cost.`,
        level: "static-ir-proved",
      })
    }
    if (raw.blockers.length > 0 && (scope.kind === "raf" || scope.kind === "event-handler")) {
      if (!findings.some((f) => f.code === "sync-blocker-hot-path" && f.line === scope.line && f.hotspot === scope.name))
        findings.push({
          code: "sync-blocker-hot-path",
          severity: "warning",
          file: fileName,
          line: scope.line,
          hotspot: scope.name,
          budgetMs,
          message: `Hot scope "${scope.name}" invokes synchronous blocker(s): ${raw.blockers.join(", ")}.`,
          level: "static-ir-proved",
        })
    }

    const isQuad = quadMsPerItemSqRaw > 0
    const initialQuery = isQuad
      ? buildQuadPointQuery(baseMsRaw, linearMsPerItemRaw, quadMsPerItemSqRaw, budgetMs, maxItems)
      : buildLinearQuery(baseMsRaw, linearMsPerItemRaw, budgetMs, maxItems)
    if (primaryQuery === undefined) primaryQuery = initialQuery

    const res = await runZ3Smt2(initialQuery, z3Opts)

    if (res.status === "unavailable") {
      hadIncompleteScope = true
      overallStatus = "unavailable"
      continue
    }
    if (res.status === "unknown" || res.status === "timeout") {
      hadIncompleteScope = true
      if (overallStatus === "unsat") overallStatus = res.status
      continue
    }
    if (res.status === "unsat") {
      if (res.receipt !== undefined) receipts.push(res.receipt)
      continue
    }

    overallStatus = "sat"
    const queryAt = (k: number): string =>
      isQuad ? buildQuadPointQuery(baseMsRaw, linearMsPerItemRaw, quadMsPerItemSqRaw, budgetMs, k) : buildLinearQuery(baseMsRaw, linearMsPerItemRaw, budgetMs, maxItems, k)
    const candN = computeCandidateN(baseMsRaw, linearMsPerItemRaw, quadMsPerItemSqRaw, budgetMs, maxItems)
    let thresholdN = maxItems
    let confirmed = false
    if (candN !== undefined) {
      const satCheck = await runZ3Smt2(queryAt(candN), z3Opts)
      const prevOk = candN === 1 ? true : (await runZ3Smt2(queryAt(candN - 1), z3Opts)).status === "unsat"
      if (satCheck.status === "sat" && prevOk) {
        thresholdN = candN
        confirmed = true
      }
    }
    if (!confirmed) {
      let lo = 1
      let hi = maxItems
      while (lo <= hi) {
        const mid = Math.floor((lo + hi) / 2)
        const check = await runZ3Smt2(queryAt(mid), z3Opts)
        if (check.status === "sat") {
          thresholdN = mid
          hi = mid - 1
        } else {
          lo = mid + 1
        }
      }
    }

    const scriptMs = round2(raw.baseMs + raw.scriptLin * thresholdN + raw.scriptQuad * thresholdN * thresholdN)
    const reflowMs = round2((reflowConst + reflowLin * thresholdN) * model.layoutReflowMs)
    const paintMs = round2(raw.paintConst + raw.paintLin * thresholdN + raw.paintQuad * thresholdN * thresholdN)
    const projectedFrameMs = round2(scriptMs + reflowMs + paintMs)
    const witness = `at N=${thresholdN} items, projected frame = ${projectedFrameMs}ms > ${budgetMs}ms (script=${scriptMs}ms, reflow=${reflowMs}ms, paint=${paintMs}ms)`
    if (worstThresholdN === undefined || thresholdN < worstThresholdN) {
      worstThresholdN = thresholdN
      worstProjectedMs = projectedFrameMs
    }
    if (!findings.some((f) => f.code === "frame-budget-exceeded" && f.line === scope.line && f.hotspot === scope.name))
      findings.push({
        code: "frame-budget-exceeded",
        severity: "error",
        file: fileName,
        line: scope.line,
        hotspot: scope.name,
        thresholdN,
        projectedFrameMs,
        budgetMs,
        breakdown: { scriptMs, reflowMs, paintMs },
        message: `Frame budget exceeded in "${scope.name}": ${witness}.`,
        level: "smt-proved",
        witness,
      })
  }

  const proofLevel: ProofLevel =
    hadIncompleteScope || overallStatus === "unavailable" || overallStatus === "unknown" || overallStatus === "timeout" ? "property-checked" : "smt-proved"
  return {
    ok: findings.every((f) => f.severity !== "error"),
    file: fileName,
    budgetMs,
    maxItems,
    proofLevel,
    solverStatus: scopes.length === 0 ? "unsat" : overallStatus,
    ...(worstThresholdN !== undefined ? { thresholdN: worstThresholdN } : {}),
    ...(worstProjectedMs !== undefined ? { projectedAtThresholdMs: worstProjectedMs } : {}),
    ...(primaryQuery !== undefined ? { smtQuery: primaryQuery } : {}),
    hotspots,
    findings,
    receipts,
    trustBoundary: FRAME_TRUST_BOUNDARY,
  }
}
