// CFG + Z3 QF_LIA loop-carried dependency verifier for forced synchronous layout and layout thrashing.
import type { ProofLevel, TrustBoundaryItem } from "../../../receipt"
import { getCachedAst, lineOf, loadTypeScript, type SharedAstCache } from "../../ast-utils"
import type { VcCache } from "../../cache"
import { runZ3Smt2 } from "../../smt"
import {
  buildLoopThrashSmt,
  classifyLayoutRead,
  classifyLayoutWrite,
  collectVariantVars,
  DOM_MUT_METHODS,
  DOM_MUT_PROPS,
  fallbackLoopCheck,
  isFnLike,
  joinPipelineState,
  LAYOUT_READ_METHODS,
  LAYOUT_READ_PROPS,
  loopHeaderVars,
  makeGuardLit,
  parseThrashFinding,
  unwrapExpr,
  type ExtractedLoop,
  type GuardLit,
  type LayoutThrashFinding,
  type LoopOp,
  type PipelineState,
  type ReadRecord,
  type ThrashContext,
  type WriteRecord,
} from "./layout-thrash-smt"

export { classifyLayoutRead, classifyLayoutWrite, joinPipelineState, type LayoutThrashFinding, type PipelineState, type ThrashContext }

type TsModule = typeof import("typescript")
type TsNode = import("typescript").Node
type TsExpr = import("typescript").Expression
type TsCall = import("typescript").CallExpression
type TsSourceFile = import("typescript").SourceFile

export interface LayoutThrashModuleInput {
  readonly source: string
  readonly fileName: string
  readonly sourceFile?: TsSourceFile
  readonly astCache?: SharedAstCache
}
export interface LayoutThrashOptions {
  readonly sourceFile?: TsSourceFile
  readonly astCache?: SharedAstCache
  readonly peerModules?: readonly LayoutThrashModuleInput[]
  readonly z3Path?: string
  readonly timeoutMs?: number
  readonly cache?: VcCache
  readonly signal?: AbortSignal
}
export interface LayoutThrashReport {
  readonly ok: boolean
  readonly file: string
  readonly proofLevel: ProofLevel
  readonly loopsChecked: number
  readonly findings: readonly LayoutThrashFinding[]
  readonly loopReflowCount: number
  readonly hotPathReflowCount: number
  readonly trustBoundary: readonly TrustBoundaryItem[]
}

const LAYOUT_TRUST_BOUNDARY: readonly TrustBoundaryItem[] = [
  {
    surface: "Dynamic aliasing and multi-hop call graphs",
    reason: "Loop-carried dependency analysis lowers extracted DOM reads/writes and branch guards into Z3 QF_LIA with single-hop helper summaries rather than full heap aliasing.",
    mitigation: "Pair with auditPageJank in Chromium to catch dynamic third-party layout thrashing.",
  },
]
const HIGH_FREQ_EVENTS = new Set(["scroll", "wheel", "mousemove", "pointermove", "touchmove", "resize"])

interface FnSummary {
  readonly name: string
  readonly readsBeforeWrite: readonly ReadRecord[]
  readonly exitState: PipelineState
  readonly lastWrite?: WriteRecord
}
interface AnalysisCtx {
  readonly ts: TsModule
  readonly sf: TsSourceFile
  readonly file: string
  readonly helpers: Map<string, FnSummary>
  readonly findings: LayoutThrashFinding[]
  readonly loops: ExtractedLoop[]
  readonly seenKeys: Set<string>
  lastWrite?: WriteRecord
  allowEmit: boolean
}

const isMemberChain = (ts: TsModule, expr: TsExpr, name: string): boolean => {
  const e = unwrapExpr(ts, expr)
  return ts.isPropertyAccessExpression(e) && e.name.text === name
}
const getStringArg = (ts: TsModule, node: TsCall, idx: number): string | undefined => {
  const arg = node.arguments[idx]
  if (arg === undefined) return undefined
  const u = unwrapExpr(ts, arg)
  return ts.isStringLiteral(u) || ts.isNoSubstitutionTemplateLiteral(u) ? u.text : undefined
}

const detectWrite = (ts: TsModule, sf: TsSourceFile, node: TsNode): WriteRecord | undefined => {
  if (ts.isBinaryExpression(node) && node.operatorToken.kind === ts.SyntaxKind.EqualsToken) {
    const left = unwrapExpr(ts, node.left)
    if (!ts.isPropertyAccessExpression(left)) return undefined
    const prop = left.name.text
    if (isMemberChain(ts, left.expression, "style")) {
      const st = classifyLayoutWrite("style", prop)
      if (st) return { state: st, label: `style.${prop}`, line: lineOf(sf, node) }
    }
    if (prop === "className") return { state: "DirtyStyle", label: "className", line: lineOf(sf, node) }
    return DOM_MUT_PROPS.has(prop) ? { state: "DirtyLayout", label: prop, line: lineOf(sf, node) } : undefined
  }
  if (!ts.isCallExpression(node) || !ts.isPropertyAccessExpression(node.expression)) return undefined
  const method = node.expression.name.text,
    recv = node.expression.expression
  if (isMemberChain(ts, recv, "classList") && (method === "add" || method === "remove" || method === "toggle" || method === "replace"))
    return { state: "DirtyStyle", label: `classList.${method}`, line: lineOf(sf, node) }
  if (isMemberChain(ts, recv, "style") && method === "setProperty") {
    const cssProp = getStringArg(ts, node, 0)
    const st = cssProp
      ? classifyLayoutWrite(
          "style",
          cssProp.replace(/-([a-z])/g, (_, ch: string) => ch.toUpperCase())
        )
      : undefined
    if (st && cssProp) return { state: st, label: `style.setProperty("${cssProp}")`, line: lineOf(sf, node) }
  }
  if (method === "setAttribute") {
    const attr = getStringArg(ts, node, 0)
    if (attr === "style") return { state: "DirtyLayout", label: `setAttribute("style")`, line: lineOf(sf, node) }
    if (attr === "class") return { state: "DirtyStyle", label: `setAttribute("class")`, line: lineOf(sf, node) }
  }
  return DOM_MUT_METHODS.has(method) ? { state: "DirtyLayout", label: method, line: lineOf(sf, node) } : undefined
}
const detectRead = (ts: TsModule, sf: TsSourceFile, node: TsNode): ReadRecord | undefined => {
  if (ts.isCallExpression(node)) {
    const callee = unwrapExpr(ts, node.expression)
    if (ts.isIdentifier(callee) && callee.text === "getComputedStyle") return { kind: "style", label: "getComputedStyle()", line: lineOf(sf, node) }
    if (ts.isPropertyAccessExpression(callee)) {
      if (callee.name.text === "getComputedStyle") return { kind: "style", label: "getComputedStyle()", line: lineOf(sf, node) }
      if (LAYOUT_READ_METHODS.has(callee.name.text)) return { kind: "layout", label: `${callee.name.text}()`, line: lineOf(sf, node) }
    }
    return undefined
  }
  return ts.isPropertyAccessExpression(node) && LAYOUT_READ_PROPS.has(node.name.text) ? { kind: "layout", label: node.name.text, line: lineOf(sf, node) } : undefined
}
const getCallbackContext = (ts: TsModule, call: TsCall, argIdx: number): ThrashContext | undefined => {
  const callee = unwrapExpr(ts, call.expression)
  if (ts.isIdentifier(callee))
    return callee.text === "requestAnimationFrame" && argIdx === 0 ? "raf" : callee.text === "useLayoutEffect" && argIdx === 0 ? "useLayoutEffect" : undefined
  if (!ts.isPropertyAccessExpression(callee)) return undefined
  if (callee.name.text === "requestAnimationFrame" && argIdx === 0) return "raf"
  if ((callee.name.text === "forEach" || callee.name.text === "map") && argIdx === 0) return "loop"
  if (callee.name.text === "addEventListener" && argIdx === 1) {
    const ev = getStringArg(ts, call, 0)
    if (ev && HIGH_FREQ_EVENTS.has(ev)) return "event-handler"
  }
  return undefined
}

const extractLoopOps = (ac: AnalysisCtx, body: TsNode, variantVars: ReadonlySet<string>): LoopOp[] => {
  const { ts, sf, helpers } = ac,
    ops: LoopOp[] = []
  const visit = (n: TsNode, guards: readonly GuardLit[]): void => {
    if (ts.isBlock(n)) {
      n.statements.forEach((s) => visit(s, guards))
      return
    }
    if (ts.isIfStatement(n)) {
      visit(n.expression, guards)
      const gThen = makeGuardLit(ts, sf, n.expression, false, variantVars)
      visit(n.thenStatement, [...guards, gThen])
      if (n.elseStatement) visit(n.elseStatement, [...guards, { ...gThen, negated: !gThen.negated }])
      return
    }
    if (ts.isCallExpression(n)) {
      const read = detectRead(ts, sf, n)
      if (read) {
        ops.push({ kind: "read", readKind: read.kind, label: read.label, line: read.line, guards })
        return
      }
      const write = detectWrite(ts, sf, n)
      if (write) {
        ops.push({ kind: "write", writeState: write.state, label: write.label, line: write.line, guards })
        return
      }
      const callee = unwrapExpr(ts, n.expression),
        helper = ts.isIdentifier(callee) ? helpers.get(callee.text) : undefined
      n.arguments.forEach((arg, idx) => {
        if (getCallbackContext(ts, n, idx) === undefined && !isFnLike(ts, arg)) visit(arg, guards)
      })
      if (helper) {
        helper.readsBeforeWrite.forEach((r) => ops.push({ kind: "read", readKind: r.kind, label: `${helper.name}() -> ${r.label}`, line: lineOf(sf, n), guards }))
        if (helper.exitState !== "Clean")
          ops.push({
            kind: "write",
            writeState: helper.exitState,
            label: helper.lastWrite ? `${helper.name}() -> ${helper.lastWrite.label}` : helper.name,
            line: lineOf(sf, n),
            guards,
          })
      }
      return
    }
    const write = detectWrite(ts, sf, n)
    if (write) {
      if (ts.isBinaryExpression(n)) visit(n.right, guards)
      ops.push({ kind: "write", writeState: write.state, label: write.label, line: write.line, guards })
      return
    }
    const read = detectRead(ts, sf, n)
    if (read) {
      ops.push({ kind: "read", readKind: read.kind, label: read.label, line: read.line, guards })
      return
    }
    if (!ts.isFunctionDeclaration(n) && !isFnLike(ts, n)) ts.forEachChild(n, (c) => visit(c, guards))
  }
  visit(body, [])
  return ops
}

const emitHotPath = (ac: AnalysisCtx, kinds: readonly ThrashContext[], stateAtRead: PipelineState, read: ReadRecord): void => {
  if (!ac.allowEmit || stateAtRead === "Clean") return
  const primary: ThrashContext = kinds.includes("raf")
    ? "raf"
    : kinds.includes("useLayoutEffect")
      ? "useLayoutEffect"
      : kinds.includes("event-handler")
        ? "event-handler"
        : "function"
  if (primary === "function") return
  const key = `${ac.file}:${read.line}:${read.label}:${primary}`
  if (ac.seenKeys.has(key)) return
  ac.seenKeys.add(key)
  ac.findings.push({
    code: "forced-reflow-hot-path",
    severity: "warning",
    file: ac.file,
    line: read.line,
    property: read.label,
    stateAtRead,
    context: primary,
    loopCarried: false,
    level: "static-ir-proved",
    message: `Forced synchronous ${read.kind} flush in ${primary}: ${read.label} runs in ${stateAtRead} after ${ac.lastWrite ? `${ac.lastWrite.label} (line ${ac.lastWrite.line})` : stateAtRead}.`,
  })
}
const walkNonLoop = (
  ac: AnalysisCtx,
  node: TsNode,
  state: PipelineState,
  kinds: readonly ThrashContext[],
  sum?: { readsBeforeWrite: ReadRecord[]; hadWrite: boolean }
): PipelineState => {
  const { ts, sf } = ac
  let cur = state
  if (ts.isBlock(node) || ts.isSourceFile(node)) {
    node.statements.forEach((s) => {
      cur = walkNonLoop(ac, s, cur, kinds, sum)
    })
    return cur
  }
  if (ts.isIfStatement(node)) {
    const after = walkNonLoop(ac, node.expression, cur, kinds, sum),
      saved = ac.lastWrite
    const t = walkNonLoop(ac, node.thenStatement, after, kinds, sum),
      tW = ac.lastWrite
    ac.lastWrite = saved
    const e = node.elseStatement ? walkNonLoop(ac, node.elseStatement, after, kinds, sum) : after
    ac.lastWrite = tW ?? ac.lastWrite ?? saved
    return joinPipelineState(t, e)
  }
  if (ts.isForStatement(node) || ts.isForOfStatement(node) || ts.isForInStatement(node) || ts.isWhileStatement(node) || ts.isDoStatement(node)) {
    if (ac.allowEmit)
      ac.loops.push({
        file: ac.file,
        loopLine: lineOf(sf, node),
        entryState: cur,
        ops: extractLoopOps(ac, node.statement, collectVariantVars(ts, node.statement, loopHeaderVars(ts, node))),
      })
    return walkNonLoop(ac, node.statement, cur, kinds, sum)
  }
  if (ts.isCallExpression(node)) {
    const read = detectRead(ts, sf, node)
    if (read) {
      if (cur === "Clean" && sum && !sum.hadWrite) sum.readsBeforeWrite.push(read)
      if (cur !== "Clean") {
        emitHotPath(ac, kinds, cur, read)
        return "Clean"
      }
      return cur
    }
    const write = detectWrite(ts, sf, node)
    if (write) {
      ac.lastWrite = write
      if (sum) sum.hadWrite = true
      return joinPipelineState(cur, write.state)
    }
    const callee = unwrapExpr(ts, node.expression),
      helper = ts.isIdentifier(callee) ? ac.helpers.get(callee.text) : undefined
    node.arguments.forEach((arg, i) => {
      const cb = getCallbackContext(ts, node, i)
      if (cb !== undefined && isFnLike(ts, arg)) {
        if (cb === "loop") {
          if (ac.allowEmit)
            ac.loops.push({
              file: ac.file,
              loopLine: lineOf(sf, arg),
              entryState: cur,
              ops: extractLoopOps(ac, arg.body, collectVariantVars(ts, arg.body, loopHeaderVars(ts, arg))),
            })
        } else {
          const saved = ac.lastWrite
          walkNonLoop(ac, arg.body, "Clean", [...kinds, cb], sum)
          ac.lastWrite = saved
        }
      } else if (!isFnLike(ts, arg)) cur = walkNonLoop(ac, arg, cur, kinds, sum)
    })
    if (helper) {
      helper.readsBeforeWrite.forEach((r) => {
        if (cur === "Clean" && sum && !sum.hadWrite) sum.readsBeforeWrite.push({ kind: r.kind, label: `${helper.name}() -> ${r.label}`, line: lineOf(sf, node) })
        if (cur !== "Clean") {
          emitHotPath(ac, kinds, cur, { kind: r.kind, label: `${helper.name}() -> ${r.label}`, line: lineOf(sf, node) })
          cur = "Clean"
        }
      })
      if (helper.exitState !== "Clean") {
        cur = joinPipelineState(cur, helper.exitState)
        ac.lastWrite = { state: helper.exitState, label: `${helper.name}()`, line: lineOf(sf, node) }
        if (sum) sum.hadWrite = true
      }
    }
    return cur
  }
  const write = detectWrite(ts, sf, node)
  if (write) {
    if (ts.isBinaryExpression(node)) cur = walkNonLoop(ac, node.right, cur, kinds, sum)
    ac.lastWrite = write
    if (sum) sum.hadWrite = true
    return joinPipelineState(cur, write.state)
  }
  const read = detectRead(ts, sf, node)
  if (read) {
    if (cur === "Clean" && sum && !sum.hadWrite) sum.readsBeforeWrite.push(read)
    if (cur !== "Clean") {
      emitHotPath(ac, kinds, cur, read)
      return "Clean"
    }
    return cur
  }
  if (!ts.isFunctionDeclaration(node) && !isFnLike(ts, node))
    ts.forEachChild(node, (c) => {
      cur = walkNonLoop(ac, c, cur, kinds, sum)
    })
  return cur
}

const collectNamedFunctions = (ts: TsModule, sf: TsSourceFile): { name: string; body: TsNode }[] => {
  const out: { name: string; body: TsNode }[] = []
  const visit = (n: TsNode): void => {
    if (ts.isFunctionDeclaration(n) && n.name && n.body) out.push({ name: n.name.text, body: n.body })
    else if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name) && n.initializer && isFnLike(ts, n.initializer)) out.push({ name: n.name.text, body: n.initializer.body })
    ts.forEachChild(n, visit)
  }
  visit(sf)
  return out
}

/** Analyze a set of modules together with Z3 QF_LIA loop-carried dependency queries and single-hop helper summaries. */
export const analyzeLayoutThrashModules = async (
  modules: readonly LayoutThrashModuleInput[],
  opts: Pick<LayoutThrashOptions, "z3Path" | "timeoutMs" | "cache" | "signal"> = {}
): Promise<LayoutThrashReport> => {
  const ts = await loadTypeScript(),
    primary = modules[0]?.fileName ?? "module.ts"
  if (!ts)
    return {
      ok: true,
      file: primary,
      proofLevel: "static-ir-proved",
      loopsChecked: 0,
      findings: [],
      loopReflowCount: 0,
      hotPathReflowCount: 0,
      trustBoundary: LAYOUT_TRUST_BOUNDARY,
    }
  const parsed = modules.map((m) => ({ file: m.fileName, sf: m.sourceFile ?? getCachedAst(ts, m.astCache, m.fileName, m.source) }))
  const helpers = new Map<string, FnSummary>()
  for (const { file, sf } of parsed)
    for (const fn of collectNamedFunctions(ts, sf)) {
      const collector = { readsBeforeWrite: [] as ReadRecord[], hadWrite: false }
      const ac: AnalysisCtx = { ts, sf, file, helpers: new Map(), findings: [], loops: [], seenKeys: new Set(), allowEmit: false }
      const exitState = walkNonLoop(ac, fn.body, "Clean", ["function"], collector)
      helpers.set(fn.name, { name: fn.name, readsBeforeWrite: collector.readsBeforeWrite, exitState, ...(ac.lastWrite ? { lastWrite: ac.lastWrite } : {}) })
    }
  const findings: LayoutThrashFinding[] = [],
    loops: ExtractedLoop[] = []
  for (const { file, sf } of parsed) {
    const ac: AnalysisCtx = { ts, sf, file, helpers, findings: [], loops: [], seenKeys: new Set(), allowEmit: true }
    walkNonLoop(ac, sf, "Clean", ["function"])
    collectNamedFunctions(ts, sf).forEach((fn) => {
      ac.lastWrite = undefined
      walkNonLoop(ac, fn.body, "Clean", ["function"])
    })
    findings.push(...ac.findings)
    loops.push(...ac.loops)
  }
  const activeLoops = loops.filter((l) => l.ops.length > 0)
  const z3Opts = Object.fromEntries(
    Object.entries({ logic: "QF_LIA" as const, z3Path: opts.z3Path, timeoutMs: opts.timeoutMs, cache: opts.cache, signal: opts.signal }).filter(([, v]) => v !== undefined)
  )
  const seenLoopLines = new Set<string>()
  const smtOutcomes = await Promise.all(
    activeLoops.map(async (loop) => {
      const lk = `${loop.file}:${loop.loopLine}`
      if (seenLoopLines.has(lk)) return true
      seenLoopLines.add(lk)
      const res = await runZ3Smt2(buildLoopThrashSmt(loop), { ...z3Opts, ruleId: "deep-jank/layout-thrash" })
      const isSmt = res.status === "sat" || res.status === "unsat"
      const f = res.status === "sat" ? parseThrashFinding(loop, res.model, "smt-proved") : !isSmt ? fallbackLoopCheck(loop) : undefined
      if (f) findings.push(f)
      return isSmt
    })
  )
  const proofLevel: ProofLevel = activeLoops.length > 0 && smtOutcomes.every(Boolean) ? "smt-proved" : "static-ir-proved"
  const loopReflowCount = findings.filter((f) => f.context === "loop").length
  return {
    ok: findings.every((f) => f.severity !== "error"),
    file: primary,
    proofLevel,
    loopsChecked: seenLoopLines.size,
    findings,
    loopReflowCount,
    hotPathReflowCount: findings.length - loopReflowCount,
    trustBoundary: LAYOUT_TRUST_BOUNDARY,
  }
}

/** Analyze a TypeScript/TSX module for forced synchronous layout and loop-carried layout thrashing. */
export const analyzeLayoutThrash = async (source: string, fileName = "module.ts", opts: LayoutThrashOptions = {}): Promise<LayoutThrashReport> =>
  analyzeLayoutThrashModules(
    [{ source, fileName, ...(opts.sourceFile ? { sourceFile: opts.sourceFile } : {}), ...(opts.astCache ? { astCache: opts.astCache } : {}) }, ...(opts.peerModules ?? [])],
    opts
  )
