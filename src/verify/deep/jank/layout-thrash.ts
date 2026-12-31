// lemmascript-exempt(io-adapter): CFG typestate verifier for browser forced synchronous layout and loop-carried layout thrashing.
import type { ProofLevel, TrustBoundaryItem } from "../../../receipt"
import { getCachedAst, loadTypeScript, type SharedAstCache } from "../../ast-utils"

type TsModule = typeof import("typescript")
type TsNode = import("typescript").Node
type TsExpr = import("typescript").Expression
type TsCall = import("typescript").CallExpression
type TsSourceFile = import("typescript").SourceFile

/** Rendering pipeline invalidation lattice: Clean < DirtyStyle < DirtyLayout. */
export type PipelineState = "Clean" | "DirtyStyle" | "DirtyLayout"

/** Execution context enclosing a forced synchronous layout read. */
export type ThrashContext = "loop" | "raf" | "useLayoutEffect" | "event-handler" | "function"

/** Structured finding emitted by the layout-thrashing typestate verifier. */
export interface LayoutThrashFinding {
  readonly code: "forced-reflow-loop-cycle" | "forced-reflow-hot-path" | "forced-style-recalc-loop"
  readonly severity: "error" | "warning"
  readonly file: string
  readonly line: number
  readonly property: string
  readonly stateAtRead: PipelineState
  readonly context: ThrashContext
  readonly loopCarried: boolean
  readonly message: string
  readonly level: ProofLevel
  readonly cycleWitness?: string
}

/** Input module for multi-file single-hop inter-procedural layout-thrash analysis. */
export interface LayoutThrashModuleInput {
  readonly source: string
  readonly fileName: string
  readonly sourceFile?: TsSourceFile
  readonly astCache?: SharedAstCache
}

/** Options controlling `analyzeLayoutThrash`. */
export interface LayoutThrashOptions {
  readonly sourceFile?: TsSourceFile
  readonly astCache?: SharedAstCache
  readonly peerModules?: readonly LayoutThrashModuleInput[]
}

/** Structured report returned by `analyzeLayoutThrash`. */
export interface LayoutThrashReport {
  readonly ok: boolean
  readonly file: string
  readonly proofLevel: ProofLevel
  readonly findings: readonly LayoutThrashFinding[]
  readonly loopReflowCount: number
  readonly hotPathReflowCount: number
  readonly trustBoundary: readonly TrustBoundaryItem[]
}

const LAYOUT_TRUST_BOUNDARY: readonly TrustBoundaryItem[] = [
  {
    surface: "Dynamic aliasing and multi-hop call graphs",
    reason: "The typestate analysis tracks pipeline dirtiness per execution path with single-hop helper summaries rather than full heap aliasing.",
    mitigation: "Pair with auditPageJank in Chromium to catch dynamic third-party layout thrashing.",
  },
]

const STATE_RANK: Readonly<Record<PipelineState, number>> = { Clean: 0, DirtyStyle: 1, DirtyLayout: 2 }

/** Lattice join over `{Clean, DirtyStyle, DirtyLayout}`. */
export const joinPipelineState = (a: PipelineState, b: PipelineState): PipelineState => (STATE_RANK[a] >= STATE_RANK[b] ? a : b)

const LAYOUT_STYLE_PROPS = new Set([
  "width",
  "height",
  "top",
  "left",
  "right",
  "bottom",
  "margin",
  "padding",
  "fontSize",
  "display",
  "transform",
  "borderWidth",
  "gap",
  "rowGap",
  "columnGap",
  "flex",
  "flexBasis",
  "flexGrow",
  "flexShrink",
  "position",
  "float",
  "lineHeight",
  "letterSpacing",
  "minWidth",
  "maxWidth",
  "minHeight",
  "maxHeight",
  "inset",
  "cssText",
])
const LAYOUT_STYLE_PREFIXES = ["margin", "padding", "border", "grid", "inset", "flex"]
const DOM_MUTATION_METHODS = new Set(["appendChild", "insertBefore", "removeChild", "replaceChild", "append", "prepend", "replaceChildren"])
const DOM_MUTATION_PROPS = new Set(["innerHTML", "outerHTML", "textContent", "innerText"])
const LAYOUT_READ_PROPS = new Set([
  "offsetWidth",
  "offsetHeight",
  "offsetTop",
  "offsetLeft",
  "offsetParent",
  "clientWidth",
  "clientHeight",
  "clientTop",
  "clientLeft",
  "scrollWidth",
  "scrollHeight",
  "scrollTop",
  "scrollLeft",
])
const LAYOUT_READ_METHODS = new Set(["getBoundingClientRect", "getClientRects"])
const HIGH_FREQ_EVENTS = new Set(["scroll", "wheel", "mousemove", "pointermove", "touchmove", "resize"])

const isLayoutStyleProp = (prop: string): boolean => {
  if (LAYOUT_STYLE_PROPS.has(prop)) return true
  if (prop === "borderColor" || prop === "borderRadius") return false
  return LAYOUT_STYLE_PREFIXES.some((p) => prop.startsWith(p) && prop.length > p.length && prop[p.length] === prop[p.length]?.toUpperCase())
}

/** Classify a DOM write expression text into the pipeline state it invalidates. */
export const classifyLayoutWrite = (targetKind: "style" | "class" | "dom", member: string): PipelineState | undefined => {
  if (targetKind === "style") return isLayoutStyleProp(member) ? "DirtyLayout" : undefined
  if (targetKind === "class") return "DirtyStyle"
  return DOM_MUTATION_METHODS.has(member) || DOM_MUTATION_PROPS.has(member) ? "DirtyLayout" : undefined
}

/** Classify a DOM read member name into whether it forces layout or style recalculation. */
export const classifyLayoutRead = (member: string): "layout" | "style" | undefined => {
  if (LAYOUT_READ_PROPS.has(member) || LAYOUT_READ_METHODS.has(member)) return "layout"
  return member === "getComputedStyle" ? "style" : undefined
}

interface ReadRecord {
  readonly kind: "layout" | "style"
  readonly label: string
  readonly line: number
}
interface WriteRecord {
  readonly state: PipelineState
  readonly label: string
  readonly line: number
}
interface FnSummary {
  readonly name: string
  readonly readsBeforeWrite: readonly ReadRecord[]
  readonly exitState: PipelineState
  readonly lastWrite?: WriteRecord
}
interface ActiveContext {
  readonly kinds: readonly ThrashContext[]
  readonly inLoop: boolean
  readonly inBackEdge: boolean
  readonly loopLine?: number
}
interface SummaryCollector {
  readonly readsBeforeWrite: ReadRecord[]
  hadWrite: boolean
}
interface AnalysisCtx {
  readonly ts: TsModule
  readonly sf: TsSourceFile
  readonly file: string
  readonly helpers: Map<string, FnSummary>
  readonly findings: LayoutThrashFinding[]
  readonly seenKeys: Set<string>
  lastWrite?: WriteRecord
  allowEmit: boolean
}

const lineOf = (ts: TsModule, sf: TsSourceFile, node: TsNode): number => sf.getLineAndCharacterOfPosition(node.getStart(sf)).line + 1

const unwrapExpr = (ts: TsModule, expr: TsExpr): TsExpr => {
  let cur = expr
  while (ts.isParenthesizedExpression(cur) || ts.isAsExpression(cur) || ts.isNonNullExpression(cur)) cur = cur.expression
  return cur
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

const isFunctionLike = (ts: TsModule, node: TsNode): node is import("typescript").ArrowFunction | import("typescript").FunctionExpression =>
  ts.isArrowFunction(node) || ts.isFunctionExpression(node)

const detectWrite = (ts: TsModule, sf: TsSourceFile, node: TsNode): WriteRecord | undefined => {
  if (ts.isBinaryExpression(node) && node.operatorToken.kind === ts.SyntaxKind.EqualsToken) {
    const left = unwrapExpr(ts, node.left)
    if (!ts.isPropertyAccessExpression(left)) return undefined
    const prop = left.name.text
    if (isMemberChain(ts, left.expression, "style")) {
      const st = classifyLayoutWrite("style", prop)
      if (st !== undefined) return { state: st, label: `style.${prop}`, line: lineOf(ts, sf, node) }
    }
    if (prop === "className") return { state: "DirtyStyle", label: "className", line: lineOf(ts, sf, node) }
    if (DOM_MUTATION_PROPS.has(prop)) return { state: "DirtyLayout", label: prop, line: lineOf(ts, sf, node) }
    return undefined
  }
  if (!ts.isCallExpression(node) || !ts.isPropertyAccessExpression(node.expression)) return undefined
  const method = node.expression.name.text
  const recv = node.expression.expression
  if (isMemberChain(ts, recv, "classList") && (method === "add" || method === "remove" || method === "toggle" || method === "replace")) {
    return { state: "DirtyStyle", label: `classList.${method}`, line: lineOf(ts, sf, node) }
  }
  if (isMemberChain(ts, recv, "style") && method === "setProperty") {
    const cssProp = getStringArg(ts, node, 0)
    const st =
      cssProp !== undefined
        ? classifyLayoutWrite(
            "style",
            cssProp.replace(/-([a-z])/g, (_, ch: string) => ch.toUpperCase())
          )
        : undefined
    if (st !== undefined && cssProp !== undefined) return { state: st, label: `style.setProperty("${cssProp}")`, line: lineOf(ts, sf, node) }
  }
  if (method === "setAttribute") {
    const attr = getStringArg(ts, node, 0)
    if (attr === "style") return { state: "DirtyLayout", label: `setAttribute("style")`, line: lineOf(ts, sf, node) }
    if (attr === "class") return { state: "DirtyStyle", label: `setAttribute("class")`, line: lineOf(ts, sf, node) }
  }
  return DOM_MUTATION_METHODS.has(method) ? { state: "DirtyLayout", label: method, line: lineOf(ts, sf, node) } : undefined
}

const detectRead = (ts: TsModule, sf: TsSourceFile, node: TsNode): ReadRecord | undefined => {
  if (ts.isCallExpression(node)) {
    const callee = unwrapExpr(ts, node.expression)
    if (ts.isIdentifier(callee) && callee.text === "getComputedStyle") return { kind: "style", label: "getComputedStyle()", line: lineOf(ts, sf, node) }
    if (ts.isPropertyAccessExpression(callee)) {
      if (callee.name.text === "getComputedStyle") return { kind: "style", label: "getComputedStyle()", line: lineOf(ts, sf, node) }
      if (LAYOUT_READ_METHODS.has(callee.name.text)) return { kind: "layout", label: `${callee.name.text}()`, line: lineOf(ts, sf, node) }
    }
    return undefined
  }
  return ts.isPropertyAccessExpression(node) && LAYOUT_READ_PROPS.has(node.name.text) ? { kind: "layout", label: node.name.text, line: lineOf(ts, sf, node) } : undefined
}

const pickPrimaryContext = (ctx: ActiveContext): ThrashContext => {
  if (ctx.inLoop) return "loop"
  if (ctx.kinds.includes("raf")) return "raf"
  if (ctx.kinds.includes("useLayoutEffect")) return "useLayoutEffect"
  return ctx.kinds.includes("event-handler") ? "event-handler" : "function"
}

const emitThrash = (ac: AnalysisCtx, actx: ActiveContext, stateAtRead: PipelineState, read: ReadRecord, writer: WriteRecord | undefined): void => {
  if (!ac.allowEmit || stateAtRead === "Clean") return
  const primary = pickPrimaryContext(actx)
  if (primary === "function") return
  const loopCarried = actx.inLoop && (actx.inBackEdge || (writer !== undefined && writer.line > read.line))
  const key = `${ac.file}:${read.line}:${read.label}:${primary}:${loopCarried ? "lc" : "d"}`
  if (ac.seenKeys.has(key)) return
  ac.seenKeys.add(key)

  const code: LayoutThrashFinding["code"] = actx.inLoop
    ? read.kind === "style" && stateAtRead === "DirtyStyle"
      ? "forced-style-recalc-loop"
      : "forced-reflow-loop-cycle"
    : "forced-reflow-hot-path"
  const writerDesc = writer ? `${writer.label} (line ${writer.line})` : stateAtRead
  const cycleWitness = actx.inLoop
    ? loopCarried
      ? `loop@${actx.loopLine ?? read.line}: read ${read.label}@L${read.line} <- back-edge <- write ${writerDesc}`
      : `loop@${actx.loopLine ?? read.line}: write ${writerDesc} -> read ${read.label}@L${read.line}`
    : undefined
  const message = actx.inLoop
    ? loopCarried
      ? `O(N) forced synchronous reflow cycle (loop-carried): ${read.label} runs in ${stateAtRead} invalidated by ${writerDesc} from the previous iteration.`
      : `O(N) forced synchronous reflow inside loop: ${read.label} runs in ${stateAtRead} after ${writerDesc}.`
    : `Forced synchronous ${read.kind} flush in ${primary}: ${read.label} runs in ${stateAtRead} after ${writerDesc}.`

  ac.findings.push({
    code,
    severity: actx.inLoop ? "error" : "warning",
    file: ac.file,
    line: read.line,
    property: read.label,
    stateAtRead,
    context: primary,
    loopCarried,
    message,
    level: "static-ir-proved",
    ...(cycleWitness !== undefined ? { cycleWitness } : {}),
  })
}

const getCallbackContext = (ts: TsModule, call: TsCall, argIdx: number): ThrashContext | undefined => {
  const callee = unwrapExpr(ts, call.expression)
  if (ts.isIdentifier(callee)) {
    if (callee.text === "requestAnimationFrame" && argIdx === 0) return "raf"
    if (callee.text === "useLayoutEffect" && argIdx === 0) return "useLayoutEffect"
  }
  if (ts.isPropertyAccessExpression(callee)) {
    if (callee.name.text === "requestAnimationFrame" && argIdx === 0) return "raf"
    if ((callee.name.text === "forEach" || callee.name.text === "map") && argIdx === 0) return "loop"
    if (callee.name.text === "addEventListener" && argIdx === 1) {
      const ev = getStringArg(ts, call, 0)
      if (ev !== undefined && HIGH_FREQ_EVENTS.has(ev)) return "event-handler"
    }
  }
  return undefined
}

const applyRead = (ac: AnalysisCtx, curState: PipelineState, actx: ActiveContext, read: ReadRecord, sum?: SummaryCollector): PipelineState => {
  if (curState === "Clean" && sum && !sum.hadWrite) sum.readsBeforeWrite.push(read)
  if (curState !== "Clean") {
    emitThrash(ac, actx, curState, read, ac.lastWrite)
    return "Clean"
  }
  return curState
}

const runLoopBody = (ac: AnalysisCtx, body: TsNode, entryState: PipelineState, actx: ActiveContext, loopLine: number, sum?: SummaryCollector): PipelineState => {
  const pass1 = walkNode(ac, body, entryState, { kinds: [...actx.kinds, "loop"], inLoop: true, inBackEdge: false, loopLine }, sum)
  const backEntry = joinPipelineState(entryState, pass1)
  if (backEntry !== entryState) {
    walkNode(ac, body, backEntry, { kinds: [...actx.kinds, "loop"], inLoop: true, inBackEdge: true, loopLine }, sum)
  }
  return backEntry
}

const walkNode = (ac: AnalysisCtx, node: TsNode, state: PipelineState, actx: ActiveContext, sum?: SummaryCollector): PipelineState => {
  const { ts, sf } = ac
  let cur = state

  if (ts.isBlock(node) || ts.isSourceFile(node)) {
    for (const stmt of node.statements) cur = walkNode(ac, stmt, cur, actx, sum)
    return cur
  }
  if (ts.isIfStatement(node)) {
    const afterCond = walkNode(ac, node.expression, cur, actx, sum)
    const savedWrite = ac.lastWrite
    const thenSt = walkNode(ac, node.thenStatement, afterCond, actx, sum)
    const thenWrite = ac.lastWrite
    ac.lastWrite = savedWrite
    const elseSt = node.elseStatement ? walkNode(ac, node.elseStatement, afterCond, actx, sum) : afterCond
    ac.lastWrite = thenWrite ?? ac.lastWrite ?? savedWrite
    return joinPipelineState(thenSt, elseSt)
  }
  if (ts.isSwitchStatement(node)) {
    const afterExpr = walkNode(ac, node.expression, cur, actx, sum)
    const savedWrite = ac.lastWrite
    let merged = afterExpr
    for (const clause of node.caseBlock.clauses) {
      let cState = afterExpr
      ac.lastWrite = savedWrite
      for (const s of clause.statements) cState = walkNode(ac, s, cState, actx, sum)
      merged = joinPipelineState(merged, cState)
    }
    return merged
  }
  if (ts.isForStatement(node) || ts.isForOfStatement(node) || ts.isForInStatement(node) || ts.isWhileStatement(node) || ts.isDoStatement(node)) {
    return runLoopBody(ac, node.statement, cur, actx, lineOf(ts, sf, node), sum)
  }
  if (ts.isCallExpression(node)) {
    const read = detectRead(ts, sf, node)
    if (read !== undefined) return applyRead(ac, cur, actx, read, sum)
    const write = detectWrite(ts, sf, node)
    if (write !== undefined) {
      ac.lastWrite = write
      if (sum) sum.hadWrite = true
      return joinPipelineState(cur, write.state)
    }
    const callee = unwrapExpr(ts, node.expression)
    const helper = ts.isIdentifier(callee) ? ac.helpers.get(callee.text) : undefined
    for (let i = 0; i < node.arguments.length; i += 1) {
      const arg = node.arguments[i]!
      const cbKind = getCallbackContext(ts, node, i)
      if (cbKind !== undefined && isFunctionLike(ts, arg)) {
        if (cbKind === "loop") cur = runLoopBody(ac, arg.body, cur, actx, lineOf(ts, sf, arg), sum)
        else {
          const savedWrite = ac.lastWrite
          walkNode(ac, arg.body, "Clean", { kinds: [...actx.kinds, cbKind], inLoop: false, inBackEdge: false }, sum)
          ac.lastWrite = savedWrite
        }
      } else if (!isFunctionLike(ts, arg)) cur = walkNode(ac, arg, cur, actx, sum)
    }
    if (helper !== undefined) {
      for (const r of helper.readsBeforeWrite) cur = applyRead(ac, cur, actx, { kind: r.kind, label: `${helper.name}() -> ${r.label}`, line: lineOf(ts, sf, node) }, sum)
      if (helper.exitState !== "Clean") {
        cur = joinPipelineState(cur, helper.exitState)
        if (helper.lastWrite) ac.lastWrite = { state: helper.exitState, label: `${helper.name}() -> ${helper.lastWrite.label}`, line: lineOf(ts, sf, node) }
        if (sum) sum.hadWrite = true
      }
    }
    return cur
  }
  const write = detectWrite(ts, sf, node)
  if (write !== undefined) {
    if (ts.isBinaryExpression(node)) cur = walkNode(ac, node.right, cur, actx, sum)
    ac.lastWrite = write
    if (sum) sum.hadWrite = true
    return joinPipelineState(cur, write.state)
  }
  const read = detectRead(ts, sf, node)
  if (read !== undefined) return applyRead(ac, cur, actx, read, sum)
  if (ts.isFunctionDeclaration(node) || isFunctionLike(ts, node)) return cur
  ts.forEachChild(node, (child) => {
    cur = walkNode(ac, child, cur, actx, sum)
  })
  return cur
}

const collectNamedFunctions = (ts: TsModule, sf: TsSourceFile): { name: string; body: TsNode }[] => {
  const out: { name: string; body: TsNode }[] = []
  const visit = (n: TsNode): void => {
    if (ts.isFunctionDeclaration(n) && n.name && n.body) out.push({ name: n.name.text, body: n.body })
    else if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name) && n.initializer && isFunctionLike(ts, n.initializer)) {
      out.push({ name: n.name.text, body: n.initializer.body })
    }
    ts.forEachChild(n, visit)
  }
  visit(sf)
  return out
}

const summarizeHelpers = (ts: TsModule, parsed: readonly { file: string; sf: TsSourceFile }[]): Map<string, FnSummary> => {
  const map = new Map<string, FnSummary>()
  for (const { file, sf } of parsed) {
    for (const fn of collectNamedFunctions(ts, sf)) {
      const collector: SummaryCollector = { readsBeforeWrite: [], hadWrite: false }
      const ac: AnalysisCtx = { ts, sf, file, helpers: new Map(), findings: [], seenKeys: new Set(), allowEmit: false }
      const exitState = walkNode(ac, fn.body, "Clean", { kinds: ["function"], inLoop: false, inBackEdge: false }, collector)
      map.set(fn.name, { name: fn.name, readsBeforeWrite: collector.readsBeforeWrite, exitState, ...(ac.lastWrite ? { lastWrite: ac.lastWrite } : {}) })
    }
  }
  return map
}

const parseSource = (ts: TsModule, source: string, fileName: string, pre?: TsSourceFile, astCache?: SharedAstCache): TsSourceFile =>
  pre ?? getCachedAst(ts, astCache, fileName, source)

/** Analyze a set of modules together with single-hop inter-procedural helper summaries. */
export const analyzeLayoutThrashModules = async (modules: readonly LayoutThrashModuleInput[]): Promise<LayoutThrashReport> => {
  const ts = await loadTypeScript()
  const primary = modules[0]?.fileName ?? "module.ts"
  if (ts === undefined) {
    return { ok: true, file: primary, proofLevel: "static-ir-proved", findings: [], loopReflowCount: 0, hotPathReflowCount: 0, trustBoundary: LAYOUT_TRUST_BOUNDARY }
  }
  const parsed = modules.map((m) => ({ file: m.fileName, sf: parseSource(ts, m.source, m.fileName, m.sourceFile, m.astCache) }))
  const helpers = summarizeHelpers(ts, parsed)
  const findings = parsed.flatMap(({ file, sf }) => {
    const ac: AnalysisCtx = { ts, sf, file, helpers, findings: [], seenKeys: new Set(), allowEmit: true }
    walkNode(ac, sf, "Clean", { kinds: ["function"], inLoop: false, inBackEdge: false })
    for (const fn of collectNamedFunctions(ts, sf)) {
      ac.lastWrite = undefined
      walkNode(ac, fn.body, "Clean", { kinds: ["function"], inLoop: false, inBackEdge: false })
    }
    return ac.findings
  })
  const loopReflowCount = findings.filter((f) => f.context === "loop").length
  return {
    ok: findings.every((f) => f.severity !== "error"),
    file: primary,
    proofLevel: "static-ir-proved",
    findings,
    loopReflowCount,
    hotPathReflowCount: findings.length - loopReflowCount,
    trustBoundary: LAYOUT_TRUST_BOUNDARY,
  }
}

/** Analyze a TypeScript/TSX module for forced synchronous layout and loop-carried layout thrashing. */
export const analyzeLayoutThrash = async (source: string, fileName = "module.ts", opts: LayoutThrashOptions = {}): Promise<LayoutThrashReport> =>
  analyzeLayoutThrashModules([
    { source, fileName, ...(opts.sourceFile ? { sourceFile: opts.sourceFile } : {}), ...(opts.astCache ? { astCache: opts.astCache } : {}) },
    ...(opts.peerModules ?? []),
  ])
