// Layout-invalidation lattice, guard extraction, and Z3 QF_LIA SMT builders for layout-thrash verification.
import type { ProofLevel } from "../../../receipt"
import { unwrapExpr } from "../../ast-utils"

export { unwrapExpr }

type TsModule = typeof import("typescript")
type TsNode = import("typescript").Node
type TsExpr = import("typescript").Expression
type TsSourceFile = import("typescript").SourceFile

/** Rendering pipeline invalidation lattice: Clean < DirtyStyle < DirtyLayout. */
export type PipelineState = "Clean" | "DirtyStyle" | "DirtyLayout"
/** Execution context enclosing a forced synchronous layout read. */
export type ThrashContext = "loop" | "raf" | "useLayoutEffect" | "event-handler" | "function"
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
export interface ReadRecord {
  readonly kind: "layout" | "style"
  readonly label: string
  readonly line: number
}
export interface WriteRecord {
  readonly state: PipelineState
  readonly label: string
  readonly line: number
}
export interface GuardLit {
  readonly key: string
  readonly condText: string
  readonly negated: boolean
  readonly invariant: boolean
  readonly cmpBase?: string
  readonly cmpLit?: string
}
export interface LoopOp {
  readonly kind: "read" | "write"
  readonly readKind?: "layout" | "style"
  readonly writeState?: PipelineState
  readonly label: string
  readonly line: number
  readonly guards: readonly GuardLit[]
}
export interface ExtractedLoop {
  readonly file: string
  readonly loopLine: number
  readonly entryState: PipelineState
  readonly ops: readonly LoopOp[]
}

const STATE_RANK: Readonly<Record<PipelineState, number>> = { Clean: 0, DirtyStyle: 1, DirtyLayout: 2 }
const RANK_STATE: readonly PipelineState[] = ["Clean", "DirtyStyle", "DirtyLayout"]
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
export const DOM_MUT_METHODS = new Set(["appendChild", "insertBefore", "removeChild", "replaceChild", "append", "prepend", "replaceChildren"])
export const DOM_MUT_PROPS = new Set(["innerHTML", "outerHTML", "textContent", "innerText"])
export const LAYOUT_READ_PROPS = new Set([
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
export const LAYOUT_READ_METHODS = new Set(["getBoundingClientRect", "getClientRects"])

const isLayoutStyleProp = (prop: string): boolean =>
  LAYOUT_STYLE_PROPS.has(prop) ||
  (prop !== "borderColor" &&
    prop !== "borderRadius" &&
    LAYOUT_STYLE_PREFIXES.some((p) => prop.startsWith(p) && prop.length > p.length && prop[p.length] === prop[p.length]?.toUpperCase()))
/** Classify a DOM write expression text into the pipeline state it invalidates. */
export const classifyLayoutWrite = (targetKind: "style" | "class" | "dom", member: string): PipelineState | undefined =>
  targetKind === "style"
    ? isLayoutStyleProp(member)
      ? "DirtyLayout"
      : undefined
    : targetKind === "class"
      ? "DirtyStyle"
      : DOM_MUT_METHODS.has(member) || DOM_MUT_PROPS.has(member)
        ? "DirtyLayout"
        : undefined
/** Classify a DOM read member name into whether it forces layout or style recalculation. */
export const classifyLayoutRead = (member: string): "layout" | "style" | undefined =>
  LAYOUT_READ_PROPS.has(member) || LAYOUT_READ_METHODS.has(member) ? "layout" : member === "getComputedStyle" ? "style" : undefined

export const isFnLike = (ts: TsModule, node: TsNode): node is import("typescript").ArrowFunction | import("typescript").FunctionExpression =>
  ts.isArrowFunction(node) || ts.isFunctionExpression(node)

export const collectVariantVars = (ts: TsModule, root: TsNode, extra: readonly string[]): Set<string> => {
  const vars = new Set<string>(extra)
  const visit = (n: TsNode): void => {
    if (ts.isBinaryExpression(n) && n.operatorToken.kind >= ts.SyntaxKind.FirstAssignment && n.operatorToken.kind <= ts.SyntaxKind.LastAssignment) {
      const lhs = unwrapExpr(ts, n.left)
      if (ts.isIdentifier(lhs)) vars.add(lhs.text)
    } else if ((ts.isPrefixUnaryExpression(n) || ts.isPostfixUnaryExpression(n)) && (n.operator === ts.SyntaxKind.PlusPlusToken || n.operator === ts.SyntaxKind.MinusMinusToken)) {
      const op = unwrapExpr(ts, n.operand)
      if (ts.isIdentifier(op)) vars.add(op.text)
    } else if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name)) vars.add(n.name.text)
    ts.forEachChild(n, visit)
  }
  visit(root)
  return vars
}
export const loopHeaderVars = (ts: TsModule, node: TsNode): string[] => {
  if ((ts.isForStatement(node) || ts.isForOfStatement(node) || ts.isForInStatement(node)) && node.initializer && ts.isVariableDeclarationList(node.initializer)) {
    return node.initializer.declarations.filter((d) => ts.isIdentifier(d.name)).map((d) => (d.name as import("typescript").Identifier).text)
  }
  return isFnLike(ts, node) ? node.parameters.filter((p) => ts.isIdentifier(p.name)).map((p) => (p.name as import("typescript").Identifier).text) : []
}
export const makeGuardLit = (ts: TsModule, sf: TsSourceFile, rawExpr: TsExpr, negBranch: boolean, variantVars: ReadonlySet<string>): GuardLit => {
  let e = unwrapExpr(ts, rawExpr),
    neg = negBranch,
    cmpBase: string | undefined,
    cmpLit: string | undefined
  while (ts.isPrefixUnaryExpression(e) && e.operator === ts.SyntaxKind.ExclamationToken) {
    neg = !neg
    e = unwrapExpr(ts, e.operand)
  }
  let canonical = e.getText(sf).replace(/\s+/g, " ").trim()
  if (ts.isBinaryExpression(e) && (e.operatorToken.kind === ts.SyntaxKind.EqualsEqualsEqualsToken || e.operatorToken.kind === ts.SyntaxKind.ExclamationEqualsEqualsToken)) {
    const l = unwrapExpr(ts, e.left),
      r = unwrapExpr(ts, e.right),
      isNeq = e.operatorToken.kind === ts.SyntaxKind.ExclamationEqualsEqualsToken
    if (ts.isStringLiteralLike(r) || ts.isNumericLiteral(r)) {
      cmpBase = l.getText(sf).trim()
      cmpLit = r.getText(sf).trim()
      canonical = `${cmpBase} === ${cmpLit}`
      if (isNeq) neg = !neg
    } else if (ts.isStringLiteralLike(l) || ts.isNumericLiteral(l)) {
      cmpBase = r.getText(sf).trim()
      cmpLit = l.getText(sf).trim()
      canonical = `${cmpBase} === ${cmpLit}`
      if (isNeq) neg = !neg
    }
  }
  let hasCall = false,
    usesVariant = false
  const scan = (n: TsNode): void => {
    if (ts.isCallExpression(n)) hasCall = true
    if (ts.isIdentifier(n) && variantVars.has(n.text)) usesVariant = true
    ts.forEachChild(n, scan)
  }
  scan(e)
  return { key: canonical, condText: canonical, negated: neg, invariant: !hasCall && !usesVariant, ...(cmpBase !== undefined && cmpLit !== undefined ? { cmpBase, cmpLit } : {}) }
}

export const buildLoopThrashSmt = (loop: ExtractedLoop): string => {
  const entryRank = STATE_RANK[loop.entryState],
    lines = ["(set-logic QF_LIA)"]
  const guardIds = new Map<string, number>(),
    cmpGroups = new Map<string, { lit: string; symK: string; symKp1: string; invariant: boolean }[]>()
  const getGuardVar = (g: GuardLit, iter: "k" | "kp1"): string => {
    let idx = guardIds.get(g.key)
    if (idx === undefined) {
      idx = guardIds.size
      guardIds.set(g.key, idx)
      if (g.invariant) lines.push(`(declare-const g_inv_${idx} Bool)`)
      else lines.push(`(declare-const g_k_${idx} Bool)`, `(declare-const g_kp1_${idx} Bool)`)
      if (g.cmpBase !== undefined && g.cmpLit !== undefined) {
        cmpGroups.set(g.cmpBase, [
          ...(cmpGroups.get(g.cmpBase) ?? []),
          { lit: g.cmpLit, symK: g.invariant ? `g_inv_${idx}` : `g_k_${idx}`, symKp1: g.invariant ? `g_inv_${idx}` : `g_kp1_${idx}`, invariant: g.invariant },
        ])
      }
    }
    const sym = g.invariant ? `g_inv_${idx}` : `g_${iter}_${idx}`
    return g.negated ? `(not ${sym})` : sym
  }
  const guardExpr = (gs: readonly GuardLit[], iter: "k" | "kp1"): string =>
    gs.length === 0 ? "true" : gs.length === 1 ? getGuardVar(gs[0]!, iter) : `(and ${gs.map((g) => getGuardVar(g, iter)).join(" ")})`
  const emitMutex = (bothIters: boolean): void => {
    for (const entries of cmpGroups.values())
      for (let i = 0; i < entries.length; i += 1)
        for (let j = i + 1; j < entries.length; j += 1) {
          if (entries[i]!.lit === entries[j]!.lit) continue
          lines.push(`(assert (not (and ${entries[i]!.symK} ${entries[j]!.symK})))`)
          if (bothIters && (!entries[i]!.invariant || !entries[j]!.invariant)) lines.push(`(assert (not (and ${entries[i]!.symKp1} ${entries[j]!.symKp1})))`)
        }
  }
  const hasReads = loop.ops.some((o) => o.kind === "read"),
    hasWrites = loop.ops.some((o) => o.kind === "write")
  lines.push("(declare-const s_0 Int)", `(assert (= s_0 ${entryRank}))`)
  let step = 0
  if (!hasReads) {
    lines.push("(declare-const read_fired Bool)", "(assert (not read_fired))")
    for (const op of loop.ops)
      if (op.kind === "write") {
        const next = step + 1,
          w = STATE_RANK[op.writeState ?? "DirtyLayout"]
        lines.push(`(declare-const s_${next} Int)`, `(assert (= s_${next} (ite ${guardExpr(op.guards, "k")} (ite (> ${w} s_${step}) ${w} s_${step}) s_${step})))`)
        step = next
      }
    emitMutex(false)
    lines.push(`(assert (and (> s_${step} 0) read_fired))`, "(check-sat)")
    return lines.join("\n")
  }
  if (!hasWrites && entryRank === 0) {
    lines.push("(declare-const read_fired Bool)", "(assert read_fired)", "(assert (and (> s_0 0) read_fired))", "(check-sat)")
    return lines.join("\n")
  }
  const thrVars: string[] = []
  for (const iter of ["k", "kp1"] as const)
    loop.ops.forEach((op, opIdx) => {
      const g = guardExpr(op.guards, iter),
        next = step + 1
      if (op.kind === "write") {
        const w = STATE_RANK[op.writeState ?? "DirtyLayout"]
        lines.push(`(declare-const s_${next} Int)`, `(assert (= s_${next} (ite ${g} (ite (> ${w} s_${step}) ${w} s_${step}) s_${step})))`)
      } else {
        const tv = `thr_${iter}_${opIdx}`
        thrVars.push(tv)
        lines.push(`(declare-const ${tv} Bool)`, `(assert (= ${tv} (and ${g} (> s_${step} 0))))`, `(declare-const s_${next} Int)`, `(assert (= s_${next} (ite ${tv} 0 s_${step})))`)
      }
      step = next
    })
  emitMutex(true)
  lines.push(`(assert ${thrVars.length === 1 ? thrVars[0]! : `(or ${thrVars.join(" ")})`})`, "(check-sat)", "(get-model)")
  return lines.join("\n")
}

const fmtGuardClause = (gs: readonly GuardLit[]): string => (gs.length === 0 ? "" : ` when ${gs.map((g) => (g.negated ? `not (${g.condText})` : `(${g.condText})`)).join(" and ")}`)
export const parseThrashFinding = (loop: ExtractedLoop, model: string | undefined, level: ProofLevel): LayoutThrashFinding | undefined => {
  const nOps = loop.ops.length
  let hit: { iter: "k" | "kp1"; opIdx: number; stepBefore: number } | undefined
  if (model) {
    for (const iter of ["k", "kp1"] as const)
      for (let opIdx = 0; opIdx < nOps; opIdx += 1) {
        if (new RegExp(`\\(define-fun\\s+thr_${iter}_${opIdx}\\s+\\(\\)\\s+Bool\\s+true\\)`).test(model)) {
          hit = { iter, opIdx, stepBefore: (iter === "k" ? 0 : nOps) + opIdx }
          break
        }
      }
  }
  const readOp = hit ? loop.ops[hit.opIdx]! : loop.ops.find((o) => o.kind === "read")
  if (!readOp) return undefined
  const sMatch = hit && model ? new RegExp(`\\(define-fun\\s+s_${hit.stepBefore}\\s+\\(\\)\\s+Int\\s+(\\d+)\\)`).exec(model) : null
  const stateAtRead: PipelineState = RANK_STATE[sMatch?.[1] ? Number(sMatch[1]) : 2] ?? "DirtyLayout"
  const loopCarried = hit ? hit.iter === "kp1" : true
  const writeOp = [...loop.ops].reverse().find((o) => o.kind === "write")
  const writerDesc = writeOp ? `'${writeOp.label}' (line ${writeOp.line})${fmtGuardClause(writeOp.guards)}` : stateAtRead
  const code: LayoutThrashFinding["code"] = readOp.readKind === "style" && stateAtRead === "DirtyStyle" ? "forced-style-recalc-loop" : "forced-reflow-loop-cycle"
  const cycleWitness = `Loop at line ${loop.loopLine} (${loopCarried ? "back-edge iteration k -> k+1" : "iteration k"}): ${writerDesc} invalidates pipeline state, then '${readOp.label}' (line ${readOp.line})${fmtGuardClause(readOp.guards)} forces synchronous ${readOp.readKind ?? "layout"} flush.`
  const message = loopCarried
    ? `O(N) forced synchronous reflow cycle (loop-carried): ${readOp.label} runs in ${stateAtRead} invalidated by ${writeOp ? `${writeOp.label} (line ${writeOp.line})` : stateAtRead} from the previous iteration.`
    : `O(N) forced synchronous reflow inside loop: ${readOp.label} runs in ${stateAtRead} after ${writeOp ? `${writeOp.label} (line ${writeOp.line})` : stateAtRead}.`
  return { code, severity: "error", file: loop.file, line: readOp.line, property: readOp.label, stateAtRead, context: "loop", loopCarried, message, level, cycleWitness }
}

export const fallbackLoopCheck = (loop: ExtractedLoop): LayoutThrashFinding | undefined => {
  let state = loop.entryState
  for (const pass of [0, 1])
    for (const op of loop.ops) {
      if (op.kind === "write") state = joinPipelineState(state, op.writeState ?? "DirtyLayout")
      else if (state !== "Clean") {
        const hit = parseThrashFinding(loop, undefined, "static-ir-proved")
        return hit ? { ...hit, line: op.line, property: op.label, stateAtRead: state, loopCarried: pass === 1 } : undefined
      }
    }
  return undefined
}
