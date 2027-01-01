// Extracts AST-derived Exact machine descriptors from `init`/`update` tuple or reducer source files.
import { extractReducers } from "../../extract/reducers"
import { loadTypeScript, parseSourceFile, unwrapExpr } from "../../verify/ast-utils"
import type { ExactMachineKernelInput, ExactTransitionInput } from "./compose"

type Ts = typeof import("typescript")
type TsExpr = import("typescript").Expression
type TsNode = import("typescript").Node
const PHASE_KEY_RE = /^(?:phase|status|state|kind|tag|mode)$/
const CMD_CALL_RE = /\b(?:SendRequest|LogError)\b/

const isStrLit = (ts: Ts, e: TsExpr): e is import("typescript").StringLiteralLike => ts.isStringLiteral(e) || ts.isNoSubstitutionTemplateLiteral(e)
const readObjPhase = (ts: Ts, obj: import("typescript").ObjectLiteralExpression): string | undefined => {
  const hit = obj.properties.find((p): p is import("typescript").PropertyAssignment => ts.isPropertyAssignment(p) && ts.isIdentifier(p.name) && PHASE_KEY_RE.test(p.name.text))
  const v = hit !== undefined ? unwrapExpr(ts, hit.initializer) : undefined
  return v !== undefined && isStrLit(ts, v) ? v.text : undefined
}
const readPhaseNonStr = (ts: Ts, u: TsExpr): string | undefined => {
  const target = ts.isArrayLiteralExpression(u) ? u.elements[0] : undefined
  if (target !== undefined) return readPhaseExpr(ts, target)
  return ts.isObjectLiteralExpression(u) ? readObjPhase(ts, u) : undefined
}
const readPhaseExpr = (ts: Ts, expr: TsExpr): string | undefined => {
  const u = unwrapExpr(ts, expr)
  return isStrLit(ts, u) ? u.text : readPhaseNonStr(ts, u)
}
const retExprOf = (ts: Ts, body: import("typescript").ConciseBody): TsExpr | undefined =>
  ts.isBlock(body) ? body.statements.find((s): s is import("typescript").ReturnStatement => ts.isReturnStatement(s) && s.expression !== undefined)?.expression : body
const tupleHasCmd = (ts: Ts, sf: import("typescript").SourceFile, expr: TsExpr): boolean => {
  const u = unwrapExpr(ts, expr)
  return ts.isArrayLiteralExpression(u) && CMD_CALL_RE.test(u.elements[1]?.getText(sf) ?? "")
}
const isFnExpr = (ts: Ts, e: TsExpr): e is import("typescript").ArrowFunction | import("typescript").FunctionExpression => ts.isArrowFunction(e) || ts.isFunctionExpression(e)
const initPhaseOf = (ts: Ts, init: TsExpr): string | undefined => {
  const u = unwrapExpr(ts, init)
  const ret = isFnExpr(ts, u) ? retExprOf(ts, u.body) : u
  return ret !== undefined ? readPhaseExpr(ts, ret) : undefined
}

const collectTupleDecls = (ts: Ts, sf: import("typescript").SourceFile): { initial?: string; updateBody?: import("typescript").ConciseBody } => {
  const out: { initial?: string; updateBody?: import("typescript").ConciseBody } = {}
  const noteFn = (n: import("typescript").FunctionDeclaration): void => {
    const body = n.body
    if (body === undefined) return
    if (n.name?.text === "update") out.updateBody = body
    if (n.name?.text === "init") out.initial = initPhaseOf(ts, retExprOf(ts, body) as TsExpr)
  }
  const assignVar = (name: string, u: TsExpr): void => {
    if (name === "update" && isFnExpr(ts, u)) out.updateBody = u.body
    if (name === "init") out.initial = initPhaseOf(ts, u)
  }
  const noteVar = (n: import("typescript").VariableDeclaration): void => {
    if (ts.isIdentifier(n.name) && n.initializer !== undefined) assignVar(n.name.text, unwrapExpr(ts, n.initializer))
  }
  const scan = (n: TsNode): void => {
    if (ts.isFunctionDeclaration(n)) noteFn(n)
    else if (ts.isVariableDeclaration(n)) noteVar(n)
    ts.forEachChild(n, scan)
  }
  scan(sf)
  return out
}

const collectTupleTransitions = (
  ts: Ts,
  sf: import("typescript").SourceFile,
  root: TsNode,
  initial: string | undefined
): { states: string[]; transitions: ExactTransitionInput[] } => {
  const states = new Set<string>(initial !== undefined ? [initial] : [])
  const transitions: ExactTransitionInput[] = []
  const pushReturn = (expr: TsExpr, ev: string): void => {
    const to = readPhaseExpr(ts, expr)
    if (to === undefined) return
    states.add(to)
    transitions.push({ id: `t_${transitions.length}`, from: initial ?? to, to, event: ev, ...(tupleHasCmd(ts, sf, expr) ? { emitsCmd: true, authorized: true } : {}) })
  }
  const walkClause = (cl: import("typescript").CaseOrDefaultClause, ev: string): void => {
    const nextEv = ts.isCaseClause(cl) && ts.isStringLiteral(cl.expression) ? cl.expression.text : ev
    cl.statements.forEach((s) => collect(s, nextEv))
  }
  const collect = (n: TsNode, ev: string): void => {
    if (ts.isSwitchStatement(n)) return n.caseBlock.clauses.forEach((cl) => walkClause(cl, ev))
    if (ts.isReturnStatement(n) && n.expression !== undefined) return pushReturn(n.expression, ev)
    ts.forEachChild(n, (c) => collect(c, ev))
  }
  collect(root, "UPDATE")
  return { states: [...states], transitions }
}

const fileStemOf = (p: string): string => (p.split("/").pop() ?? p).replace(/\.[jt]sx?$/, "")
const buildTupleMachine = (
  filePath: string,
  initial: string | undefined,
  states: readonly string[],
  transitions: readonly ExactTransitionInput[]
): ExactMachineKernelInput | undefined => (states.length === 0 ? undefined : { name: fileStemOf(filePath), states, initial: initial ?? states[0]!, transitions, file: filePath })

const extractTupleExactMachine = async (filePath: string, code: string): Promise<ExactMachineKernelInput | undefined> => {
  const ts = await loadTypeScript()
  if (ts === undefined) return undefined
  const sf = parseSourceFile(ts, filePath, code)
  const { initial, updateBody } = collectTupleDecls(ts, sf)
  if (updateBody === undefined) return undefined
  const { states, transitions } = collectTupleTransitions(ts, sf, updateBody, initial)
  return buildTupleMachine(filePath, initial, states, transitions)
}

/** Extract real AST-derived Exact machine descriptors from `init`/`update` or reducer source files. */
export const extractExactMachinesFromSource = async (filePath: string, code: string): Promise<readonly ExactMachineKernelInput[]> => {
  const charts = await extractReducers({ filePath, source: code })
  if (charts.length > 0) {
    return charts.map((c) => ({
      name: c.name,
      states: c.chart.nodes.map((n) => n.id),
      initial: c.chart.initial,
      ...(c.chart.errorStates !== undefined ? { errorStates: c.chart.errorStates } : {}),
      transitions: c.chart.transitions.map((t) => ({ id: t.id, from: t.from, to: t.to, event: t.event })),
      file: filePath,
    }))
  }
  const fallback = await extractTupleExactMachine(filePath, code)
  return fallback !== undefined ? [fallback] : []
}
