// lemmascript-exempt(io-adapter): Bayleaf/Z3 lowering and shared reducer/memo helpers for React 19 bailout contract verification.
import { lineOf, unwrapExpr, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "../../ast-utils"
import type { EngineReceipt } from "../../../receipt"
import {
  checkMemoComparatorZ3,
  emitPurity,
  emitReducer,
  emitRenderAdj,
  failedMemberSet,
  isSmtActive,
  maybePushReceipt,
  safeDafnyId,
  type MemoComparatorAst,
  type MemoCompSpec,
  type PuritySpec,
  type ReducerArmSpec,
  type ReducerSpec,
  type RenderAdjSpec,
} from "./bayleaf-lower"
import { pushMeta, type SharedKernelBatch } from "./kernel-batch"
import { fastCalleeName, type ReactTreeDeepFinding, type ReactTreeDeepOptions } from "./index"
import * as S from "./sync-store"

type FnNode = S.FnNode
type CallExpr = S.CallExpr
const { collectLocalFns, isFnLike, mutationTarget, resolveFnArg, rootIdentName } = S
type TsKind = import("typescript").SyntaxKind
type TsProp = import("typescript").PropertyAccessExpression

export const SETTER_NAME_RE = /^set[A-Z]/
export const MEMO_CALLEES = new Set(["memo", "React.memo"])
export const REDUCER_CALLEES = new Set(["useReducer", "React.useReducer"])

const isEqKind = (ts: TsModule, k: TsKind): boolean => k === ts.SyntaxKind.EqualsEqualsToken || k === ts.SyntaxKind.ExclamationEqualsToken
const isStrictEqKind = (ts: TsModule, k: TsKind): boolean => k === ts.SyntaxKind.EqualsEqualsEqualsToken || k === ts.SyntaxKind.ExclamationEqualsEqualsToken
export const isEqualityOp = (ts: TsModule, k: TsKind): boolean => isEqKind(ts, k) || isStrictEqKind(ts, k)

const isSameIdent = (ts: TsModule, expr: TsExpression, name: string): boolean => {
  const e = unwrapExpr(ts, expr)
  return ts.isIdentifier(e) && e.text === name
}

const isSameReturn = (ts: TsModule, node: TsNode, name: string): boolean => ts.isReturnStatement(node) && node.expression !== undefined && isSameIdent(ts, node.expression, name)

export const returnsSameIdent = (ts: TsModule, body: TsNode, name: string): boolean => {
  if (!ts.isBlock(body)) return isSameIdent(ts, body as TsExpression, name)
  let same = false
  const visit = (node: TsNode): void => {
    if (same || isFnLike(ts, node)) return
    if (isSameReturn(ts, node, name)) same = true
    ts.forEachChild(node, visit)
  }
  visit(body)
  return same
}

export const findInPlaceMutation = (ts: TsModule, body: TsNode, name: string): TsNode | undefined => {
  const targets = new Set([name])
  let hit: TsNode | undefined
  const visit = (node: TsNode): void => {
    if (hit !== undefined || isFnLike(ts, node)) return
    if (mutationTarget(ts, node, targets) !== undefined) {
      hit = node
      return
    }
    ts.forEachChild(node, visit)
  }
  ts.forEachChild(body, visit)
  return hit
}

export const firstParamName = (ts: TsModule, fn: FnNode): string | undefined => {
  const first = fn.parameters[0]
  return first !== undefined && ts.isIdentifier(first.name) ? first.name.text : undefined
}

const isTrueReturn = (ts: TsModule, stmt: import("typescript").Statement | undefined): boolean =>
  stmt !== undefined && ts.isReturnStatement(stmt) && stmt.expression !== undefined && unwrapExpr(ts, stmt.expression).kind === ts.SyntaxKind.TrueKeyword

export const returnsConstTrue = (ts: TsModule, body: TsNode): boolean =>
  ts.isBlock(body) ? body.statements.length === 1 && isTrueReturn(ts, body.statements[0]) : unwrapExpr(ts, body as TsExpression).kind === ts.SyntaxKind.TrueKeyword

const isDirectGuardRead = (ts: TsModule, n: TsProp): boolean => n.parent === undefined || !ts.isPropertyAccessExpression(n.parent) || n.parent.expression !== n

const noteDirectPropGuard = (ts: TsModule, n: TsNode, out: Set<string>): void => {
  if (!ts.isPropertyAccessExpression(n) || !ts.isIdentifier(n.expression)) return
  if (isDirectGuardRead(ts, n)) out.add(`${n.expression.text}.${n.name.text}`)
}

const noteGuardNode = (ts: TsModule, n: TsNode, out: Set<string>): void => {
  noteDirectPropGuard(ts, n, out)
  if (ts.isIdentifier(n) && n.parent !== undefined && ts.isPrefixUnaryExpression(n.parent)) out.add(n.text)
}

const recordGuardPaths = (ts: TsModule, expr: TsExpression, out: Set<string>): void => {
  const visit = (n: TsNode): void => {
    noteGuardNode(ts, n, out)
    ts.forEachChild(n, visit)
  }
  visit(expr)
}

const isLogicalGuard = (ts: TsModule, n: TsNode): n is import("typescript").BinaryExpression =>
  ts.isBinaryExpression(n) && (n.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken || n.operatorToken.kind === ts.SyntaxKind.BarBarToken)

const collectNullGuards = (ts: TsModule, body: TsNode): Set<string> => {
  const guarded = new Set<string>()
  const visit = (n: TsNode): void => {
    if (ts.isIfStatement(n)) recordGuardPaths(ts, n.expression, guarded)
    if (isLogicalGuard(ts, n)) recordGuardPaths(ts, n.left, guarded)
    ts.forEachChild(n, visit)
  }
  visit(body)
  return guarded
}

const isPlainProp = (ts: TsModule, n: TsNode): n is TsProp => ts.isPropertyAccessExpression(n) && n.questionDotToken === undefined
const isNestedPlainProp = (ts: TsModule, n: TsNode): n is TsProp & { readonly expression: TsProp } => isPlainProp(ts, n) && isPlainProp(ts, n.expression)

const checkNestedGuard = (root: string, mid: string, leaf: string, guarded: ReadonlySet<string>): string | undefined =>
  guarded.has(`${root}.${mid}`) || guarded.has(root) ? undefined : `${root}.${mid}.${leaf}`

const unsafeChainPath = (ts: TsModule, n: TsNode, params: ReadonlySet<string>, guarded: ReadonlySet<string>): string | undefined => {
  if (!isNestedPlainProp(ts, n)) return undefined
  const root = rootIdentName(ts, n.expression)
  return root !== undefined && params.has(root) ? checkNestedGuard(root, n.expression.name.text, n.name.text, guarded) : undefined
}

export const findUnsafeNestedRead = (ts: TsModule, body: TsNode, params: ReadonlySet<string>): string | undefined => {
  const guarded = collectNullGuards(ts, body)
  let unsafe: string | undefined
  const visit = (n: TsNode): void => {
    if (unsafe !== undefined || (isFnLike(ts, n) && n !== body)) return
    unsafe = unsafeChainPath(ts, n, params, guarded)
    ts.forEachChild(n, visit)
  }
  visit(body)
  return unsafe
}

export const collectParamNames = (ts: TsModule, fn: FnNode): Set<string> => {
  const params = new Set<string>()
  fn.parameters.forEach((p) => {
    if (ts.isIdentifier(p.name)) params.add(p.name.text)
  })
  return params
}

type BailoutObs = {
  readonly reducers: ReducerSpec[]
  readonly adjustments: RenderAdjSpec[]
  readonly purities: PuritySpec[]
  readonly memos: MemoCompSpec[]
  readonly redMeta: Map<string, { readonly label: string; readonly line: number; readonly arm: string }>
}

const armSpecOf = (ts: TsModule, label: string, armNode: TsNode, param: string): ReducerArmSpec => {
  const mut = findInPlaceMutation(ts, armNode, param) !== undefined
  const same = returnsSameIdent(ts, armNode, param)
  return { label, changesState: mut || !same, returnsSameRef: same, mutatesInPlace: mut }
}

const extractSwitchArms = (ts: TsModule, stmt: import("typescript").SwitchStatement, param: string, sf: TsSourceFile): ReducerArmSpec[] =>
  stmt.caseBlock.clauses.map((cl) => armSpecOf(ts, ts.isCaseClause(cl) ? cl.expression.getText(sf) : "default", cl, param))

const addArm = (ts: TsModule, n: TsNode, param: string, sf: TsSourceFile, arms: ReducerArmSpec[]): void => {
  if (ts.isSwitchStatement(n)) arms.push(...extractSwitchArms(ts, n, param, sf))
  else if (ts.isIfStatement(n)) arms.push(armSpecOf(ts, n.expression.getText(sf).trim(), n.thenStatement, param))
}

const collectReducerArms = (ts: TsModule, body: TsNode, param: string, sf: TsSourceFile): ReducerArmSpec[] => {
  const arms: ReducerArmSpec[] = []
  const visit = (n: TsNode): void => {
    if (isFnLike(ts, n)) return
    addArm(ts, n, param, sf, arms)
    ts.forEachChild(n, visit)
  }
  visit(body)
  return arms.length > 0 ? arms : [armSpecOf(ts, "body", body, param)]
}

const recordReducerOb = (ts: TsModule, sf: TsSourceFile, fn: FnNode, label: string, obs: BailoutObs): void => {
  const param = firstParamName(ts, fn)
  if (param === undefined || fn.body === undefined) return
  const arms = collectReducerArms(ts, fn.body, param, sf)
  const id = `ReducerBailout_${safeDafnyId(label, "fn")}_${obs.reducers.length}`
  obs.reducers.push({ id, name: label, arms })
  obs.redMeta.set(id, { label, line: lineOf(sf, fn), arm: arms.find((a) => a.mutatesInPlace && a.returnsSameRef)?.label ?? "default" })
}

const isBlockFalse = (ts: TsModule, body: import("typescript").Block): boolean => {
  const s = body.statements[0]
  return body.statements.length === 1 && s !== undefined && ts.isReturnStatement(s) && s.expression?.kind === ts.SyntaxKind.FalseKeyword
}

const returnsConstFalse = (ts: TsModule, body: TsNode): boolean =>
  ts.isBlock(body) ? isBlockFalse(ts, body) : unwrapExpr(ts, body as TsExpression).kind === ts.SyntaxKind.FalseKeyword

type MemoCtx = { readonly ts: TsModule; readonly pA: string; readonly pB: string; readonly props: Set<string>; readonly strIds: Map<string, number> }

const sideOfParam = (ctx: MemoCtx, id: string): string | undefined => (id === ctx.pA ? "a" : id === ctx.pB ? "b" : undefined)
const recordPropKey = (ctx: MemoCtx, side: string, parts: readonly string[]): string => {
  const key = parts.length > 0 ? parts.join("_") : "self"
  ctx.props.add(key)
  return `${side}_${key}`
}
const lowerPropPath = (ctx: MemoCtx, raw: TsExpression): string | undefined => {
  const parts: string[] = []
  let cur: TsExpression = unwrapExpr(ctx.ts, raw)
  while (ctx.ts.isPropertyAccessExpression(cur)) {
    parts.unshift(cur.name.text.replace(/[^A-Za-z0-9_]/g, "_"))
    cur = unwrapExpr(ctx.ts, cur.expression)
  }
  const side = ctx.ts.isIdentifier(cur) ? sideOfParam(ctx, cur.text) : undefined
  return side === undefined ? undefined : recordPropKey(ctx, side, parts)
}
const internMemoStr = (strIds: Map<string, number>, text: string): string => {
  const cur = strIds.get(text)
  if (cur !== undefined) return String(cur)
  const id = strIds.size + 1
  strIds.set(text, id)
  return String(id)
}
const fmtBoolLit = (isTrue: boolean, mode: "Bool" | "Int"): string => (mode === "Bool" ? String(isTrue) : isTrue ? "1" : "0")
const boolLitSmt = (ts: TsModule, kind: TsKind, mode: "Bool" | "Int"): string | undefined =>
  kind === ts.SyntaxKind.TrueKeyword ? fmtBoolLit(true, mode) : kind === ts.SyntaxKind.FalseKeyword ? fmtBoolLit(false, mode) : undefined
const intLitSmt = (text: string): string | undefined => {
  const n = Number(text)
  return Number.isInteger(n) ? (n < 0 ? `(- ${-n})` : String(n)) : undefined
}
const isStrLitMemo = (ts: TsModule, e: TsExpression): e is import("typescript").StringLiteralLike => ts.isStringLiteral(e) || ts.isNoSubstitutionTemplateLiteral(e)
const lowerMemoIntLit = (ctx: MemoCtx, e: TsExpression): string | undefined =>
  ctx.ts.isNumericLiteral(e) ? intLitSmt(e.text) : isStrLitMemo(ctx.ts, e) ? internMemoStr(ctx.strIds, e.text) : undefined
const lowerMemoLit = (ctx: MemoCtx, e: TsExpression, mode: "Bool" | "Int"): string | undefined => {
  const b = boolLitSmt(ctx.ts, e.kind, mode)
  return b !== undefined ? b : mode === "Int" ? lowerMemoIntLit(ctx, e) : undefined
}
const memoCmpOp = (ts: TsModule, k: TsKind): string | undefined => {
  const tbl: Partial<Record<TsKind, string>> = {
    [ts.SyntaxKind.EqualsEqualsEqualsToken]: "=",
    [ts.SyntaxKind.EqualsEqualsToken]: "=",
    [ts.SyntaxKind.ExclamationEqualsEqualsToken]: "distinct",
    [ts.SyntaxKind.ExclamationEqualsToken]: "distinct",
    [ts.SyntaxKind.LessThanToken]: "<",
    [ts.SyntaxKind.LessThanEqualsToken]: "<=",
    [ts.SyntaxKind.GreaterThanToken]: ">",
    [ts.SyntaxKind.GreaterThanEqualsToken]: ">=",
  }
  return tbl[k]
}
const memoBoolOp = (ts: TsModule, k: TsKind): string | undefined => (k === ts.SyntaxKind.AmpersandAmpersandToken ? "and" : k === ts.SyntaxKind.BarBarToken ? "or" : undefined)
const memoArithOp = (ts: TsModule, k: TsKind): string | undefined => (k === ts.SyntaxKind.PlusToken ? "+" : k === ts.SyntaxKind.MinusToken ? "-" : undefined)
const lowerMemoBinPair = (ctx: MemoCtx, l: TsExpression, r: TsExpression, op: string, inMode: "Bool" | "Int"): string | undefined => {
  const ls = lowerMemoExpr(ctx, l, inMode),
    rs = lowerMemoExpr(ctx, r, inMode)
  return ls !== undefined && rs !== undefined ? `(${op} ${ls} ${rs})` : undefined
}
const lowerMemoBoolBin = (ctx: MemoCtx, e: import("typescript").BinaryExpression): string | undefined => {
  const k = e.operatorToken.kind
  const op = memoBoolOp(ctx.ts, k)
  if (op !== undefined) return lowerMemoBinPair(ctx, e.left, e.right, op, "Bool")
  const cmp = memoCmpOp(ctx.ts, k)
  return cmp !== undefined ? lowerMemoBinPair(ctx, e.left, e.right, cmp, "Int") : undefined
}
const lowerMemoBinary = (ctx: MemoCtx, e: import("typescript").BinaryExpression, mode: "Bool" | "Int"): string | undefined => {
  if (mode === "Bool") return lowerMemoBoolBin(ctx, e)
  const a = memoArithOp(ctx.ts, e.operatorToken.kind)
  return a !== undefined ? lowerMemoBinPair(ctx, e.left, e.right, a, "Int") : undefined
}
const lowerMemoUnary = (ctx: MemoCtx, e: import("typescript").PrefixUnaryExpression, mode: "Bool" | "Int"): string | undefined => {
  const op = mode === "Bool" ? ([ctx.ts.SyntaxKind.ExclamationToken, "not"] as const) : ([ctx.ts.SyntaxKind.MinusToken, "-"] as const)
  const inner = e.operator === op[0] ? lowerMemoExpr(ctx, e.operand, mode) : undefined
  return inner === undefined ? undefined : `(${op[1]} ${inner})`
}
const isObjectIsCall = (ts: TsModule, e: import("typescript").CallExpression): boolean =>
  ts.isPropertyAccessExpression(e.expression) && e.expression.name.text === "is" && ts.isIdentifier(e.expression.expression) && e.expression.expression.text === "Object"
const lowerMemoCond = (ctx: MemoCtx, c: TsExpression, t: TsExpression, f: TsExpression, mode: "Bool" | "Int"): string | undefined => {
  const [cs, tsS, fs] = [lowerMemoExpr(ctx, c, "Bool"), lowerMemoExpr(ctx, t, mode), lowerMemoExpr(ctx, f, mode)]
  return cs !== undefined && tsS !== undefined && fs !== undefined ? `(ite ${cs} ${tsS} ${fs})` : undefined
}
const lowerMemoProp = (ctx: MemoCtx, e: TsExpression, mode: "Bool" | "Int"): string | undefined => {
  const p = lowerPropPath(ctx, e)
  return p === undefined ? undefined : mode === "Int" ? p : `(not (= ${p} 0))`
}
const isPropOrIdent = (ts: TsModule, e: TsExpression): boolean => ts.isIdentifier(e) || ts.isPropertyAccessExpression(e)
const lowerMemoNonLit = (ctx: MemoCtx, e: TsExpression, mode: "Bool" | "Int"): string | undefined => {
  if (ctx.ts.isPrefixUnaryExpression(e)) return lowerMemoUnary(ctx, e, mode)
  return isPropOrIdent(ctx.ts, e) ? lowerMemoProp(ctx, e, mode) : lowerMemoCompound(ctx, e, mode)
}
const lowerMemoExpr = (ctx: MemoCtx, raw: TsExpression, mode: "Bool" | "Int"): string | undefined => {
  const e = unwrapExpr(ctx.ts, raw),
    lit = lowerMemoLit(ctx, e, mode)
  return lit !== undefined ? lit : lowerMemoNonLit(ctx, e, mode)
}
const isObjIsBoolCall = (ts: TsModule, e: TsExpression, mode: "Bool" | "Int"): e is import("typescript").CallExpression =>
  mode === "Bool" && ts.isCallExpression(e) && e.arguments.length === 2 && isObjectIsCall(ts, e)
const lowerMemoCompound = (ctx: MemoCtx, e: TsExpression, mode: "Bool" | "Int"): string | undefined => {
  if (isObjIsBoolCall(ctx.ts, e, mode)) return lowerMemoBinPair(ctx, e.arguments[0]!, e.arguments[1]!, "=", "Int")
  if (ctx.ts.isConditionalExpression(e)) return lowerMemoCond(ctx, e.condition, e.whenTrue, e.whenFalse, mode)
  return ctx.ts.isBinaryExpression(e) ? lowerMemoBinary(ctx, e, mode) : undefined
}
const isSimpleIfReturn = (
  ts: TsModule,
  s: import("typescript").Statement
): s is import("typescript").IfStatement & { readonly thenStatement: import("typescript").ReturnStatement } =>
  ts.isIfStatement(s) && s.elseStatement === undefined && ts.isReturnStatement(s.thenStatement) && s.thenStatement.expression !== undefined
const lowerMemoIfChain = (
  ctx: MemoCtx,
  s: import("typescript").IfStatement & { readonly thenStatement: import("typescript").ReturnStatement },
  rest: string | undefined
): string | undefined => {
  const [c, t] = [lowerMemoExpr(ctx, s.expression, "Bool"), lowerMemoExpr(ctx, s.thenStatement.expression!, "Bool")]
  return c !== undefined && t !== undefined && rest !== undefined ? `(ite ${c} ${t} ${rest})` : undefined
}
const isRetStmtWithExpr = (ts: TsModule, s: import("typescript").Statement): s is import("typescript").ReturnStatement & { readonly expression: TsExpression } =>
  ts.isReturnStatement(s) && s.expression !== undefined
const lowerMemoStatements = (ctx: MemoCtx, stmts: readonly import("typescript").Statement[], idx: number): string | undefined => {
  const s = stmts[idx]
  if (s === undefined) return undefined
  if (isRetStmtWithExpr(ctx.ts, s)) return lowerMemoExpr(ctx, s.expression, "Bool")
  return isSimpleIfReturn(ctx.ts, s) ? lowerMemoIfChain(ctx, s, lowerMemoStatements(ctx, stmts, idx + 1)) : undefined
}
const isIdentParam = (
  ts: TsModule,
  p: import("typescript").ParameterDeclaration | undefined
): p is import("typescript").ParameterDeclaration & { readonly name: import("typescript").Identifier } => p !== undefined && ts.isIdentifier(p.name)
const pairIdentNames = (ts: TsModule, fn: FnNode): readonly [string, string] | undefined =>
  isIdentParam(ts, fn.parameters[0]) && isIdentParam(ts, fn.parameters[1]) ? [fn.parameters[0].name.text, fn.parameters[1].name.text] : undefined
const finalizeMemoAst = (ctx: MemoCtx, body: string | undefined): MemoComparatorAst | undefined =>
  body !== undefined && ctx.props.size > 0 ? { props: [...ctx.props].sort(), body, logic: "QF_LIA" } : undefined
/** Lower a 2-arg `React.memo` comparator AST `(prev, next) => ...` into a Z3 `QF_LIA` boolean formula. */
export const lowerMemoComparatorToSmt = (ts: TsModule, fn: FnNode): MemoComparatorAst | undefined => {
  const names = fn.body !== undefined ? pairIdentNames(ts, fn) : undefined
  if (names === undefined) return undefined
  const ctx: MemoCtx = { ts, pA: names[0], pB: names[1], props: new Set(), strIds: new Map() }
  return finalizeMemoAst(ctx, ts.isBlock(fn.body!) ? lowerMemoStatements(ctx, fn.body.statements, 0) : lowerMemoExpr(ctx, fn.body as TsExpression, "Bool"))
}

const recordMemoOb = (ts: TsModule, sf: TsSourceFile, call: CallExpr, fns: ReadonlyMap<string, FnNode>, obs: BailoutObs): void => {
  const fn = resolveFnArg(ts, call.arguments[1], fns)
  if (fn?.body === undefined) return
  const lowered = lowerMemoComparatorToSmt(ts, fn)
  obs.memos.push({
    constTrue: returnsConstTrue(ts, fn.body),
    constFalse: returnsConstFalse(ts, fn.body),
    unsafeNested: findUnsafeNestedRead(ts, fn.body, collectParamNames(ts, fn)) !== undefined,
    symmetric: true,
    ...(lowered !== undefined ? { lowered, exprSig: `${lowered.props.join(",")}:${lowered.body}` } : {}),
  })
}

const reducerLabelOf = (callee: string): string | undefined => (REDUCER_CALLEES.has(callee) ? "useReducer" : SETTER_NAME_RE.test(callee) ? callee : undefined)

const recordReducerCallOb = (ts: TsModule, sf: TsSourceFile, n: CallExpr, callee: string, fns: ReadonlyMap<string, FnNode>, obs: BailoutObs): void => {
  const label = reducerLabelOf(callee)
  if (label === undefined) return
  const fn = resolveFnArg(ts, n.arguments[0], fns)
  if (fn !== undefined) recordReducerOb(ts, sf, fn, label, obs)
}

const visitBailoutCallOb = (ts: TsModule, sf: TsSourceFile, n: CallExpr, fns: ReadonlyMap<string, FnNode>, obs: BailoutObs): void => {
  const callee = fastCalleeName(ts, n.expression)
  if (MEMO_CALLEES.has(callee)) recordMemoOb(ts, sf, n, fns, obs)
  recordReducerCallOb(ts, sf, n, callee, fns, obs)
}

const maybePushBailoutHits = (fileHits: readonly ReactTreeDeepFinding[], obs: BailoutObs): void => {
  if (fileHits.some((f) => f.code === "react-render-phase-state-adjustment")) obs.adjustments.push({ id: `RenderAdj_${obs.adjustments.length}`, guarded: false })
  if (fileHits.some((f) => f.code === "react-strict-mode-render-write")) obs.purities.push({ id: `Purity_${obs.purities.length}`, impure: true })
}

const collectBailoutObs = (ts: TsModule, sf: TsSourceFile, file: string, findings: readonly ReactTreeDeepFinding[]): BailoutObs => {
  const obs: BailoutObs = { reducers: [], adjustments: [], purities: [], memos: [], redMeta: new Map() }
  const fns = collectLocalFns(ts, sf)
  const visit = (n: TsNode): void => {
    if (ts.isCallExpression(n)) visitBailoutCallOb(ts, sf, n, fns, obs)
    ts.forEachChild(n, visit)
  }
  visit(sf)
  maybePushBailoutHits(
    findings.filter((f) => f.file === file),
    obs
  )
  return obs
}

export interface BailoutBatchAcc {
  readonly redMeta: Map<string, { readonly file: string; readonly label: string; readonly line: number; readonly arm: string }[]>
  readonly memos: Map<string, MemoCompSpec>
  readonly matched: Set<string>
}

const reducerSig = (r: ReducerSpec): string => {
  const arms = r.arms.length > 0 ? r.arms : [{ label: "default", changesState: false, returnsSameRef: true, mutatesInPlace: false }]
  return `reducer:${arms.map((a) => `${a.changesState ? 1 : 0}${a.returnsSameRef ? 1 : 0}${a.mutatesInPlace ? 1 : 0}`).join("")}`
}

const memoSig = (m: MemoCompSpec): string => `${Number(m.constTrue)}${Number(m.constFalse)}${Number(m.unsafeNested)}${Number(m.symmetric)}:${m.exprSig ?? ""}`

const enqueueOneReducer = (file: string, r: ReducerSpec, obs: BailoutObs, kb: ReturnType<SharedKernelBatch["forKernel"]>, acc: BailoutBatchAcc): void => {
  const id = kb.add(reducerSig(r), "ReducerBailout", (lid) => emitReducer({ ...r, id: lid }))
  const m = obs.redMeta.get(r.id)
  if (m !== undefined) pushMeta(acc.redMeta, id, { file, ...m })
}

const enqueueBailoutLeaves = (obs: BailoutObs, kb: ReturnType<SharedKernelBatch["forKernel"]>, acc: BailoutBatchAcc): void => {
  obs.adjustments.forEach((a) => kb.add(`renderAdj:${Number(a.guarded)}`, "RenderAdj", (lid) => emitRenderAdj({ ...a, id: lid })))
  obs.purities.forEach((p) => kb.add(`purity:${Number(p.impure)}`, "Purity", (lid) => emitPurity({ ...p, id: lid })))
  obs.memos.forEach((m) => acc.memos.set(memoSig(m), m))
}

export const enqueueBailoutObs = (
  ts: TsModule,
  sf: TsSourceFile,
  file: string,
  findings: readonly ReactTreeDeepFinding[],
  batch: SharedKernelBatch,
  acc: BailoutBatchAcc
): void => {
  const obs = collectBailoutObs(ts, sf, file, findings)
  const kb = batch.forKernel("react/UpdateQueue")
  obs.reducers.forEach((r) => enqueueOneReducer(file, r, obs, kb, acc))
  enqueueBailoutLeaves(obs, kb, acc)
  acc.matched.add(file)
}

const emitOneReducerRefutation = (m: { readonly file: string; readonly label: string; readonly line: number; readonly arm: string }, out: ReactTreeDeepFinding[]): void => {
  if (out.some((f) => f.file === m.file && f.code === "react-reducer-inplace-mutation-bailout")) return
  out.push({
    code: "react-reducer-inplace-mutation-bailout",
    severity: "error",
    check: "identity-leak",
    component: m.label,
    file: m.file,
    line: m.line,
    level: "smt-proved",
    message: `\`${m.label}\` mutates state in place and returns the same reference on arm \`${m.arm}\`, so React skips the re-render.`,
    counterexample: `Dispatch arm \`${m.arm}\` -> in-place mutation returns same Ref(id) -> ShouldBailout is true -> UI stays stale.`,
  })
}

export const applyBatchedReducerRefutations = (failed: ReadonlySet<string>, acc: BailoutBatchAcc, out: ReactTreeDeepFinding[]): void => {
  acc.redMeta.forEach((metas, id) => {
    if (!failed.has(id)) return
    for (const m of metas) emitOneReducerRefutation(m, out)
  })
}

export const runDedupMemoZ3 = async (memos: ReadonlyMap<string, MemoCompSpec>, opts: ReactTreeDeepOptions, receipts: EngineReceipt[]): Promise<boolean> => {
  const results = await Promise.all([...memos.entries()].map(([sig, memo]) => checkMemoComparatorZ3(memo, `screenproof/react-memo/${sig}`, opts)))
  let active = false
  for (const zr of results) {
    maybePushReceipt(receipts, zr.receipt)
    active = active || isSmtActive(zr)
  }
  return active
}

export { failedMemberSet }
