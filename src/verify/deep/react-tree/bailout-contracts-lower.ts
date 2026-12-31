// lemmascript-exempt(io-adapter): Bayleaf/Z3 lowering and shared reducer/memo helpers for React 19 bailout contract verification.
import { lineOf, unwrapExpr, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "../../ast-utils"
import type { EngineReceipt } from "../../../receipt"
import {
  buildUpdateQueueModule,
  checkMemoComparatorZ3,
  failedMemberSet,
  isKernelActive,
  isSmtActive,
  maybePushReceipt,
  runKernelObligations,
  safeDafnyId,
  uniqueModuleName,
  type MemoCompSpec,
  type PuritySpec,
  type ReducerArmSpec,
  type ReducerSpec,
  type RenderAdjSpec,
} from "./bayleaf-lower"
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

const recordMemoOb = (ts: TsModule, sf: TsSourceFile, call: CallExpr, fns: ReadonlyMap<string, FnNode>, obs: BailoutObs): void => {
  const fn = resolveFnArg(ts, call.arguments[1], fns)
  if (fn?.body === undefined) return
  obs.memos.push({
    constTrue: returnsConstTrue(ts, fn.body),
    constFalse: returnsConstFalse(ts, fn.body),
    unsafeNested: findUnsafeNestedRead(ts, fn.body, collectParamNames(ts, fn)) !== undefined,
    symmetric: true,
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

const applyReducerRefutations = (file: string, failed: ReadonlySet<string>, obs: BailoutObs, out: ReactTreeDeepFinding[]): void => {
  obs.redMeta.forEach((m, id) => {
    if (!failed.has(id) || out.some((f) => f.file === file && f.code === "react-reducer-inplace-mutation-bailout")) return
    out.push({
      code: "react-reducer-inplace-mutation-bailout",
      severity: "error",
      check: "identity-leak",
      component: m.label,
      file,
      line: m.line,
      level: "smt-proved",
      message: `\`${m.label}\` mutates state in place and returns the same reference on arm \`${m.arm}\`, so React skips the re-render.`,
      counterexample: `Dispatch arm \`${m.arm}\` -> in-place mutation returns same Ref(id) -> ShouldBailout is true -> UI stays stale.`,
    })
  })
}

const runUpdateQ = async (file: string, modName: string, obs: BailoutObs, opts: ReactTreeDeepOptions, out: ReactTreeDeepFinding[], receipts: EngineReceipt[]): Promise<boolean> => {
  const src = buildUpdateQueueModule(modName, obs)
  if (src === undefined) return false
  const res = await runKernelObligations("react/UpdateQueue", modName, src, file, opts)
  maybePushReceipt(receipts, res.receipt)
  if (res.status === "refuted") applyReducerRefutations(file, failedMemberSet(res), obs, out)
  return isKernelActive(res)
}

const runMemoZ3Batch = async (modName: string, memos: readonly MemoCompSpec[], opts: ReactTreeDeepOptions, receipts: EngineReceipt[]): Promise<boolean> => {
  let active = false
  for (const memo of memos) {
    const zr = await checkMemoComparatorZ3(memo, `screenproof/react-memo/${modName}`, opts)
    maybePushReceipt(receipts, zr.receipt)
    active = active || isSmtActive(zr)
  }
  return active
}

export const runBailoutKernel = async (
  ts: TsModule,
  sf: TsSourceFile,
  file: string,
  opts: ReactTreeDeepOptions,
  out: ReactTreeDeepFinding[],
  receipts: EngineReceipt[]
): Promise<boolean> => {
  const obs = collectBailoutObs(ts, sf, file, out)
  const modName = uniqueModuleName("UserUpdateQ", file)
  const qActive = await runUpdateQ(file, modName, obs, opts, out, receipts)
  const mActive = await runMemoZ3Batch(modName, obs.memos, opts, receipts)
  return qActive || mActive
}
