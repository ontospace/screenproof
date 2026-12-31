// lemmascript-exempt(io-adapter): React 19 bailout, memo, context, and StrictMode render-purity contract verifier.
import { lineOf, loadTypeScript, unwrapExpr, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "../../ast-utils"
import { fastCalleeName, type ReactTreeCheckResult, type ReactTreeDeepFinding, type ReactTreeDeepOptions, type ReactTreeSourceFile } from "./index"
import * as S from "./sync-store"

type HookInfo = { readonly setters: Map<string, string>; readonly stateVars: Set<string>; readonly refs: Set<string> }
type RenderCtx = {
  readonly sf: TsSourceFile
  readonly file: string
  readonly compName: string
  readonly hooks: HookInfo
  readonly modMutables: ReadonlySet<string>
  readonly out: ReactTreeDeepFinding[]
}
type FnNode = S.FnNode
type CallExpr = S.CallExpr
const { collectLocalFns, collectModuleMutables, emptyCheckResult, getReactSourceFile, isAssignOp, isFnExpr, isFnLike, mutationTarget, resolveFnArg, rootIdentName } = S
type TsKind = import("typescript").SyntaxKind
type TsProp = import("typescript").PropertyAccessExpression
type TsVarDecl = import("typescript").VariableDeclaration
type TsPattern = import("typescript").ArrayBindingPattern
type TsJsxAttr = import("typescript").JsxAttribute

const BAILOUT_CUE_RE = /\b(?:useReducer|memo|useState|useRef)\b|\.Provider\b|\bset[A-Z]\w*\s*\(/
const COMPONENT_NAME_RE = /^[A-Z][A-Za-z0-9_]*$/
const SETTER_NAME_RE = /^set[A-Z]/
const MEMO_CALLEES = new Set(["memo", "React.memo"])
const REDUCER_CALLEES = new Set(["useReducer", "React.useReducer"])
const STATE_CALLEES = new Set(["useState", "React.useState"])
const REF_CALLEES = new Set(["useRef", "React.useRef"])

const addFinding = (
  out: ReactTreeDeepFinding[],
  code: string,
  severity: "error" | "warning",
  check: ReactTreeDeepFinding["check"],
  component: string,
  file: string,
  line: number,
  message: string,
  counterexample: string
): void => {
  out.push({ code, severity, check, component, file, line, level: "static-ir-proved", message, counterexample })
}

const isEqKind = (ts: TsModule, k: TsKind): boolean => k === ts.SyntaxKind.EqualsEqualsToken || k === ts.SyntaxKind.ExclamationEqualsToken
const isStrictEqKind = (ts: TsModule, k: TsKind): boolean => k === ts.SyntaxKind.EqualsEqualsEqualsToken || k === ts.SyntaxKind.ExclamationEqualsEqualsToken
const isEqualityOp = (ts: TsModule, k: TsKind): boolean => isEqKind(ts, k) || isStrictEqKind(ts, k)

const isSameIdent = (ts: TsModule, expr: TsExpression, name: string): boolean => {
  const e = unwrapExpr(ts, expr)
  return ts.isIdentifier(e) && e.text === name
}

const isSameReturn = (ts: TsModule, node: TsNode, name: string): boolean => ts.isReturnStatement(node) && node.expression !== undefined && isSameIdent(ts, node.expression, name)

const returnsSameIdent = (ts: TsModule, body: TsNode, name: string): boolean => {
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

const findInPlaceMutation = (ts: TsModule, body: TsNode, name: string): TsNode | undefined => {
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

const firstParamName = (ts: TsModule, fn: FnNode): string | undefined => {
  const first = fn.parameters[0]
  return first !== undefined && ts.isIdentifier(first.name) ? first.name.text : undefined
}

const bailoutMutNode = (ts: TsModule, fn: FnNode, param: string): TsNode | undefined => {
  if (fn.body === undefined) return undefined
  const mut = findInPlaceMutation(ts, fn.body, param)
  return mut !== undefined && returnsSameIdent(ts, fn.body, param) ? mut : undefined
}

const recordBailoutFinding = (sf: TsSourceFile, file: string, mut: TsNode, param: string, label: string, reported: Set<number>, out: ReactTreeDeepFinding[]): void => {
  const line = lineOf(sf, mut)
  if (reported.has(line)) return
  reported.add(line)
  const msg = `\`${label}\` mutates \`${param}\` in place and returns the same reference, so React skips the re-render.`
  addFinding(
    out,
    "react-reducer-inplace-mutation-bailout",
    "error",
    "identity-leak",
    label,
    file,
    line,
    msg,
    `Mutate \`${param}\` -> return \`${param}\` -> Object.is is true -> UI stays stale.`
  )
}

const checkReducerOrUpdater = (ts: TsModule, sf: TsSourceFile, file: string, fn: FnNode, label: string, reported: Set<number>, out: ReactTreeDeepFinding[]): void => {
  const param = firstParamName(ts, fn)
  const mut = param === undefined ? undefined : bailoutMutNode(ts, fn, param)
  if (mut !== undefined && param !== undefined) recordBailoutFinding(sf, file, mut, param, label, reported, out)
}

const bindingIdent = (ts: TsModule, el: import("typescript").ArrayBindingElement | undefined): string | undefined => {
  if (el === undefined || !ts.isBindingElement(el)) return undefined
  return ts.isIdentifier(el.name) ? el.name.text : undefined
}

const registerStatePair = (ts: TsModule, p: TsPattern, hooks: HookInfo): void => {
  const s = bindingIdent(ts, p.elements[0])
  const set = bindingIdent(ts, p.elements[1])
  if (s !== undefined) hooks.stateVars.add(s)
  if (set !== undefined) hooks.setters.set(set, s ?? "")
}

const registerArrayHook = (ts: TsModule, p: TsPattern, callee: string, hooks: HookInfo): void => {
  if (STATE_CALLEES.has(callee)) registerStatePair(ts, p, hooks)
  const d = REDUCER_CALLEES.has(callee) ? bindingIdent(ts, p.elements[1]) : undefined
  if (d !== undefined) hooks.setters.set(d, "")
}

const registerHookCall = (ts: TsModule, decl: TsVarDecl, callee: string, hooks: HookInfo): void => {
  if (REF_CALLEES.has(callee) && ts.isIdentifier(decl.name)) hooks.refs.add(decl.name.text)
  if (ts.isArrayBindingPattern(decl.name)) registerArrayHook(ts, decl.name, callee, hooks)
}

const maybeRegisterHook = (ts: TsModule, node: TsNode, hooks: HookInfo): void => {
  if (!ts.isVariableDeclaration(node) || node.initializer === undefined) return
  const init = unwrapExpr(ts, node.initializer)
  if (ts.isCallExpression(init)) registerHookCall(ts, node, fastCalleeName(ts, init.expression), hooks)
}

const collectComponentHooks = (ts: TsModule, body: TsNode): HookInfo => {
  const hooks: HookInfo = { setters: new Map(), stateVars: new Set(), refs: new Set() }
  const visit = (node: TsNode): void => {
    if (isFnLike(ts, node)) return
    maybeRegisterHook(ts, node, hooks)
    ts.forEachChild(node, visit)
  }
  ts.forEachChild(body, visit)
  return hooks
}

const mentionsAny = (ts: TsModule, root: TsNode, names: ReadonlySet<string>): boolean => {
  let hit = false
  const visit = (node: TsNode): void => {
    if (hit) return
    if (ts.isIdentifier(node) && names.has(node.text)) hit = true
    ts.forEachChild(node, visit)
  }
  visit(root)
  return hit
}

const isStateCompare = (ts: TsModule, n: TsNode, vars: ReadonlySet<string>): boolean =>
  ts.isBinaryExpression(n) && isEqualityOp(ts, n.operatorToken.kind) && mentionsAny(ts, n, vars)

const exprComparesState = (ts: TsModule, expr: TsExpression, vars: ReadonlySet<string>): boolean => {
  let matched = false
  const visit = (n: TsNode): void => {
    if (matched) return
    if (isStateCompare(ts, n, vars)) matched = true
    ts.forEachChild(n, visit)
  }
  visit(expr)
  return matched
}

const isRefCurrentAccess = (ts: TsModule, n: TsNode, refs: ReadonlySet<string>): boolean => {
  if (!ts.isPropertyAccessExpression(n) || n.name.text !== "current") return false
  return ts.isIdentifier(n.expression) && refs.has(n.expression.text)
}

const isNegatedRefGuard = (ts: TsModule, e: TsExpression, refs: ReadonlySet<string>): boolean =>
  ts.isPrefixUnaryExpression(e) && e.operator === ts.SyntaxKind.ExclamationToken && isRefCurrentAccess(ts, e.operand, refs)

const isEqRefGuard = (ts: TsModule, e: TsExpression, refs: ReadonlySet<string>): boolean => {
  if (!ts.isBinaryExpression(e) || !isEqualityOp(ts, e.operatorToken.kind)) return false
  return isRefCurrentAccess(ts, e.left, refs) || isRefCurrentAccess(ts, e.right, refs)
}

const isRefLazyInitGuard = (ts: TsModule, cond: TsExpression, refs: ReadonlySet<string>): boolean => {
  const e = unwrapExpr(ts, cond)
  return isNegatedRefGuard(ts, e, refs) || isEqRefGuard(ts, e, refs)
}

const isCurrentChain = (ts: TsModule, node: TsNode): boolean => {
  let cur: TsNode = node
  while (ts.isPropertyAccessExpression(cur)) {
    if (cur.name.text === "current") return true
    cur = cur.expression
  }
  return false
}

const matchRefChain = (ts: TsModule, expr: TsNode, refs: ReadonlySet<string>): string | undefined => {
  const name = rootIdentName(ts, expr)
  if (name === undefined || !refs.has(name)) return undefined
  return isCurrentChain(ts, expr) ? name : undefined
}

const isUnaryNode = (ts: TsModule, n: TsNode): n is import("typescript").PostfixUnaryExpression | import("typescript").PrefixUnaryExpression =>
  ts.isPostfixUnaryExpression(n) || ts.isPrefixUnaryExpression(n)

const refWriteTarget = (ts: TsModule, n: TsNode, refs: ReadonlySet<string>): string | undefined => {
  if (ts.isBinaryExpression(n)) return isAssignOp(ts, n.operatorToken.kind) ? matchRefChain(ts, n.left, refs) : undefined
  return isUnaryNode(ts, n) ? matchRefChain(ts, n.operand, refs) : undefined
}

const isPlainCallIdent = (ts: TsModule, n: TsNode): string | undefined => (ts.isCallExpression(n) && ts.isIdentifier(n.expression) ? n.expression.text : undefined)

const checkRenderStateCall = (ts: TsModule, ctx: RenderCtx, n: TsNode, g: boolean): void => {
  const name = g ? undefined : isPlainCallIdent(ts, n)
  if (name === undefined || !ctx.hooks.setters.has(name)) return
  const msg = `\`${ctx.compName}\` calls \`${name}()\` during render without a previous-state comparison guard.`
  addFinding(
    ctx.out,
    "react-render-phase-state-adjustment",
    "error",
    "ping-pong",
    ctx.compName,
    ctx.file,
    lineOf(ctx.sf, n),
    msg,
    "Component renders -> calls state setter -> re-renders forever."
  )
}

const emitRenderWrite = (ctx: RenderCtx, n: TsNode, what: string): void =>
  addFinding(
    ctx.out,
    "react-strict-mode-render-write",
    "error",
    "concurrent",
    ctx.compName,
    ctx.file,
    lineOf(ctx.sf, n),
    `\`${ctx.compName}\` writes to ${what} during render, breaking render purity under StrictMode and concurrent rendering.`,
    "StrictMode renders twice -> mutation runs twice -> visible state diverges."
  )

const checkRenderWrite = (ts: TsModule, ctx: RenderCtx, n: TsNode, lazyRef: boolean): void => {
  const modHit = mutationTarget(ts, n, ctx.modMutables)
  if (modHit !== undefined) return emitRenderWrite(ctx, n, `module variable \`${modHit}\``)
  const refHit = lazyRef ? undefined : refWriteTarget(ts, n, ctx.hooks.refs)
  if (refHit !== undefined) emitRenderWrite(ctx, n, `\`${refHit}.current\``)
}

const walkIfStmt = (ts: TsModule, ctx: RenderCtx, n: import("typescript").IfStatement, g: boolean, l: boolean, walk: (x: TsNode, g2: boolean, l2: boolean) => void): void => {
  walk(n.expression, g, l)
  walk(n.thenStatement, g || exprComparesState(ts, n.expression, ctx.hooks.stateVars), l || isRefLazyInitGuard(ts, n.expression, ctx.hooks.refs))
  if (n.elseStatement !== undefined) walk(n.elseStatement, g, l)
}

const checkComponentRenderBody = (
  ts: TsModule,
  sf: TsSourceFile,
  file: string,
  compName: string,
  body: TsNode,
  modMutables: ReadonlySet<string>,
  out: ReactTreeDeepFinding[]
): void => {
  const ctx: RenderCtx = { sf, file, compName, hooks: collectComponentHooks(ts, body), modMutables, out }
  const walk = (n: TsNode, g: boolean, l: boolean): void => {
    if (isFnLike(ts, n)) return
    if (ts.isIfStatement(n)) return walkIfStmt(ts, ctx, n, g, l, walk)
    checkRenderStateCall(ts, ctx, n, g)
    checkRenderWrite(ts, ctx, n, l)
    ts.forEachChild(n, (c) => walk(c, g, l))
  }
  ts.forEachChild(body, (c) => walk(c, false, false))
}

const unstableLiteralDesc = (ts: TsModule, e: TsExpression): string | undefined => {
  if (ts.isObjectLiteralExpression(e)) return "an inline object literal"
  return ts.isArrayLiteralExpression(e) ? "an inline array literal" : undefined
}

const unstableValueDesc = (ts: TsModule, expr: TsExpression): string | undefined => {
  const e = unwrapExpr(ts, expr)
  const lit = unstableLiteralDesc(ts, e)
  if (lit !== undefined) return lit
  if (isFnExpr(ts, e)) return "an inline function"
  return ts.isNewExpression(e) ? "a new class instance" : undefined
}

const extractAttrExpr = (ts: TsModule, attr: TsJsxAttr): TsExpression | undefined =>
  attr.initializer !== undefined && ts.isJsxExpression(attr.initializer) ? attr.initializer.expression : undefined

const checkProviderValueAttr = (ts: TsModule, sf: TsSourceFile, file: string, tag: string, attr: TsJsxAttr, out: ReactTreeDeepFinding[]): void => {
  const expr = extractAttrExpr(ts, attr)
  const desc = expr === undefined ? undefined : unstableValueDesc(ts, expr)
  if (desc === undefined) return
  const msg = `\`<${tag}>\` passes ${desc} as \`value\`, defeating \`Object.is\` bailout and re-rendering all consumers every render.`
  addFinding(
    out,
    "react-context-unstable-value",
    "warning",
    "identity-leak",
    tag,
    file,
    lineOf(sf, attr),
    msg,
    "Parent re-renders -> new value reference -> all consumers re-render."
  )
}

const checkContextProvider = (ts: TsModule, sf: TsSourceFile, file: string, node: import("typescript").JsxOpeningLikeElement, out: ReactTreeDeepFinding[]): void => {
  const tag = node.tagName.getText(sf)
  if (!tag.endsWith(".Provider")) return
  const check = (a: import("typescript").JsxAttributeLike): void => {
    if (ts.isJsxAttribute(a) && a.name.getText(sf) === "value") checkProviderValueAttr(ts, sf, file, tag, a, out)
  }
  node.attributes.properties.forEach(check)
}

const isTrueReturn = (ts: TsModule, stmt: import("typescript").Statement | undefined): boolean =>
  stmt !== undefined && ts.isReturnStatement(stmt) && stmt.expression !== undefined && unwrapExpr(ts, stmt.expression).kind === ts.SyntaxKind.TrueKeyword

const returnsConstTrue = (ts: TsModule, body: TsNode): boolean =>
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

const checkNestedGuard = (root: string, mid: string, leaf: string, guarded: ReadonlySet<string>): string | undefined => {
  const path = `${root}.${mid}`
  return guarded.has(path) || guarded.has(root) ? undefined : `${path}.${leaf}`
}

const unsafeChainPath = (ts: TsModule, n: TsNode, params: ReadonlySet<string>, guarded: ReadonlySet<string>): string | undefined => {
  if (!isNestedPlainProp(ts, n)) return undefined
  const root = rootIdentName(ts, n.expression)
  return root !== undefined && params.has(root) ? checkNestedGuard(root, n.expression.name.text, n.name.text, guarded) : undefined
}

const findUnsafeNestedRead = (ts: TsModule, body: TsNode, params: ReadonlySet<string>): string | undefined => {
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

const collectParamNames = (ts: TsModule, fn: FnNode): Set<string> => {
  const params = new Set<string>()
  fn.parameters.forEach((p) => {
    if (ts.isIdentifier(p.name)) params.add(p.name.text)
  })
  return params
}

const checkMemoComparator = (ts: TsModule, sf: TsSourceFile, file: string, call: CallExpr, fns: ReadonlyMap<string, FnNode>, out: ReactTreeDeepFinding[]): void => {
  const compFn = resolveFnArg(ts, call.arguments[1], fns)
  if (compFn?.body === undefined) return
  if (returnsConstTrue(ts, compFn.body)) {
    const m = "The `React.memo` comparator always returns `true`, permanently blocking all prop updates."
    return addFinding(
      out,
      "react-memo-unsafe-comparator",
      "error",
      "identity-leak",
      "React.memo",
      file,
      lineOf(sf, call),
      m,
      "New props -> comparator returns true -> never re-renders."
    )
  }
  const r = findUnsafeNestedRead(ts, compFn.body, collectParamNames(ts, compFn))
  if (r === undefined) return
  const m = `The \`React.memo\` comparator reads nested property \`${r}\` without optional chaining or a null guard.`
  addFinding(out, "react-memo-unsafe-comparator", "error", "identity-leak", "React.memo", file, lineOf(sf, call), m, `Pass null intermediate -> throws TypeError reading \`${r}\`.`)
}

const checkMaybeFnArg = (
  ctx: { ts: TsModule; sf: TsSourceFile; file: string; fns: ReadonlyMap<string, FnNode>; rep: Set<number>; out: ReactTreeDeepFinding[] },
  arg: TsExpression | undefined,
  label: string
): void => {
  const fn = resolveFnArg(ctx.ts, arg, ctx.fns)
  if (fn !== undefined) checkReducerOrUpdater(ctx.ts, ctx.sf, ctx.file, fn, label, ctx.rep, ctx.out)
}

const handleBailoutCall = (ts: TsModule, sf: TsSourceFile, file: string, node: CallExpr, fns: ReadonlyMap<string, FnNode>, rep: Set<number>, out: ReactTreeDeepFinding[]): void => {
  const callee = fastCalleeName(ts, node.expression)
  if (MEMO_CALLEES.has(callee)) checkMemoComparator(ts, sf, file, node, fns, out)
  const ctx = { ts, sf, file, fns, rep, out }
  if (REDUCER_CALLEES.has(callee)) checkMaybeFnArg(ctx, node.arguments[0], "useReducer")
  if (SETTER_NAME_RE.test(callee)) checkMaybeFnArg(ctx, node.arguments[0], callee)
}

const inspectBailoutFile = (ts: TsModule, file: string, sf: TsSourceFile, out: ReactTreeDeepFinding[]): void => {
  const localFns = collectLocalFns(ts, sf)
  const modMutables = collectModuleMutables(ts, sf, false)
  const reported = new Set<number>()
  localFns.forEach((fn, name) => {
    if (COMPONENT_NAME_RE.test(name) && fn.body !== undefined) checkComponentRenderBody(ts, sf, file, name, fn.body, modMutables, out)
  })
  const visit = (n: TsNode): void => {
    if (ts.isJsxOpeningElement(n) || ts.isJsxSelfClosingElement(n)) checkContextProvider(ts, sf, file, n, out)
    if (ts.isCallExpression(n)) handleBailoutCall(ts, sf, file, n, localFns, reported, out)
    ts.forEachChild(n, visit)
  }
  visit(sf)
}

/** Verify React 19 bailout, memo comparator, context stability, and render-purity contracts. */
export const verifyBailoutContracts = async (files: readonly ReactTreeSourceFile[], _opts: ReactTreeDeepOptions = {}): Promise<ReactTreeCheckResult> => {
  if (!files.some((f) => BAILOUT_CUE_RE.test(f.code))) return emptyCheckResult()
  const ts = await loadTypeScript()
  if (ts === undefined) return emptyCheckResult()
  const findings: ReactTreeDeepFinding[] = []
  files.forEach((file) => inspectBailoutFile(ts, file.path, getReactSourceFile(ts, file), findings))
  const ok = !findings.some((f) => f.severity === "error")
  const proved = ok
    ? [
        {
          subject: "bailout-contracts",
          property: "UpdateQueueAndMemoContracts",
          level: "static-ir-proved" as const,
          detail: "All checked bailout, memo, context, and purity contracts passed.",
        },
      ]
    : []
  return { ok, proofLevel: "static-ir-proved", findings, proved, receipts: [] }
}
