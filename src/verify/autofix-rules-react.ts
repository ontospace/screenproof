// lemmascript-exempt(io-adapter): AST-backed React autofix rules (lost updates, async unmount race, StrictMode idempotency).
import {
  collectNodes,
  findAncestor,
  findInnermostAtLine,
  hasIdentifierNamed,
  indentAt,
  isFunctionLikeNode,
  isUseEffectCall,
  lineAtOffset,
  nodeCoversLine,
  unwrapExpr,
  type FixContext,
  type TextEdit,
  type TsExpression,
  type TsModule,
  type TsNode,
} from "./autofix-ast"

const SETTER_RE = /^set([A-Z][A-Za-z0-9_]*)$/
const GUARD_HINT_RE = /\b(?:AbortController|signal|cancelled|canceled|active|mounted|ignore)\b/
const TIMER_CLEANUP = new Map<string, string>([
  ["setInterval", "clearInterval"],
  ["setTimeout", "clearTimeout"],
])
const GLOBAL_TIMER_RECEIVERS = new Set(["window", "globalThis"])

const stateVarForSetter = (setter: string): string | undefined => {
  const match = SETTER_RE.exec(setter)
  if (match === null) return undefined
  const stem = match[1]!
  return `${stem.charAt(0).toLowerCase()}${stem.slice(1)}`
}

const allowedLostUpdateOp = (ts: TsModule, kind: number): string | undefined => {
  const map = new Map<number, string>([
    [ts.SyntaxKind.PlusToken, "+"],
    [ts.SyntaxKind.MinusToken, "-"],
    [ts.SyntaxKind.AsteriskToken, "*"],
  ])
  return map.get(kind)
}

const isDisallowedRhsNode = (ts: TsModule, cur: TsNode, stateVar: string): boolean => {
  if (ts.isAwaitExpression(cur) || ts.isYieldExpression(cur)) return true
  return ts.isIdentifier(cur) && cur.text === stateVar
}

const containsDisallowedInRhs = (ts: TsModule, node: TsNode, stateVar: string): boolean => {
  let bad = false
  const visit = (cur: TsNode): void => {
    if (bad) return
    if (isDisallowedRhsNode(ts, cur, stateVar)) bad = true
    ts.forEachChild(cur, visit)
  }
  visit(node)
  return bad
}

const isNegatedStateExpr = (ctx: FixContext, arg: TsExpression, stateVar: string): boolean => {
  if (!ctx.ts.isPrefixUnaryExpression(arg)) return false
  if (arg.operator !== ctx.ts.SyntaxKind.ExclamationToken) return false
  const inner = unwrapExpr(ctx.ts, arg.operand)
  return ctx.ts.isIdentifier(inner) && inner.text === stateVar
}

const buildLostUpdateReplacement = (ctx: FixContext, call: import("typescript").CallExpression, stateVar: string): string | undefined => {
  const argRaw = call.arguments[0]
  if (call.arguments.length !== 1 || argRaw === undefined) return undefined
  const arg = unwrapExpr(ctx.ts, argRaw)
  return isNegatedStateExpr(ctx, arg, stateVar) ? "(prev) => !prev" : buildBinaryLostUpdate(ctx, arg, stateVar)
}

const isMatchingBinaryState = (ctx: FixContext, bin: import("typescript").BinaryExpression, stateVar: string): string | undefined => {
  const op = allowedLostUpdateOp(ctx.ts, bin.operatorToken.kind)
  const left = unwrapExpr(ctx.ts, bin.left)
  const ok = [op !== undefined, ctx.ts.isIdentifier(left) && left.text === stateVar, !containsDisallowedInRhs(ctx.ts, bin.right, stateVar)].every(Boolean)
  return ok ? op : undefined
}

const buildBinaryLostUpdate = (ctx: FixContext, arg: TsExpression, stateVar: string): string | undefined => {
  if (!ctx.ts.isBinaryExpression(arg)) return undefined
  const op = isMatchingBinaryState(ctx, arg, stateVar)
  return op === undefined ? undefined : `(prev) => prev ${op} ${arg.right.getText(ctx.sf)}`
}

const lostUpdateEditForCall = (ctx: FixContext, call: import("typescript").CallExpression, setter: string, stateVar: string, code: string): TextEdit | undefined => {
  if (!ctx.ts.isIdentifier(call.expression) || call.expression.text !== setter) return undefined
  const replacement = buildLostUpdateReplacement(ctx, call, stateVar)
  if (replacement === undefined) return undefined
  const arg = call.arguments[0]!
  return { start: arg.getStart(ctx.sf), end: arg.getEnd(), replacement, code, line: lineAtOffset(ctx.sf, call.getStart(ctx.sf)) }
}

const collectSameScopeCalls = (ts: TsModule, scope: TsNode): import("typescript").CallExpression[] => {
  const out: import("typescript").CallExpression[] = []
  const visit = (node: TsNode): void => {
    if (node !== scope && isFunctionLikeNode(ts, node)) return
    if (ts.isCallExpression(node)) out.push(node)
    ts.forEachChild(node, visit)
  }
  visit(scope)
  return out
}

const enclosingScopeNode = (ts: TsModule, call: TsNode): TsNode => {
  const fn = findAncestor(call.parent, (n): n is import("typescript").FunctionLikeDeclarationBase => isFunctionLikeNode(ts, n))
  return fn?.body ?? call
}

const findLostUpdateTarget = (
  ctx: FixContext,
  line: number
): { readonly call: import("typescript").CallExpression; readonly setter: string; readonly stateVar: string } | undefined => {
  const call = findInnermostAtLine(ctx, line, (n): n is import("typescript").CallExpression => ctx.ts.isCallExpression(n) && ctx.ts.isIdentifier(n.expression))
  if (call === undefined || !ctx.ts.isIdentifier(call.expression)) return undefined
  const setter = call.expression.text
  const stateVar = stateVarForSetter(setter)
  return stateVar === undefined ? undefined : { call, setter, stateVar }
}

/** Rule 2: `react/lost-updates` across matching setter/state calls in the same function scope. */
export const fixLostUpdatesAtLine = (ctx: FixContext, line: number, code: string): TextEdit[] => {
  const target = findLostUpdateTarget(ctx, line)
  if (target === undefined) return []
  const scope = enclosingScopeNode(ctx.ts, target.call)
  return collectSameScopeCalls(ctx.ts, scope)
    .map((candidate) => lostUpdateEditForCall(ctx, candidate, target.setter, target.stateVar, code))
    .filter((edit): edit is TextEdit => edit !== undefined)
}

const isFnWithBlock = (ts: TsModule, cb: TsExpression | undefined): cb is import("typescript").ArrowFunction | import("typescript").FunctionExpression =>
  cb !== undefined && (ts.isArrowFunction(cb) || ts.isFunctionExpression(cb))

const getEffectBlock = (ctx: FixContext, line: number): { readonly call: import("typescript").CallExpression; readonly body: import("typescript").Block } | undefined => {
  const calls = collectNodes(ctx.ts, ctx.sf, (n): n is import("typescript").CallExpression => isUseEffectCall(ctx.ts, n) && nodeCoversLine(ctx.sf, n, line))
  calls.sort((a, b) => a.getEnd() - a.getStart(ctx.sf) - (b.getEnd() - b.getStart(ctx.sf)))
  const call = calls[0]
  const cb = call?.arguments[0]
  if (call === undefined || !isFnWithBlock(ctx.ts, cb)) return undefined
  return ctx.ts.isBlock(cb.body) ? { call, body: cb.body } : undefined
}

const isScopedReturn = (ts: TsModule, node: TsNode, block: import("typescript").Block): boolean => node !== block && isFunctionLikeNode(ts, node)

const hasDirectReturnStmt = (ts: TsModule, block: import("typescript").Block): boolean => {
  let found = false
  const visit = (node: TsNode): void => {
    if (found || isScopedReturn(ts, node, block)) return
    if (ts.isReturnStatement(node)) found = true
    ts.forEachChild(node, visit)
  }
  visit(block)
  return found
}

const isThenCall = (ts: TsModule, node: TsNode): node is import("typescript").CallExpression =>
  ts.isCallExpression(node) && ts.isPropertyAccessExpression(node.expression) && node.expression.name.text === "then"

const isSimpleSetterCall = (ts: TsModule, expr: TsExpression): boolean => ts.isCallExpression(expr) && ts.isIdentifier(expr.expression) && SETTER_RE.test(expr.expression.text)

const isSimpleSetterStmt = (ts: TsModule, stmt: import("typescript").Statement): boolean => ts.isExpressionStatement(stmt) && isSimpleSetterCall(ts, stmt.expression)

const isComplexFlowNode = (ts: TsModule, node: TsNode): boolean =>
  new Set<number>([
    ts.SyntaxKind.TryStatement,
    ts.SyntaxKind.SwitchStatement,
    ts.SyntaxKind.ForStatement,
    ts.SyntaxKind.WhileStatement,
    ts.SyntaxKind.DoStatement,
    ts.SyntaxKind.AwaitExpression,
  ]).has(node.kind)

const hasComplexControlFlow = (ts: TsModule, root: TsNode): boolean => {
  let complex = false
  const visit = (node: TsNode): void => {
    if (complex) return
    if (isComplexFlowNode(ts, node)) complex = true
    ts.forEachChild(node, visit)
  }
  visit(root)
  return complex
}

const hasAbruptThenControl = (ts: TsModule, block: import("typescript").Block): boolean =>
  block.statements.some((s) => new Set<number>([ts.SyntaxKind.ReturnStatement, ts.SyntaxKind.ThrowStatement, ts.SyntaxKind.IfStatement]).has(s.kind))

const collectThenSetterEdits = (ctx: FixContext, effectBody: import("typescript").Block, code: string): TextEdit[] => {
  const thenCalls = collectNodes(ctx.ts, effectBody, (n): n is import("typescript").CallExpression => isThenCall(ctx.ts, n))
  const edits: TextEdit[] = []
  for (const tc of thenCalls) edits.push(...guardOneThenCallback(ctx, tc, code))
  return edits
}

const guardOneThenCallback = (ctx: FixContext, tc: import("typescript").CallExpression, code: string): TextEdit[] => {
  const cb = tc.arguments[0]
  if (!isFnWithBlock(ctx.ts, cb)) return []
  return ctx.ts.isBlock(cb.body) ? guardThenBlock(ctx, cb.body, code) : guardThenExprBody(ctx, cb.body, code)
}

const guardThenBlock = (ctx: FixContext, body: import("typescript").Block, code: string): TextEdit[] => {
  if (hasAbruptThenControl(ctx.ts, body) || hasComplexControlFlow(ctx.ts, body)) return []
  return body.statements
    .filter((stmt) => isSimpleSetterStmt(ctx.ts, stmt))
    .map((stmt) => ({
      start: stmt.getStart(ctx.sf),
      end: stmt.getEnd(),
      replacement: `if (active) { ${stmt.getText(ctx.sf)} }`,
      code,
      line: lineAtOffset(ctx.sf, stmt.getStart(ctx.sf)),
    }))
}

const guardThenExprBody = (ctx: FixContext, expr: TsExpression, code: string): TextEdit[] => {
  if (!isSimpleSetterCall(ctx.ts, unwrapExpr(ctx.ts, expr))) return []
  const raw = expr.getText(ctx.sf)
  return [{ start: expr.getStart(ctx.sf), end: expr.getEnd(), replacement: `{ if (active) { ${raw}; } }`, code, line: lineAtOffset(ctx.sf, expr.getStart(ctx.sf)) }]
}

const effectIndent = (ctx: FixContext, body: import("typescript").Block): { readonly base: string; readonly inner: string } => {
  const base = indentAt(ctx.code, body.getEnd() - 1)
  const firstStmt = body.statements[0]
  const inner = firstStmt !== undefined ? indentAt(ctx.code, firstStmt.getStart(ctx.sf)) : `${base}  `
  return { base, inner }
}

const isAsyncRaceEligible = (ctx: FixContext, body: import("typescript").Block): boolean =>
  [!hasDirectReturnStmt(ctx.ts, body), !hasComplexControlFlow(ctx.ts, body), !GUARD_HINT_RE.test(body.getText(ctx.sf)), !hasIdentifierNamed(ctx.ts, body, "active")].every(Boolean)

/** Rule 4: `react/async-unmount-race` — add `let active = true`, guard `.then` setters, and return cleanup. */
export const fixAsyncUnmountRaceAtLine = (ctx: FixContext, line: number, code: string): TextEdit[] => {
  const eff = getEffectBlock(ctx, line)
  if (eff === undefined || !isAsyncRaceEligible(ctx, eff.body)) return []
  const setterEdits = collectThenSetterEdits(ctx, eff.body, code)
  if (setterEdits.length === 0) return []
  const ind = effectIndent(ctx, eff.body)
  const openPos = eff.body.getStart(ctx.sf) + 1
  const closePos = eff.body.getEnd() - 1
  const effLine = lineAtOffset(ctx.sf, eff.call.getStart(ctx.sf))
  return [
    { start: openPos, end: openPos, replacement: `\n${ind.inner}let active = true;`, code, line: effLine },
    ...setterEdits,
    { start: closePos, end: closePos, replacement: `${ind.inner}return () => { active = false; };\n${ind.base}`, code, line: effLine },
  ]
}

interface ResourceMatch {
  readonly kind: "timer" | "listener"
  readonly stmt: import("typescript").Statement
  readonly call: import("typescript").CallExpression
  readonly timerApi?: string
  readonly timerVar?: string
  readonly listenerTarget?: string
  readonly eventText?: string
  readonly handlerText?: string
  readonly optionsText?: string
}

const isGlobalTimerProp = (ts: TsModule, expr: TsExpression): expr is import("typescript").PropertyAccessExpression =>
  ts.isPropertyAccessExpression(expr) && ts.isIdentifier(expr.expression) && GLOBAL_TIMER_RECEIVERS.has(expr.expression.text)

const matchTimerCall = (ctx: FixContext, call: import("typescript").CallExpression): string | undefined => {
  const expr = call.expression
  if (ctx.ts.isIdentifier(expr)) return TIMER_CLEANUP.get(expr.text)
  return isGlobalTimerProp(ctx.ts, expr) ? TIMER_CLEANUP.get(expr.name.text) : undefined
}

const matchTimerStmt = (ctx: FixContext, stmt: import("typescript").Statement): ResourceMatch | undefined => {
  if (ctx.ts.isExpressionStatement(stmt) && ctx.ts.isCallExpression(stmt.expression)) {
    const cleanup = matchTimerCall(ctx, stmt.expression)
    return cleanup === undefined ? undefined : { kind: "timer", stmt, call: stmt.expression, timerApi: cleanup }
  }
  return matchConstTimerStmt(ctx, stmt)
}

const extractSingleConstDecl = (ctx: FixContext, stmt: import("typescript").Statement): import("typescript").VariableDeclaration | undefined => {
  if (!ctx.ts.isVariableStatement(stmt) || stmt.declarationList.declarations.length !== 1) return undefined
  const isConst = (stmt.declarationList.flags & ctx.ts.NodeFlags.Const) !== 0
  return isConst ? stmt.declarationList.declarations[0] : undefined
}

const isConstCallDecl = (
  ts: TsModule,
  decl: import("typescript").VariableDeclaration | undefined
): decl is import("typescript").VariableDeclaration & { readonly name: import("typescript").Identifier; readonly initializer: import("typescript").CallExpression } =>
  decl !== undefined && ts.isIdentifier(decl.name) && decl.initializer !== undefined && ts.isCallExpression(decl.initializer)

const matchConstTimerStmt = (ctx: FixContext, stmt: import("typescript").Statement): ResourceMatch | undefined => {
  const decl = extractSingleConstDecl(ctx, stmt)
  if (!isConstCallDecl(ctx.ts, decl)) return undefined
  const cleanup = matchTimerCall(ctx, decl.initializer)
  return cleanup === undefined ? undefined : { kind: "timer", stmt, call: decl.initializer, timerApi: cleanup, timerVar: decl.name.text }
}

const isSimpleCaptureObject = (ts: TsModule, node: TsNode): boolean =>
  ts.isObjectLiteralExpression(node) && node.properties.every((p) => ts.isPropertyAssignment(p) && !p.name.getText().includes("signal"))

const isRepeatableOptionsArg = (ts: TsModule, opt: TsExpression | undefined): boolean => {
  if (opt === undefined) return true
  const inner = unwrapExpr(ts, opt)
  const boolOrIdent = new Set<number>([ts.SyntaxKind.TrueKeyword, ts.SyntaxKind.FalseKeyword, ts.SyntaxKind.Identifier])
  return boolOrIdent.has(inner.kind) || isSimpleCaptureObject(ts, inner)
}

const isAddListenerCallee = (ts: TsModule, callee: TsExpression): boolean => {
  if (ts.isPropertyAccessExpression(callee)) return callee.name.text === "addEventListener"
  return ts.isIdentifier(callee) && callee.text === "addEventListener"
}

const matchListenerStmt = (ctx: FixContext, stmt: import("typescript").Statement): ResourceMatch | undefined => {
  if (!ctx.ts.isExpressionStatement(stmt) || !ctx.ts.isCallExpression(stmt.expression)) return undefined
  const call = stmt.expression
  return isAddListenerCallee(ctx.ts, call.expression) ? buildListenerResource(ctx, stmt, call, call.expression) : undefined
}

const isValidListenerArgs = (ctx: FixContext, call: import("typescript").CallExpression): boolean => {
  const evt = call.arguments[0]
  const handler = call.arguments[1]
  const validEvtKinds = new Set<number>([ctx.ts.SyntaxKind.StringLiteral, ctx.ts.SyntaxKind.NoSubstitutionTemplateLiteral, ctx.ts.SyntaxKind.Identifier])
  return [
    evt !== undefined && validEvtKinds.has(evt.kind),
    handler !== undefined && ctx.ts.isIdentifier(unwrapExpr(ctx.ts, handler)),
    isRepeatableOptionsArg(ctx.ts, call.arguments[2]),
  ].every(Boolean)
}

const buildListenerResource = (
  ctx: FixContext,
  stmt: import("typescript").Statement,
  call: import("typescript").CallExpression,
  callee: TsExpression
): ResourceMatch | undefined => {
  if (!isValidListenerArgs(ctx, call)) return undefined
  const evt = call.arguments[0]!
  const handler = call.arguments[1]!
  const opts = call.arguments[2]
  const target = ctx.ts.isPropertyAccessExpression(callee) ? `${callee.expression.getText(ctx.sf)}.` : ""
  const optField = opts !== undefined ? { optionsText: opts.getText(ctx.sf) } : {}
  return { kind: "listener", stmt, call, listenerTarget: target, eventText: evt.getText(ctx.sf), handlerText: handler.getText(ctx.sf), ...optField }
}

const findSingleResource = (ctx: FixContext, body: import("typescript").Block): ResourceMatch | undefined => {
  const found = body.statements.map((stmt) => matchTimerStmt(ctx, stmt) ?? matchListenerStmt(ctx, stmt)).filter((res): res is ResourceMatch => res !== undefined)
  return found.length === 1 ? found[0] : undefined
}

const buildCleanupEdits = (ctx: FixContext, body: import("typescript").Block, res: ResourceMatch, code: string): TextEdit[] => {
  const ind = effectIndent(ctx, body)
  const closePos = body.getEnd() - 1
  const line = lineAtOffset(ctx.sf, res.call.getStart(ctx.sf))
  if (res.kind !== "listener") return buildTimerCleanupEdits(ctx, res, ind, closePos, code, line)
  const optsPart = res.optionsText !== undefined ? `, ${res.optionsText}` : ""
  const cleanup = `${res.listenerTarget}removeEventListener(${res.eventText}, ${res.handlerText}${optsPart});`
  return [{ start: closePos, end: closePos, replacement: `${ind.inner}return () => { ${cleanup} };\n${ind.base}`, code, line }]
}

const buildTimerCleanupEdits = (
  ctx: FixContext,
  res: ResourceMatch,
  ind: { readonly base: string; readonly inner: string },
  closePos: number,
  code: string,
  line: number
): TextEdit[] => {
  const idName = res.timerVar ?? "timerId"
  const edits: TextEdit[] = []
  if (res.timerVar === undefined) {
    if (hasIdentifierNamed(ctx.ts, ctx.sf, idName)) return []
    const start = res.call.getStart(ctx.sf)
    edits.push({ start, end: start, replacement: `const ${idName} = `, code, line })
  }
  edits.push({ start: closePos, end: closePos, replacement: `${ind.inner}return () => { ${res.timerApi}(${idName}); };\n${ind.base}`, code, line })
  return edits
}

const isStrictModeEligible = (ctx: FixContext, body: import("typescript").Block): boolean =>
  [hasDirectReturnStmt(ctx.ts, body), hasComplexControlFlow(ctx.ts, body)].every((b) => !b)

/** Rule 5: `react/strict-mode-idempotency` — add cleanup for single timer or identifier event listener in `useEffect`. */
export const fixStrictModeIdempotencyAtLine = (ctx: FixContext, line: number, code: string): TextEdit[] => {
  const eff = getEffectBlock(ctx, line)
  if (eff === undefined || !isStrictModeEligible(ctx, eff.body)) return []
  const res = findSingleResource(ctx, eff.body)
  return res === undefined ? [] : buildCleanupEdits(ctx, eff.body, res, code)
}
