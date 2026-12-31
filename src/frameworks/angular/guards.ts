// lemmascript-exempt(io-adapter): AST guard helpers for Angular subscription cleanup, signal identity, and effect convergence.
import { unwrapExpr, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "../../verify/ast-utils"

const FINITE_PIPE_RE = /\b(?:takeUntilDestroyed|takeUntil|first|single|last|takeWhile)\s*\(|\btake\s*\(\s*\d+\s*\)/
const FINITE_ONLY_RE = /\b(?:takeUntilDestroyed|first|single|last|takeWhile)\s*\(|\btake\s*\(\s*\d+\s*\)/
const NON_SIGNAL_CTOR_RE = /^new\s+(?:Map|Set|WeakMap|WeakSet|Headers|URLSearchParams|FormData)\b/
const INJECT_HELPER_RE = /^inject[A-Z]\w*\s*\(|^inject\s*\(/
const SIGNAL_FACTORY_RE = /\b(?:signal|model|linkedSignal)\s*[<(.]|\bmodel\.required\b/
const FINITE_CLOSE_PROP_RE = /^(?:closed\$|afterClosed)$/
const DESTROY_NOTIFIER_RE = /destroy(?:ed)?\$?$/i
const TAKE_UNTIL_RE = /takeUntil\s*\(\s*(?:this\.)?([\w$]+)\s*\)/

const walk = (ts: TsModule, node: TsNode, visit: (n: TsNode) => void): void => {
  visit(node)
  ts.forEachChild(node, (child) => walk(ts, child, visit))
}

const getCalleeName = (ts: TsModule, call: import("typescript").CallExpression): string | undefined => {
  const expr = unwrapExpr(ts, call.expression)
  if (ts.isIdentifier(expr)) return expr.text
  return ts.isPropertyAccessExpression(expr) ? expr.name.text : undefined
}

const getReceiverExpr = (ts: TsModule, call: import("typescript").CallExpression): TsExpression | undefined => {
  const expr = unwrapExpr(ts, call.expression)
  return ts.isPropertyAccessExpression(expr) ? unwrapExpr(ts, expr.expression) : undefined
}

const leafIdent = (ts: TsModule, expr: TsExpression): string | undefined => {
  const cur = unwrapExpr(ts, expr)
  if (ts.isIdentifier(cur)) return cur.text
  return ts.isPropertyAccessExpression(cur) ? cur.name.text : undefined
}

const escapeRe = (s: string): string => s.replace(/[.*+?^${}()|[\]\\]/g, "\\$&")
const isInjectableRoot = (t: string): boolean => /@Injectable\b/.test(t) && /providedIn\s*:\s*['"]root['"]/.test(t)
const isRootProvidedService = (decTexts: readonly string[]): boolean => decTexts.some(isInjectableRoot)

const hasCompletedDestroyNotifier = (clsText: string, fieldText: string): boolean => {
  const m = TAKE_UNTIL_RE.exec(fieldText)
  if (m === null) return false
  return new RegExp(`\\b${escapeRe(m[1]!)}\\.complete\\s*\\(`).test(clsText)
}

const isNamedProp = (ts: TsModule, m: import("typescript").ClassElement, name: string): m is import("typescript").PropertyDeclaration =>
  ts.isPropertyDeclaration(m) && ts.isIdentifier(m.name) && m.name.text === name

const fieldInitText = (ts: TsModule, cls: import("typescript").ClassDeclaration, recvName: string | undefined): string | undefined => {
  if (recvName === undefined) return undefined
  const prop = cls.members.find((m): m is import("typescript").PropertyDeclaration => isNamedProp(ts, m, recvName))
  return prop?.initializer?.getText()
}

const hasFieldFinitePipe = (ts: TsModule, cls: import("typescript").ClassDeclaration, recvName: string | undefined, clsText: string): boolean => {
  const initText = fieldInitText(ts, cls, recvName)
  if (initText === undefined) return false
  return FINITE_ONLY_RE.test(initText) || hasCompletedDestroyNotifier(clsText, initText)
}

const isFiniteCloseStream = (ts: TsModule, call: import("typescript").CallExpression): boolean => {
  const recv = getReceiverExpr(ts, call)
  if (recv === undefined) return false
  const name = ts.isCallExpression(recv) ? getCalleeName(ts, recv) : leafIdent(ts, recv)
  return FINITE_CLOSE_PROP_RE.test(name ?? "")
}

const isRootRouterEventsSub = (recvText: string, decTexts: readonly string[]): boolean => isRootProvidedService(decTexts) && /\b_?router\.events\b/.test(recvText)

const isCompletedTeardownSubject = (recvName: string | undefined, clsText: string): boolean => {
  if (recvName === undefined) return false
  return DESTROY_NOTIFIER_RE.test(recvName) && new RegExp(`\\b${escapeRe(recvName)}\\??\\.complete\\s*\\(`).test(clsText)
}

const monitorReceiverName = (ts: TsModule, recv: TsExpression): string | undefined => {
  if (!ts.isCallExpression(recv) || getCalleeName(ts, recv) !== "monitor") return undefined
  const obj = getReceiverExpr(ts, recv)
  return obj !== undefined ? leafIdent(ts, obj) : undefined
}

const isFocusMonitorStopped = (ts: TsModule, call: import("typescript").CallExpression, destroyText: string): boolean => {
  const recv = getReceiverExpr(ts, call)
  const name = recv !== undefined ? monitorReceiverName(ts, recv) : undefined
  return name !== undefined && new RegExp(`\\b${escapeRe(name)}\\??\\.stopMonitoring\\s*\\(`).test(destroyText)
}

const keyManagerNameOf = (ts: TsModule, recv: TsExpression): string | undefined =>
  ts.isPropertyAccessExpression(recv) && recv.name.text === "change" ? leafIdent(ts, recv.expression) : undefined

const isKeyManagerDestroyed = (ts: TsModule, call: import("typescript").CallExpression, destroyText: string): boolean => {
  const recv = getReceiverExpr(ts, call)
  const kmName = recv !== undefined ? keyManagerNameOf(ts, recv) : undefined
  return kmName !== undefined && new RegExp(`\\b${escapeRe(kmName)}\\??\\.destroy\\s*\\(`).test(destroyText)
}

const pipeCleanupKind = (callText: string): string | undefined => {
  if (/\btakeUntilDestroyed\s*\(/.test(callText)) return "takeUntilDestroyed"
  if (/\btakeUntil\s*\(/.test(callText)) return "takeUntil"
  return FINITE_PIPE_RE.test(callText) ? "finite-operator" : undefined
}

const isNgOnDestroyMethod = (ts: TsModule, m: import("typescript").ClassElement): boolean => ts.isMethodDeclaration(m) && ts.isIdentifier(m.name) && m.name.text === "ngOnDestroy"

const destroyMethodText = (ts: TsModule, cls: import("typescript").ClassDeclaration, sf: TsSourceFile): string => {
  const method = cls.members.find((m) => isNgOnDestroyMethod(ts, m))
  return method !== undefined ? method.getText(sf) : ""
}

const decoratorTextsOf = (ts: TsModule, cls: import("typescript").ClassDeclaration, sf: TsSourceFile): readonly string[] =>
  ts.canHaveDecorators(cls) ? (ts.getDecorators(cls) ?? []).map((d) => d.getText(sf)) : []

const recvTextOf = (ts: TsModule, call: import("typescript").CallExpression, sf: TsSourceFile): string => {
  const recv = getReceiverExpr(ts, call)
  return recv !== undefined ? recv.getText(sf) : ""
}

const classifyDestroyOrRootCleanup = (
  ts: TsModule,
  sf: TsSourceFile,
  cls: import("typescript").ClassDeclaration,
  call: import("typescript").CallExpression
): string | undefined => {
  const decTexts = decoratorTextsOf(ts, cls, sf)
  if (isRootRouterEventsSub(recvTextOf(ts, call, sf), decTexts)) return "root-router-events"
  const dText = destroyMethodText(ts, cls, sf)
  if (isFocusMonitorStopped(ts, call, dText)) return "focus-monitor-stop"
  return isKeyManagerDestroyed(ts, call, dText) ? "key-manager-destroy" : undefined
}

const classifyFieldOrStreamCleanup = (
  ts: TsModule,
  cls: import("typescript").ClassDeclaration,
  call: import("typescript").CallExpression,
  clsText: string,
  recvName: string | undefined
): string | undefined => {
  if (hasFieldFinitePipe(ts, cls, recvName, clsText)) return "finite-field-stream"
  if (isFiniteCloseStream(ts, call)) return "finite-close-stream"
  return isCompletedTeardownSubject(recvName, clsText) ? "teardown-subject" : undefined
}

/** Classify safe Angular subscription cleanup patterns not covered by direct ngOnDestroy unsubscribe(). */
export const classifyExtendedCleanup = (
  ts: TsModule,
  sf: TsSourceFile,
  cls: import("typescript").ClassDeclaration,
  call: import("typescript").CallExpression,
  clsText: string
): string | undefined => {
  const direct = pipeCleanupKind(call.getText(sf))
  if (direct !== undefined) return direct
  const recv = getReceiverExpr(ts, call)
  const recvName = recv !== undefined ? leafIdent(ts, recv) : undefined
  return classifyFieldOrStreamCleanup(ts, cls, call, clsText, recvName) ?? classifyDestroyOrRootCleanup(ts, sf, cls, call)
}

const isNonSignalInit = (initText: string): boolean => !SIGNAL_FACTORY_RE.test(initText) && (NON_SIGNAL_CTOR_RE.test(initText) || INJECT_HELPER_RE.test(initText))

const isPropOrVarDecl = (ts: TsModule, node: TsNode): node is import("typescript").PropertyDeclaration | import("typescript").VariableDeclaration =>
  ts.isPropertyDeclaration(node) || ts.isVariableDeclaration(node)

const initializedDecl = (ts: TsModule, node: TsNode): { readonly name: string; readonly init: TsExpression } | undefined => {
  if (!isPropOrVarDecl(ts, node) || !ts.isIdentifier(node.name)) return undefined
  return node.initializer !== undefined ? { name: node.name.text, init: node.initializer } : undefined
}

const recordNonSignalDecl = (ts: TsModule, node: TsNode, sf: TsSourceFile, out: Set<string>): void => {
  const decl = initializedDecl(ts, node)
  if (decl !== undefined && isNonSignalInit(decl.init.getText(sf))) out.add(decl.name)
}

/** Collect identifiers explicitly initialized as non-signal services/containers (e.g., injectDateAdapter(), new Map()). */
export const collectNonSignalNames = (ts: TsModule, sf: TsSourceFile): ReadonlySet<string> => {
  const out = new Set<string>()
  walk(ts, sf, (n) => recordNonSignalDecl(ts, n, sf, out))
  return out
}

const isSingleArgWriter = (ts: TsModule, call: import("typescript").CallExpression, writerNames: ReadonlySet<string>): boolean =>
  writerNames.has(getCalleeName(ts, call) ?? "") && call.arguments.length === 1

/** True only when a call matches an Angular WritableSignal write (single arg, non-excluded receiver). */
export const isProbableSignalWrite = (ts: TsModule, call: import("typescript").CallExpression, writerNames: ReadonlySet<string>, nonSignalNames: ReadonlySet<string>): boolean => {
  if (!isSingleArgWriter(ts, call, writerNames)) return false
  const recv = getReceiverExpr(ts, call)
  const recvName = recv !== undefined ? leafIdent(ts, recv) : undefined
  return recvName === undefined || !nonSignalNames.has(recvName)
}

const zeroArgCallCallee = (ts: TsModule, expr: TsExpression): string | undefined => {
  const init = unwrapExpr(ts, expr)
  return ts.isCallExpression(init) && init.arguments.length === 0 ? leafIdent(ts, init.expression) : undefined
}

const recordSignalAlias = (ts: TsModule, decl: import("typescript").VariableDeclaration, map: Map<string, string>): void => {
  if (!ts.isIdentifier(decl.name) || decl.initializer === undefined) return
  const sig = zeroArgCallCallee(ts, decl.initializer)
  if (sig !== undefined) map.set(decl.name.text, sig)
}

/** Map local `const alias = this.sig()` bindings inside an effect callback to their underlying signal name. */
export const collectSignalAliases = (ts: TsModule, root: TsNode): ReadonlyMap<string, string> => {
  const map = new Map<string, string>()
  walk(ts, root, (n) => {
    if (ts.isVariableDeclaration(n)) recordSignalAlias(ts, n, map)
  })
  return map
}

const identNamesFor = (sigName: string, aliases: ReadonlyMap<string, string>): readonly string[] => {
  const names = [sigName]
  for (const [alias, target] of aliases) {
    if (target === sigName) names.push(alias)
  }
  return names
}

const exprMentionsAny = (exprText: string, names: readonly string[]): boolean => names.some((n) => new RegExp(`\\b${escapeRe(n)}\\b`).test(exprText))

const lastStatementExits = (ts: TsModule, stmt: import("typescript").Block): boolean => {
  const last = stmt.statements[stmt.statements.length - 1]
  return last !== undefined && statementAlwaysExits(ts, last)
}

const statementAlwaysExits = (ts: TsModule, stmt: import("typescript").Statement): boolean => {
  if (ts.isReturnStatement(stmt) || ts.isThrowStatement(stmt)) return true
  return ts.isBlock(stmt) && lastStatementExits(ts, stmt)
}

const isGuardIfStatement = (ts: TsModule, node: TsNode, names: readonly string[]): node is import("typescript").IfStatement =>
  ts.isIfStatement(node) && exprMentionsAny(node.expression.getText(), names)

const hasPrecedingExitGuard = (ts: TsModule, stmt: import("typescript").Statement, names: readonly string[]): boolean => {
  const parent = stmt.parent
  if (parent === undefined || !ts.isBlock(parent)) return false
  const idx = parent.statements.indexOf(stmt)
  return parent.statements.slice(0, idx).some((prev) => isGuardIfStatement(ts, prev, names) && statementAlwaysExits(ts, prev.thenStatement))
}

const checkNodeGuard = (ts: TsModule, cur: TsNode, names: readonly string[]): boolean =>
  isGuardIfStatement(ts, cur, names) || (ts.isStatement(cur) && hasPrecedingExitGuard(ts, cur, names))

/** True when a signal write is protected by an enclosing `if` or a preceding early-return guard referencing the signal or its alias. */
export const hasEffectConvergingGuard = (ts: TsModule, node: TsNode, sigName: string, stopAt: TsNode, aliases: ReadonlyMap<string, string>): boolean => {
  const names = identNamesFor(sigName, aliases)
  let cur: TsNode | undefined = node.parent
  while (cur !== undefined && cur !== stopAt) {
    if (checkNodeGuard(ts, cur, names)) return true
    cur = cur.parent
  }
  return false
}

const writesSharedState = (callText: string): boolean => /\bthis\.\w+\s*(?:\.(?:set|update)\s*\(|=)/.test(callText)

const findFlattenOp = (pipeCallText: string): "mergeMap" | "switchMap" | "exhaustMap" | undefined => {
  if (/\bmergeMap\s*\(/.test(pipeCallText)) return "mergeMap"
  if (/\bswitchMap\s*\(/.test(pipeCallText)) return "switchMap"
  return /\bexhaustMap\s*\(/.test(pipeCallText) ? "exhaustMap" : undefined
}

const toFlattenObligation = (
  sf: TsSourceFile,
  call: import("typescript").CallExpression,
  file: string,
  lineOf: (sf: TsSourceFile, n: TsNode) => number
): import("./extract").AngularObligation | undefined => {
  const callText = call.getText(sf)
  const op = findFlattenOp(callText)
  if (op === undefined || !writesSharedState(callText)) return undefined
  return op === "mergeMap"
    ? {
        ruleId: "angular/unbounded-mergemap-state-race",
        kind: "flatten",
        file,
        line: lineOf(sf, call),
        symbol: "mergeMap",
        strategy: "mergeMap",
        safe: false,
        detail: "mergeMap() writes shared component state without cancelling older in-flight requests; use switchMap() or exhaustMap().",
        counterexample: "req 0 starts -> req 1 starts and commits v1 -> req 0 finishes late and overwrites state with stale v0.",
      }
    : {
        ruleId: "angular/unbounded-mergemap-state-race",
        kind: "flatten",
        file,
        line: lineOf(sf, call),
        symbol: op,
        strategy: op,
        safe: true,
        detail: `${op}() prevents stale out-of-order emissions from overwriting newer state.`,
      }
}

/** Extract RxJS flattening-operator (`mergeMap` / `switchMap` / `exhaustMap`) state-race obligations. */
export const extractAngularFlattenObligations = (
  ts: TsModule,
  sf: TsSourceFile,
  file: string,
  calls: readonly import("typescript").CallExpression[],
  getCalleeName: (ts: TsModule, call: import("typescript").CallExpression) => string | undefined,
  lineOf: (sf: TsSourceFile, n: TsNode) => number
): readonly import("./extract").AngularObligation[] =>
  calls
    .filter((call) => getCalleeName(ts, call) === "subscribe")
    .map((call) => toFlattenObligation(sf, call, file, lineOf))
    .filter((ob): ob is import("./extract").AngularObligation => ob !== undefined)
