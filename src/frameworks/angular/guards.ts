// AST guard helpers for Angular subscription cleanup, signal identity, and effect convergence.
import { unwrapExpr, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "../../verify/ast-utils"
import type { CleanupBranchSpec, CleanupOp, PurityBranchSpec, PurityOp, RxFlattenOp } from "../../verify/symbolic-reactive"

const FINITE_PIPE_RE = /\b(?:takeUntilDestroyed|takeUntil|first|single|last|takeWhile)\s*\(|\btake\s*\(\s*\d+\s*\)/
const FINITE_ONLY_RE = /\b(?:takeUntilDestroyed|first|single|last|takeWhile)\s*\(|\btake\s*\(\s*\d+\s*\)/
const NON_SIGNAL_CTOR_RE = /^new\s+(?:Map|Set|WeakMap|WeakSet|Headers|URLSearchParams|FormData)\b/
const INJECT_HELPER_RE = /^inject[A-Z]\w*\s*\(|^inject\s*\(/
const SIGNAL_FACTORY_RE = /\b(?:signal|model|linkedSignal)\s*[<(.]|\bmodel\.required\b/
const FINITE_CLOSE_PROP_RE = /^(?:closed\$|afterClosed)$/
const DESTROY_NOTIFIER_RE = /destroy(?:ed)?\$?$/i
const TAKE_UNTIL_RE = /takeUntil\s*\(\s*(?:this\.)?([\w$]+)\s*\)/

export const walk = (ts: TsModule, node: TsNode, visit: (n: TsNode) => void): void => {
  visit(node)
  ts.forEachChild(node, (child) => walk(ts, child, visit))
}

export const getCalleeName = (ts: TsModule, call: import("../../lang/ts").CallExpression): string | undefined => {
  const expr = unwrapExpr(ts, call.expression)
  if (ts.isIdentifier(expr)) return expr.text
  return ts.isPropertyAccessExpression(expr) ? expr.name.text : undefined
}

export const getReceiverExpr = (ts: TsModule, call: import("../../lang/ts").CallExpression): TsExpression | undefined => {
  const expr = unwrapExpr(ts, call.expression)
  return ts.isPropertyAccessExpression(expr) ? unwrapExpr(ts, expr.expression) : undefined
}

export const leafIdent = (ts: TsModule, expr: TsExpression): string | undefined => {
  const cur = unwrapExpr(ts, expr)
  if (ts.isIdentifier(cur)) return cur.text
  return ts.isPropertyAccessExpression(cur) ? cur.name.text : undefined
}

const escapeRe = (s: string): string => s.replace(/[.*+?^${}()|[\]\\]/g, "\\$&")
const isInjectableRoot = (t: string): boolean => /@Injectable\b/.test(t) && /providedIn\s*:\s*['"]root['"]/.test(t)
const isRootProvidedService = (decTexts: readonly string[]): boolean => decTexts.some(isInjectableRoot)

const hasCompletedDestroyNotifier = (clsText: string, fieldText: string): boolean => {
  const m = TAKE_UNTIL_RE.exec(fieldText)
  if (m === null || m[1] === undefined) return false
  return new RegExp(`\\b${escapeRe(m[1])}\\.complete\\s*\\(`).test(clsText)
}

const isNamedProp = (ts: TsModule, m: import("../../lang/ts").ClassElement, name: string): m is import("../../lang/ts").PropertyDeclaration =>
  ts.isPropertyDeclaration(m) && ts.isIdentifier(m.name) && m.name.text === name

const fieldInitText = (ts: TsModule, cls: import("../../lang/ts").ClassDeclaration, recvName: string | undefined): string | undefined => {
  if (recvName === undefined) return undefined
  const prop = cls.members.find((m): m is import("../../lang/ts").PropertyDeclaration => isNamedProp(ts, m, recvName))
  return prop?.initializer?.getText()
}

const hasFieldFinitePipe = (ts: TsModule, cls: import("../../lang/ts").ClassDeclaration, recvName: string | undefined, clsText: string): boolean => {
  const initText = fieldInitText(ts, cls, recvName)
  if (initText === undefined) return false
  return FINITE_ONLY_RE.test(initText) || hasCompletedDestroyNotifier(clsText, initText)
}

const isFiniteCloseStream = (ts: TsModule, call: import("../../lang/ts").CallExpression): boolean => {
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

const isFocusMonitorStopped = (ts: TsModule, call: import("../../lang/ts").CallExpression, destroyText: string): boolean => {
  const recv = getReceiverExpr(ts, call)
  const name = recv !== undefined ? monitorReceiverName(ts, recv) : undefined
  return name !== undefined && new RegExp(`\\b${escapeRe(name)}\\??\\.stopMonitoring\\s*\\(`).test(destroyText)
}

const keyManagerNameOf = (ts: TsModule, recv: TsExpression): string | undefined =>
  ts.isPropertyAccessExpression(recv) && recv.name.text === "change" ? leafIdent(ts, recv.expression) : undefined

const isKeyManagerDestroyed = (ts: TsModule, call: import("../../lang/ts").CallExpression, destroyText: string): boolean => {
  const recv = getReceiverExpr(ts, call)
  const kmName = recv !== undefined ? keyManagerNameOf(ts, recv) : undefined
  return kmName !== undefined && new RegExp(`\\b${escapeRe(kmName)}\\??\\.destroy\\s*\\(`).test(destroyText)
}

const pipeCleanupKind = (callText: string): string | undefined => {
  if (/\btakeUntilDestroyed\s*\(/.test(callText)) return "takeUntilDestroyed"
  if (/\btakeUntil\s*\(/.test(callText)) return "takeUntil"
  return FINITE_PIPE_RE.test(callText) ? "finite-operator" : undefined
}

const isNgOnDestroyMethod = (ts: TsModule, m: import("../../lang/ts").ClassElement): boolean =>
  ts.isMethodDeclaration(m) && ts.isIdentifier(m.name) && m.name.text === "ngOnDestroy"

const destroyMethodText = (ts: TsModule, cls: import("../../lang/ts").ClassDeclaration, sf: TsSourceFile): string => {
  const method = cls.members.find((m) => isNgOnDestroyMethod(ts, m))
  return method !== undefined ? method.getText(sf) : ""
}

const decoratorTextsOf = (ts: TsModule, cls: import("../../lang/ts").ClassDeclaration, sf: TsSourceFile): readonly string[] =>
  ts.canHaveDecorators(cls) ? (ts.getDecorators(cls) ?? []).map((d) => d.getText(sf)) : []

const recvTextOf = (ts: TsModule, call: import("../../lang/ts").CallExpression, sf: TsSourceFile): string => {
  const recv = getReceiverExpr(ts, call)
  return recv !== undefined ? recv.getText(sf) : ""
}

const classifyDestroyOrRootCleanup = (
  ts: TsModule,
  sf: TsSourceFile,
  cls: import("../../lang/ts").ClassDeclaration,
  call: import("../../lang/ts").CallExpression
): string | undefined => {
  const decTexts = decoratorTextsOf(ts, cls, sf)
  if (isRootRouterEventsSub(recvTextOf(ts, call, sf), decTexts)) return "root-router-events"
  const dText = destroyMethodText(ts, cls, sf)
  if (isFocusMonitorStopped(ts, call, dText)) return "focus-monitor-stop"
  return isKeyManagerDestroyed(ts, call, dText) ? "key-manager-destroy" : undefined
}

const classifyFieldOrStreamCleanup = (
  ts: TsModule,
  cls: import("../../lang/ts").ClassDeclaration,
  call: import("../../lang/ts").CallExpression,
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
  cls: import("../../lang/ts").ClassDeclaration,
  call: import("../../lang/ts").CallExpression,
  clsText: string
): string | undefined => {
  const direct = pipeCleanupKind(call.getText(sf))
  if (direct !== undefined) return direct
  const recv = getReceiverExpr(ts, call)
  const recvName = recv !== undefined ? leafIdent(ts, recv) : undefined
  return classifyFieldOrStreamCleanup(ts, cls, call, clsText, recvName) ?? classifyDestroyOrRootCleanup(ts, sf, cls, call)
}

const isNonSignalInit = (initText: string): boolean => !SIGNAL_FACTORY_RE.test(initText) && (NON_SIGNAL_CTOR_RE.test(initText) || INJECT_HELPER_RE.test(initText))

const isPropOrVarDecl = (ts: TsModule, node: TsNode): node is import("../../lang/ts").PropertyDeclaration | import("../../lang/ts").VariableDeclaration =>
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

const isSingleArgWriter = (ts: TsModule, call: import("../../lang/ts").CallExpression, writerNames: ReadonlySet<string>): boolean =>
  writerNames.has(getCalleeName(ts, call) ?? "") && call.arguments.length === 1

/** True only when a call matches an Angular WritableSignal write (single arg, non-excluded receiver). */
export const isProbableSignalWrite = (
  ts: TsModule,
  call: import("../../lang/ts").CallExpression,
  writerNames: ReadonlySet<string>,
  nonSignalNames: ReadonlySet<string>
): boolean => {
  if (!isSingleArgWriter(ts, call, writerNames)) return false
  const recv = getReceiverExpr(ts, call)
  const recvName = recv !== undefined ? leafIdent(ts, recv) : undefined
  return recvName === undefined || !nonSignalNames.has(recvName)
}

const zeroArgCallCallee = (ts: TsModule, expr: TsExpression): string | undefined => {
  const init = unwrapExpr(ts, expr)
  return ts.isCallExpression(init) && init.arguments.length === 0 ? leafIdent(ts, init.expression) : undefined
}

const recordSignalAlias = (ts: TsModule, decl: import("../../lang/ts").VariableDeclaration, map: Map<string, string>): void => {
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

const lastStatementExits = (ts: TsModule, stmt: import("../../lang/ts").Block): boolean => {
  const last = stmt.statements[stmt.statements.length - 1]
  return last !== undefined && statementAlwaysExits(ts, last)
}

const statementAlwaysExits = (ts: TsModule, stmt: import("../../lang/ts").Statement): boolean => {
  if (ts.isReturnStatement(stmt) || ts.isThrowStatement(stmt)) return true
  return ts.isBlock(stmt) && lastStatementExits(ts, stmt)
}

const isGuardIfStatement = (ts: TsModule, node: TsNode, names: readonly string[]): node is import("../../lang/ts").IfStatement =>
  ts.isIfStatement(node) && exprMentionsAny(node.expression.getText(), names)

const hasPrecedingExitGuard = (ts: TsModule, stmt: import("../../lang/ts").Statement, names: readonly string[]): boolean => {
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

const findFlattenOp = (pipeCallText: string): "mergeMap" | "switchMap" | "exhaustMap" | "concatMap" | undefined => {
  if (/\bmergeMap\s*\(/.test(pipeCallText)) return "mergeMap"
  if (/\bswitchMap\s*\(/.test(pipeCallText)) return "switchMap"
  if (/\bconcatMap\s*\(/.test(pipeCallText)) return "concatMap"
  return /\bexhaustMap\s*\(/.test(pipeCallText) ? "exhaustMap" : undefined
}

const FLATTEN_OP_MAP: Readonly<Record<"mergeMap" | "switchMap" | "exhaustMap" | "concatMap", RxFlattenOp>> = {
  mergeMap: "MergeMap",
  switchMap: "SwitchMap",
  exhaustMap: "ExhaustMap",
  concatMap: "ConcatMap",
}

const toFlattenObligation = (
  sf: TsSourceFile,
  call: import("../../lang/ts").CallExpression,
  file: string,
  lineOf: (sf: TsSourceFile, n: TsNode) => number
): import("./extract").AngularObligation | undefined => {
  const callText = call.getText(sf)
  const op = findFlattenOp(callText)
  if (op === undefined || !writesSharedState(callText)) return undefined
  const flattenOp = FLATTEN_OP_MAP[op]
  return op === "mergeMap"
    ? {
        ruleId: "angular/unbounded-mergemap-state-race",
        kind: "flatten",
        file,
        line: lineOf(sf, call),
        symbol: "mergeMap",
        strategy: "mergeMap",
        flattenOp,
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
        flattenOp,
        safe: true,
        detail: `${op}() prevents stale out-of-order emissions from overwriting newer state.`,
      }
}

/** Extract RxJS flattening-operator (`mergeMap` / `switchMap` / `exhaustMap` / `concatMap`) state-race obligations. */
export const extractAngularFlattenObligations = (
  ts: TsModule,
  sf: TsSourceFile,
  file: string,
  calls: readonly import("../../lang/ts").CallExpression[],
  getCalleeName: (ts: TsModule, call: import("../../lang/ts").CallExpression) => string | undefined,
  lineOf: (sf: TsSourceFile, n: TsNode) => number
): readonly import("./extract").AngularObligation[] =>
  calls
    .filter((call) => getCalleeName(ts, call) === "subscribe")
    .map((call) => toFlattenObligation(sf, call, file, lineOf))
    .filter((ob): ob is import("./extract").AngularObligation => ob !== undefined)

/** Extract per-branch CFG nodes across if, switch, and try/catch/finally inside Angular computed(). */
export const collectAngularComputedBranches = (
  ts: TsModule,
  sf: TsSourceFile,
  body: TsNode,
  nonSignalNames: ReadonlySet<string>,
  collectCalls: (ts: TsModule, root: TsNode) => readonly import("../../lang/ts").CallExpression[],
  writerNames: ReadonlySet<string>
): readonly PurityBranchSpec[] => {
  const out: PurityBranchSpec[] = []
  const branchSpec = (label: string, ws: readonly import("../../lang/ts").CallExpression[]): PurityBranchSpec => ({
    label,
    reads: 1,
    writes: ws.length,
    ops: [{ kind: "read" }, ...ws.map((): PurityOp => ({ kind: "write" }))],
  })
  const callsW = (root: TsNode) => collectCalls(ts, root).filter((c) => isProbableSignalWrite(ts, c, writerNames, nonSignalNames))
  const visit = (n: TsNode): void => {
    if (ts.isIfStatement(n)) {
      const lbl = n.expression.getText(sf).trim() || "if"
      out.push(branchSpec(lbl, callsW(n.thenStatement)), n.elseStatement ? branchSpec(`else (${lbl})`, callsW(n.elseStatement)) : branchSpec(`fallthrough (${lbl})`, []))
      return
    }
    if (ts.isSwitchStatement(n)) {
      for (const cl of n.caseBlock.clauses) {
        const lbl = ts.isCaseClause(cl) ? `case ${cl.expression.getText(sf).trim()}` : "default"
        out.push(
          branchSpec(
            lbl,
            cl.statements.flatMap((st) => callsW(st))
          )
        )
      }
      return
    }
    if (ts.isTryStatement(n)) {
      out.push(branchSpec("try", callsW(n.tryBlock)))
      if (n.catchClause !== undefined) out.push(branchSpec("catch", callsW(n.catchClause.block)))
      if (n.finallyBlock !== undefined) out.push(branchSpec("finally", callsW(n.finallyBlock)))
      return
    }
    ts.forEachChild(n, visit)
  }
  visit(body)
  return out.length > 0 ? out : [branchSpec("computed", callsW(body))]
}

/** Extract real acquire/dispose branches across if, try/catch/finally, and early return around subscribe(). */
export const collectAngularSubscriptionBranches = (
  ts: TsModule,
  sf: TsSourceFile,
  call: import("../../lang/ts").CallExpression,
  disposes: boolean,
  strategy: string | undefined
): readonly CleanupBranchSpec[] => {
  const label = strategy ?? "subscribe"
  const subOps: readonly CleanupOp[] = disposes ? ["acquire", "dispose"] : ["acquire"]
  let owner: TsNode | undefined = call.parent
  while (owner !== undefined && !ts.isBlock(owner)) owner = owner.parent
  if (owner === undefined || !ts.isBlock(owner)) return [{ label, acquires: true, disposes, ops: subOps }]
  const out: CleanupBranchSpec[] = []
  const stmts = owner.statements
  const callStart = call.getStart(sf)
  for (const st of stmts) {
    if (st.getStart(sf) > callStart) break
    if (ts.isIfStatement(st) && st.elseStatement === undefined) {
      let hasRet = false
      walk(ts, st.thenStatement, (n) => {
        if (ts.isReturnStatement(n)) hasRet = true
      })
      if (hasRet) {
        const lbl = st.expression.getText(sf).trim() || "guard"
        out.push({ label: lbl, acquires: false, disposes: false, ops: [] })
        out.push({ label: `fallthrough (${lbl})`, acquires: true, disposes, ops: subOps })
        return out
      }
    }
  }
  return [{ label, acquires: true, disposes, ops: subOps }]
}

export type OnPushOp = "mutate-in-place" | "replace-ref"

/** Extract concrete OnPush field write operation sequence from a component method AST. */
export const extractOnPushOps = (hasMutation: boolean, replacesRef: boolean): readonly OnPushOp[] => {
  if (hasMutation && replacesRef) return ["mutate-in-place", "replace-ref"]
  if (replacesRef) return ["replace-ref"]
  return ["mutate-in-place"]
}
