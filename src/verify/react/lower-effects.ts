// lemmascript-exempt(io-adapter): Helper lowering utilities for P11 React effect hooks, async CPS continuations, and deps-intent comments.
import {
  collectCleanupInfo,
  collectPostAwaitSetters,
  extractEffectWriteGuard,
  extractEnclosingGuard,
  getLine,
  isCancelCleanupSatisfied,
  isInsideNonLoopEffectCallback,
  type TsFnBody,
  type TsModule,
  type TsNode,
  type TsSourceFile,
} from "./effect-guards"
import { getCalleeText } from "./lower-helpers"
import type { AsyncContinuationInfo, EffectHookInfo, EffectResourceInfo, ReactEffectKind, SetterCallInfo } from "./types"

export { getLine, type TsFnBody, type TsModule, type TsNode, type TsSourceFile }
export type TsCall = import("typescript").CallExpression
export type TsParam = import("typescript").ParameterDeclaration

const isRefPropSeg = (parts: readonly string[], i: number): boolean => parts[i] === "current" && /ref$/i.test(parts[i - 1]!)

/** Return true if a dotted identifier accesses a `useRef` slot or a `*Ref.current` path. */
export const isRefAccess = (id: string, refVars: ReadonlySet<string>): boolean => {
  const parts = id.split(".")
  return refVars.has(parts[0]!) || parts.some((_, i) => i > 0 && isRefPropSeg(parts, i))
}

export const parseDepsIntent = (
  sourceOrLines: string | readonly string[],
  line: number
): { readonly ignore: readonly string[]; readonly mountOnly: boolean; readonly ranking?: string } => {
  const lines = typeof sourceOrLines === "string" ? sourceOrLines.split(/\r?\n/) : sourceOrLines
  const ignore: string[] = []
  let mountOnly = false
  let ranking: string | undefined
  for (let i = Math.max(0, line - 3); i < Math.min(lines.length, line); i += 1) {
    const text = lines[i] ?? ""
    const intent = /\/\/@\s*screenproof\s+deps-intent\s*\(([^)]*)\)/.exec(text)
    if (intent?.[1] !== undefined) {
      const body = intent[1]
      if (/\bmount-only\b/.test(body)) mountOnly = true
      const ign = /ignore\s*:\s*([^;)]+)/.exec(body)
      if (ign?.[1] !== undefined) {
        for (const item of ign[1].split(",")) {
          const trimmed = item.trim()
          if (trimmed.length > 0) ignore.push(trimmed)
        }
      }
    }
    const dec = /\/\/@\s*screenproof\s+decreases\s*\(([^)]*)\)/.exec(text)
    if (dec?.[1] !== undefined) ranking = dec[1].trim()
  }
  return { ignore, mountOnly, ...(ranking !== undefined ? { ranking } : {}) }
}

const matchSignedNum = (re: RegExp, text: string, sign: 1 | -1, grp: number): number | undefined => {
  const m = re.exec(text)
  return m?.[grp] !== undefined ? sign * Number(m[grp]) : undefined
}

export const extractDeltaStep = (argText: string, stateName: string): number | undefined => {
  const esc = stateName.replaceAll(/[.*+?^${}()|[\]\\]/g, "\\$&")
  return (
    matchSignedNum(new RegExp(`^\\s*${esc}\\s*\\+\\s*(\\d+)\\s*$`), argText, 1, 1) ??
    matchSignedNum(new RegExp(`^\\s*${esc}\\s*-\\s*(\\d+)\\s*$`), argText, -1, 1) ??
    matchSignedNum(/^\s*\(?([A-Za-z_]\w*)\)?\s*=>\s*\1\s*\+\s*(\d+)\s*$/, argText, 1, 2) ??
    matchSignedNum(/^\s*\(?([A-Za-z_]\w*)\)?\s*=>\s*\1\s*-\s*(\d+)\s*$/, argText, -1, 2)
  )
}

export const collectPatternNames = (ts: TsModule, name: import("typescript").BindingName, out: Set<string>): void => {
  if (ts.isIdentifier(name)) out.add(name.text)
  else if (ts.isObjectBindingPattern(name)) {
    for (const el of name.elements) collectPatternNames(ts, el.name, out)
  } else if (ts.isArrayBindingPattern(name)) {
    for (const el of name.elements) {
      if (ts.isBindingElement(el)) collectPatternNames(ts, el.name, out)
    }
  }
}

export const collectIdentifiers = (ts: TsModule, node: TsNode, target: Set<string>, initialScope?: ReadonlySet<string>): void => {
  const visit = (n: TsNode, scope: ReadonlySet<string>): void => {
    if (ts.isArrowFunction(n) || ts.isFunctionExpression(n) || ts.isFunctionDeclaration(n)) {
      const next = new Set(scope)
      if (ts.isFunctionDeclaration(n) && n.name !== undefined) next.add(n.name.text)
      for (const p of n.parameters) collectPatternNames(ts, p.name, next)
      if (n.body !== undefined) visit(n.body, next)
      return
    }
    if (ts.isBlock(n)) {
      let next: Set<string> | undefined
      for (const stmt of n.statements) {
        if (ts.isVariableStatement(stmt)) {
          next ??= new Set(scope)
          for (const d of stmt.declarationList.declarations) {
            if (d.initializer !== undefined) visit(d.initializer, next)
            collectPatternNames(ts, d.name, next)
          }
        } else visit(stmt, next ?? scope)
      }
      return
    }
    if (ts.isPropertyAccessExpression(n)) {
      const parts: string[] = [n.name.text]
      let cur: TsNode = n.expression
      while (ts.isPropertyAccessExpression(cur)) {
        parts.push(cur.name.text)
        cur = cur.expression
      }
      if (ts.isIdentifier(cur)) {
        if (!scope.has(cur.text)) target.add(`${cur.text}.${parts.reverse().join(".")}`)
        return
      }
      visit(n.expression, scope)
      return
    }
    if (ts.isIdentifier(n)) {
      const parent = n.parent
      if (parent && ts.isPropertyAccessExpression(parent) && parent.name === n) return
      if (parent && ts.isPropertyAssignment(parent) && parent.name === n) return
      if (parent && ts.isBindingElement(parent) && parent.name === n) return
      if (parent && ts.isVariableDeclaration(parent) && parent.name === n) return
      if (!scope.has(n.text)) target.add(n.text)
      return
    }
    ts.forEachChild(n, (ch) => visit(ch, scope))
  }
  visit(node, new Set(initialScope))
}

export const lowerEffectBody = (
  ts: TsModule,
  sf: TsSourceFile,
  sourceLines: string | readonly string[],
  call: TsCall,
  index: number,
  hookName: "useEffect" | "useLayoutEffect",
  setterToState: ReadonlyMap<string, string>,
  reactiveVars: ReadonlySet<string>,
  effectsUsed: Set<ReactEffectKind>,
  refVars: ReadonlySet<string> = new Set()
): EffectHookInfo => {
  const line = getLine(sf, call)
  const cb = call.arguments[0]
  const depsArg = call.arguments[1]
  const hasDeps = depsArg !== undefined && ts.isArrayLiteralExpression(depsArg)
  const deps = hasDeps ? depsArg.elements.map((el) => el.getText(sf).trim()) : []
  const intent = parseDepsIntent(sourceLines, line)
  const reads = new Set<string>()
  const writes: SetterCallInfo[] = []
  const resources: EffectResourceInfo[] = []
  const asyncPoints: AsyncContinuationInfo[] = []
  let cleanup = {
    hasCleanupReturn: false,
    hasCancelFlagSet: false,
    hasAbort: false,
    subReleases: 0,
    timeoutReleases: 0,
    intervalReleases: 0,
    tornDownReceivers: new Set<string>() as ReadonlySet<string>,
    clearedTimeoutVars: new Set<string>() as ReadonlySet<string>,
    clearedIntervalVars: new Set<string>() as ReadonlySet<string>,
  }

  if (cb !== undefined && (ts.isArrowFunction(cb) || ts.isFunctionExpression(cb))) {
    const bodyText = cb.body.getText(sf)
    const hasLocalCancelFlag = /\b(cancelled|canceled|active|mounted|isMounted|disposed|alive|isAlive|live|isLive|closed|isClosed|stopped|isStopped)\b/.test(bodyText)
    cleanup = collectCleanupInfo(ts, sf, cb.body)
    const usedIds = new Set<string>()
    collectIdentifiers(ts, cb.body, usedIds)
    for (const id of usedIds) {
      if (isRefAccess(id, refVars)) continue
      const root = id.split(".")[0]!
      if (reactiveVars.has(id) || reactiveVars.has(root)) reads.add(id)
    }

    let subSeen = 0
    let timeoutSeen = 0
    let intervalSeen = 0
    const awaitNodes: { readonly id: string; readonly line: number; readonly node: TsNode }[] = []
    const thenNodes: { readonly id: string; readonly line: number; readonly node: TsNode }[] = []

    const visit = (n: TsNode): void => {
      if (ts.isCallExpression(n)) {
        const callee = getCalleeText(ts, sf, n.expression)
        const dotIdx = callee.lastIndexOf(".")
        const tail = dotIdx >= 0 ? callee.slice(dotIdx + 1) : callee
        const callLine = getLine(sf, n)
        if (/^(addEventListener|addListener|subscribe|on)$/.test(tail) && !callee.endsWith("removeEventListener")) {
          effectsUsed.add("subscriptions")
          const usesAbortSignal = n.arguments.length >= 3 && /\bsignal\b/.test(n.arguments[2]!.getText(sf))
          const receiver = ts.isPropertyAccessExpression(n.expression) ? n.expression.expression.getText(sf).trim().replaceAll("?.", ".") : undefined
          const tornDown = receiver !== undefined && cleanup.tornDownReceivers.has(receiver)
          const matched = tornDown || (usesAbortSignal && cleanup.hasAbort) || (subSeen += 1) <= cleanup.subReleases
          resources.push({ kind: "subscriptions", acquireApi: callee, line: callLine, hasMatchingCleanup: matched, detail: `${callee} at line ${callLine}` })
        }
        if (callee === "setTimeout" || callee === "setInterval") {
          effectsUsed.add("timers")
          const p = n.parent
          const assignedVar =
            p !== undefined && ts.isBinaryExpression(p) && p.operatorToken.kind === ts.SyntaxKind.EqualsToken && ts.isIdentifier(p.left)
              ? p.left.text
              : p !== undefined && ts.isVariableDeclaration(p) && ts.isIdentifier(p.name)
                ? p.name.text
                : undefined
          const clearedByVar = assignedVar !== undefined && (callee === "setTimeout" ? cleanup.clearedTimeoutVars.has(assignedVar) : cleanup.clearedIntervalVars.has(assignedVar))
          const matched = clearedByVar || (callee === "setTimeout" ? (timeoutSeen += 1) <= cleanup.timeoutReleases : (intervalSeen += 1) <= cleanup.intervalReleases)
          resources.push({ kind: "timers", acquireApi: callee, line: callLine, hasMatchingCleanup: matched, detail: `${callee} at line ${callLine}` })
        }
        if (callee === "fetch") {
          effectsUsed.add("inFlightFetches")
          const matched = cleanup.hasAbort || (hasLocalCancelFlag && cleanup.hasCancelFlagSet)
          resources.push({ kind: "inFlightFetches", acquireApi: "fetch", line: callLine, hasMatchingCleanup: matched, detail: `fetch at line ${callLine}` })
        }
        if (ts.isPropertyAccessExpression(n.expression) && n.expression.name.text === "then" && n.arguments[0] !== undefined) {
          thenNodes.push({ id: `then@${callLine}`, line: callLine, node: n.arguments[0] })
        }
        const stateName = setterToState.get(callee)
        if (stateName !== undefined) {
          effectsUsed.add("reactState")
          if (!isInsideNonLoopEffectCallback(ts, sf, n, cb.body)) {
            const arg0 = n.arguments[0]
            const argText = arg0 !== undefined ? arg0.getText(sf) : ""
            const isFunctional = arg0 !== undefined && (ts.isArrowFunction(arg0) || ts.isFunctionExpression(arg0))
            const guard = extractEnclosingGuard(ts, sf, n, cb.body)
            const writeGuardCond = guard.cond ?? extractEffectWriteGuard(ts, sf, n, cb.body)
            const deltaStep = extractDeltaStep(argText, stateName)
            writes.push({
              setter: callee,
              stateName,
              line: callLine,
              isFunctional,
              argText,
              readsStateDirectly: !isFunctional && new RegExp(`\\b${stateName}\\b`).test(argText),
              blockKey: `effect-${index}`,
              ...(deltaStep !== undefined ? { deltaStep } : {}),
              guardedByCancel: guard.guarded && isCancelCleanupSatisfied(guard.varName, cleanup.hasCancelFlagSet, cleanup.hasAbort),
              ...(guard.varName !== undefined ? { guardVar: guard.varName } : {}),
              ...(writeGuardCond !== undefined ? { guardCondition: writeGuardCond } : {}),
              insideEffectIndex: index,
            })
          }
        }
      }
      if (ts.isAwaitExpression(n)) {
        const awaitLine = getLine(sf, n)
        awaitNodes.push({ id: `await@${awaitLine}`, line: awaitLine, node: n })
      }
      ts.forEachChild(n, visit)
    }
    visit(cb.body)

    for (const ap of thenNodes) {
      const pointSetters: SetterCallInfo[] = []
      const scanThen = (n: TsNode): void => {
        if (ts.isCallExpression(n) && ts.isIdentifier(n.expression)) {
          const stateName = setterToState.get(n.expression.text)
          if (stateName !== undefined) {
            const guard = extractEnclosingGuard(ts, sf, n, ap.node)
            pointSetters.push({
              setter: n.expression.text,
              stateName,
              line: getLine(sf, n),
              isFunctional: n.arguments[0] !== undefined && (ts.isArrowFunction(n.arguments[0]) || ts.isFunctionExpression(n.arguments[0])),
              argText: n.arguments[0]?.getText(sf) ?? "",
              readsStateDirectly: false,
              blockKey: ap.id,
              guardedByCancel: guard.guarded && isCancelCleanupSatisfied(guard.varName, cleanup.hasCancelFlagSet, cleanup.hasAbort),
              ...(guard.varName !== undefined ? { guardVar: guard.varName } : {}),
              insideEffectIndex: index,
              inLoopOrAsync: true,
            })
          }
        }
        ts.forEachChild(n, scanThen)
      }
      scanThen(ap.node)
      if (pointSetters.length > 0) {
        asyncPoints.push({ id: ap.id, kind: "then", line: ap.line, setterCalls: pointSetters, guardedByCancel: pointSetters.every((s) => s.guardedByCancel), effectIndex: index })
      }
    }

    for (const ap of awaitNodes) {
      const pointSetters = collectPostAwaitSetters(ts, sf, ap.node, cb.body, setterToState, index, ap.id, cleanup.hasCancelFlagSet, cleanup.hasAbort)
      if (pointSetters.length > 0) {
        asyncPoints.push({ id: ap.id, kind: "await", line: ap.line, setterCalls: pointSetters, guardedByCancel: pointSetters.every((s) => s.guardedByCancel), effectIndex: index })
      }
    }
    if (bodyText.includes("AbortController")) effectsUsed.add("inFlightFetches")
  }

  const allStateNames = new Set(setterToState.values())
  return {
    index,
    hookName,
    line,
    hasDeps,
    deps,
    depsIntentIgnore: intent.ignore,
    depsIntentMountOnly: intent.mountOnly,
    capturedReactiveVars: [...reads].filter((v) => !setterToState.has(v)),
    readsState: [...reads].filter((v) => allStateNames.has(v)),
    writesState: writes,
    resources,
    asyncContinuations: asyncPoints,
    hasCleanupReturn: cleanup.hasCleanupReturn,
    hasCancelFlagSetInCleanup: cleanup.hasCancelFlagSet,
    hasAbortInCleanup: cleanup.hasAbort,
    ...(intent.ranking !== undefined ? { rankingAnnotation: intent.ranking } : {}),
  }
}
