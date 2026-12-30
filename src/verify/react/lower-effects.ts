// lemmascript-exempt(io-adapter): Helper lowering utilities for P11 React effect hooks, async CPS continuations, and deps-intent comments.
import type { AsyncContinuationInfo, EffectHookInfo, EffectResourceInfo, ReactEffectKind, SetterCallInfo } from "./types"

export type TsModule = typeof import("typescript")
export type TsNode = import("typescript").Node
export type TsSourceFile = import("typescript").SourceFile
export type TsCall = import("typescript").CallExpression
export type TsParam = import("typescript").ParameterDeclaration
export type TsFnBody = import("typescript").Block | import("typescript").Expression

export const getLine = (sf: TsSourceFile, node: TsNode): number => sf.getLineAndCharacterOfPosition(node.getStart(sf)).line + 1

export const parseDepsIntent = (source: string, line: number): { readonly ignore: readonly string[]; readonly mountOnly: boolean; readonly ranking?: string } => {
  const lines = source.split(/\r?\n/)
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

export const extractDeltaStep = (argText: string, stateName: string): number | undefined => {
  const esc = stateName.replaceAll(/[.*+?^${}()|[\]\\]/g, "\\$&")
  const inc = new RegExp(`^\\s*${esc}\\s*\\+\\s*(\\d+)\\s*$`).exec(argText)
  if (inc?.[1] !== undefined) return Number(inc[1])
  const dec = new RegExp(`^\\s*${esc}\\s*-\\s*(\\d+)\\s*$`).exec(argText)
  if (dec?.[1] !== undefined) return -Number(dec[1])
  const fnInc = /^\s*\(?([A-Za-z_]\w*)\)?\s*=>\s*\1\s*\+\s*(\d+)\s*$/.exec(argText)
  if (fnInc?.[2] !== undefined) return Number(fnInc[2])
  const fnDec = /^\s*\(?([A-Za-z_]\w*)\)?\s*=>\s*\1\s*-\s*(\d+)\s*$/.exec(argText)
  if (fnDec?.[2] !== undefined) return -Number(fnDec[2])
  return undefined
}

export const collectIdentifiers = (ts: TsModule, node: TsNode, target: Set<string>): void => {
  const visit = (n: TsNode): void => {
    if (ts.isIdentifier(n)) {
      const parent = n.parent
      if (parent && ts.isPropertyAccessExpression(parent) && parent.name === n) return
      if (parent && ts.isPropertyAssignment(parent) && parent.name === n) return
      target.add(n.text)
      return
    }
    ts.forEachChild(n, visit)
  }
  visit(node)
}

const extractEnclosingGuard = (
  ts: TsModule,
  sf: TsSourceFile,
  node: TsNode,
  boundary: TsNode
): { readonly guarded: boolean; readonly varName?: string; readonly cond?: string } => {
  let cur: TsNode | undefined = node.parent
  while (cur !== undefined && cur !== boundary) {
    if (ts.isIfStatement(cur)) {
      const text = cur.expression.getText(sf)
      const m = /\b(cancelled|canceled|aborted|active|mounted|isMounted|disposed|signal\.aborted)\b/.exec(text)
      if (m !== null) return { guarded: true, varName: m[1], cond: text }
      return { guarded: false, cond: text }
    }
    cur = cur.parent
  }
  return { guarded: false }
}

export const lowerEffectBody = (
  ts: TsModule,
  sf: TsSourceFile,
  source: string,
  call: TsCall,
  index: number,
  hookName: "useEffect" | "useLayoutEffect",
  setterToState: ReadonlyMap<string, string>,
  reactiveVars: ReadonlySet<string>,
  effectsUsed: Set<ReactEffectKind>
): EffectHookInfo => {
  const line = getLine(sf, call)
  const cb = call.arguments[0]
  const depsArg = call.arguments[1]
  const hasDeps = depsArg !== undefined && ts.isArrayLiteralExpression(depsArg)
  const deps = hasDeps ? depsArg.elements.map((el) => el.getText(sf).trim()) : []
  const intent = parseDepsIntent(source, line)
  const reads = new Set<string>()
  const writes: SetterCallInfo[] = []
  const resources: EffectResourceInfo[] = []
  const asyncPoints: AsyncContinuationInfo[] = []
  let hasCleanupReturn = false
  let hasCancelFlagSetInCleanup = false
  let hasAbortInCleanup = false
  const cleanupTextParts: string[] = []
  const hasLocalCancelFlag = cb !== undefined && /\b(cancelled|canceled|active|mounted|isMounted|disposed)\b/.test(cb.getText(sf))

  if (cb !== undefined && (ts.isArrowFunction(cb) || ts.isFunctionExpression(cb))) {
    const bodyText = cb.body.getText(sf)
    if (ts.isBlock(cb.body)) {
      for (const stmt of cb.body.statements) {
        if (ts.isReturnStatement(stmt) && stmt.expression !== undefined) {
          hasCleanupReturn = true
          const cText = stmt.expression.getText(sf)
          cleanupTextParts.push(cText)
          if (/\b(cancelled|canceled|disposed)\s*=\s*true|\b(active|mounted|isMounted)\s*=\s*false/.test(cText)) {
            hasCancelFlagSetInCleanup = true
          }
          if (/\.abort\s*\(/.test(cText)) hasAbortInCleanup = true
        }
      }
    }
    const cleanupText = cleanupTextParts.join("\n")
    const usedIds = new Set<string>()
    collectIdentifiers(ts, cb.body, usedIds)
    for (const id of usedIds) {
      if (reactiveVars.has(id)) reads.add(id)
    }

    const asyncNodes: { readonly id: string; readonly kind: "await" | "then"; readonly line: number; readonly node: TsNode }[] = []
    const visit = (n: TsNode): void => {
      if (ts.isCallExpression(n)) {
        const callee = n.expression.getText(sf)
        const callLine = getLine(sf, n)
        if (/^(addEventListener|subscribe|on)$/.test(callee.split(".").pop() ?? "") && !callee.endsWith("removeEventListener")) {
          effectsUsed.add("subscriptions")
          const matched = /(removeEventListener|unsubscribe|off|unsub)/.test(cleanupText)
          resources.push({ kind: "subscriptions", acquireApi: callee, line: callLine, hasMatchingCleanup: matched, detail: `${callee} at line ${callLine}` })
        }
        if (/^(setTimeout|setInterval)$/.test(callee)) {
          effectsUsed.add("timers")
          const clearName = callee === "setTimeout" ? "clearTimeout" : "clearInterval"
          resources.push({ kind: "timers", acquireApi: callee, line: callLine, hasMatchingCleanup: cleanupText.includes(clearName), detail: `${callee} at line ${callLine}` })
        }
        if (callee === "fetch") {
          effectsUsed.add("inFlightFetches")
          const matched = hasAbortInCleanup || (hasLocalCancelFlag && hasCancelFlagSetInCleanup)
          resources.push({ kind: "inFlightFetches", acquireApi: "fetch", line: callLine, hasMatchingCleanup: matched, detail: `fetch at line ${callLine}` })
        }
        if (ts.isPropertyAccessExpression(n.expression) && n.expression.name.text === "then" && n.arguments[0] !== undefined) {
          asyncNodes.push({ id: `then@${callLine}`, kind: "then", line: callLine, node: n.arguments[0] })
        }
        const stateName = setterToState.get(callee)
        if (stateName !== undefined) {
          effectsUsed.add("reactState")
          const arg0 = n.arguments[0]
          const argText = arg0 !== undefined ? arg0.getText(sf) : ""
          const isFunctional = arg0 !== undefined && (ts.isArrowFunction(arg0) || ts.isFunctionExpression(arg0))
          const guard = extractEnclosingGuard(ts, sf, n, cb.body)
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
            guardedByCancel: guard.guarded && (hasCancelFlagSetInCleanup || hasAbortInCleanup),
            ...(guard.varName !== undefined ? { guardVar: guard.varName } : {}),
            ...(guard.cond !== undefined ? { guardCondition: guard.cond } : {}),
            insideEffectIndex: index,
          })
        }
      }
      if (ts.isAwaitExpression(n)) {
        const awaitLine = getLine(sf, n)
        const enclosing = n.parent && ts.isExpressionStatement(n.parent) && n.parent.parent && ts.isBlock(n.parent.parent) ? n.parent.parent : cb.body
        asyncNodes.push({ id: `await@${awaitLine}`, kind: "await", line: awaitLine, node: enclosing })
      }
      ts.forEachChild(n, visit)
    }
    visit(cb.body)

    for (const ap of asyncNodes) {
      const pointSetters: SetterCallInfo[] = []
      const scanAfter = (n: TsNode): void => {
        if (ts.isCallExpression(n) && ts.isIdentifier(n.expression)) {
          const stateName = setterToState.get(n.expression.text)
          if (stateName !== undefined && getLine(sf, n) >= ap.line) {
            const guard = extractEnclosingGuard(ts, sf, n, ap.node)
            pointSetters.push({
              setter: n.expression.text,
              stateName,
              line: getLine(sf, n),
              isFunctional: n.arguments[0] !== undefined && ts.isArrowFunction(n.arguments[0]),
              argText: n.arguments[0]?.getText(sf) ?? "",
              readsStateDirectly: false,
              blockKey: ap.id,
              guardedByCancel: guard.guarded && (hasCancelFlagSetInCleanup || hasAbortInCleanup),
              ...(guard.varName !== undefined ? { guardVar: guard.varName } : {}),
              insideEffectIndex: index,
            })
          }
        }
        ts.forEachChild(n, scanAfter)
      }
      scanAfter(ap.node)
      if (pointSetters.length > 0) {
        asyncPoints.push({
          id: ap.id,
          kind: ap.kind,
          line: ap.line,
          setterCalls: pointSetters,
          guardedByCancel: pointSetters.every((s) => s.guardedByCancel),
          effectIndex: index,
        })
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
    hasCleanupReturn,
    hasCancelFlagSetInCleanup,
    hasAbortInCleanup,
    ...(intent.ranking !== undefined ? { rankingAnnotation: intent.ranking } : {}),
  }
}
