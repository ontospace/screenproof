// lemmascript-exempt(io-adapter): Auto-extracts TimedAutomaton and SseFsmSpec models from timers, retry loops, and AbortController/SSE ASTs.
import type { SseFsmSpec, SseTransition } from "../check/stream/index"
import type { TimedAutomaton, TimingProperty } from "../check/timing/types"

type TsModule = typeof import("typescript")
type TsNode = import("typescript").Node
type TsSourceFile = import("typescript").SourceFile
type TsExpression = import("typescript").Expression

/** Extracted `TimedAutomaton` paired with derived properties and source location. */
export interface ExtractedTimedAutomaton {
  readonly name: string
  readonly file: string
  readonly line: number
  readonly automaton: TimedAutomaton
  readonly properties: readonly TimingProperty[]
}

/** Extracted `SseFsmSpec` paired with source location. */
export interface ExtractedSseFsm {
  readonly name: string
  readonly file: string
  readonly line: number
  readonly spec: SseFsmSpec
}

/** Combined timing and SSE lifecycle extraction output. */
export interface TimingExtractionResult {
  readonly automata: readonly ExtractedTimedAutomaton[]
  readonly sseFsms: readonly ExtractedSseFsm[]
}

/** Input options for AST-based timing and abort lifecycle extraction. */
export interface ExtractTimingOptions {
  readonly filePath: string
  readonly source?: string
  readonly sourceFile?: TsSourceFile
  readonly ts?: TsModule
}

let cachedTs: TsModule | null | undefined

const loadTs = async (override?: TsModule): Promise<TsModule | undefined> => {
  if (override !== undefined) return override
  if (cachedTs !== undefined) return cachedTs ?? undefined
  try {
    const mod = await import("typescript")
    cachedTs = mod
    return mod
  } catch {
    cachedTs = null
    return undefined
  }
}

const lineOf = (sf: TsSourceFile, pos: number): number => sf.getLineAndCharacterOfPosition(pos).line + 1

const unwrapExpr = (ts: TsModule, expr: TsExpression): TsExpression => {
  let cur: TsExpression = expr
  while (ts.isParenthesizedExpression(cur) || ts.isAsExpression(cur) || ts.isSatisfiesExpression(cur) || ts.isNonNullExpression(cur)) {
    cur = cur.expression
  }
  return cur
}

const numericValue = (ts: TsModule, expr: TsExpression, consts: ReadonlyMap<string, number>): number | undefined => {
  const u = unwrapExpr(ts, expr)
  if (ts.isNumericLiteral(u)) {
    const n = Number(u.text)
    return Number.isFinite(n) ? n : undefined
  }
  if (ts.isIdentifier(u)) return consts.get(u.text)
  if (ts.isBinaryExpression(u) && u.operatorToken.kind === ts.SyntaxKind.AsteriskToken) {
    const l = numericValue(ts, u.left, consts)
    const r = numericValue(ts, u.right, consts)
    return l !== undefined && r !== undefined ? l * r : undefined
  }
  return undefined
}

const calleeName = (ts: TsModule, expr: TsExpression): string | undefined => {
  const u = unwrapExpr(ts, expr)
  if (ts.isIdentifier(u)) return u.text
  if (ts.isPropertyAccessExpression(u)) return u.name.text
  return undefined
}

const collectSubtreeSignals = (
  ts: TsModule,
  root: TsNode
): {
  readonly hasClearTimeout: boolean
  readonly hasClearInterval: boolean
  readonly hasAbortCall: boolean
  readonly hasReaderCancel: boolean
  readonly hasEventSourceClose: boolean
  readonly hasEpochGuard: boolean
  readonly hasSignalOption: boolean
  readonly hasReconnectCue: boolean
  readonly hasErrorHandler: boolean
} => {
  let hasClearTimeout = false
  let hasClearInterval = false
  let hasAbortCall = false
  let hasReaderCancel = false
  let hasEventSourceClose = false
  let hasEpochGuard = false
  let hasSignalOption = false
  let hasReconnectCue = false
  let hasErrorHandler = false

  const walk = (node: TsNode): void => {
    if (ts.isCallExpression(node)) {
      const name = calleeName(ts, node.expression)
      if (name === "clearTimeout") hasClearTimeout = true
      else if (name === "clearInterval") hasClearInterval = true
      else if (name === "abort") hasAbortCall = true
      else if (name === "cancel") hasReaderCancel = true
      else if (name === "close") hasEventSourceClose = true
      else if (name === "catch" || name === "onerror") hasErrorHandler = true
    }
    if (ts.isPropertyAssignment(node) && ts.isIdentifier(node.name) && node.name.text === "signal") hasSignalOption = true
    if (ts.isShorthandPropertyAssignment(node) && node.name.text === "signal") hasSignalOption = true
    if (ts.isIdentifier(node)) {
      const t = node.text
      if (t === "epoch" || t === "generation" || t === "requestId" || t === "seq" || t === "aborted") hasEpochGuard = true
      if (/reconnect/i.test(t)) hasReconnectCue = true
      if (t === "onerror" || t === "addEventListener") {
        if (node.parent !== undefined && ts.isPropertyAccessExpression(node.parent) && node.parent.name === node && node.text === "onerror") hasErrorHandler = true
      }
    }
    if (ts.isTryStatement(node) && node.catchClause !== undefined) hasErrorHandler = true
    if (ts.isStringLiteral(node) && node.text === "error") hasErrorHandler = true
    ts.forEachChild(node, walk)
  }
  walk(root)
  return {
    hasClearTimeout,
    hasClearInterval,
    hasAbortCall,
    hasReaderCancel,
    hasEventSourceClose,
    hasEpochGuard,
    hasSignalOption,
    hasReconnectCue,
    hasErrorHandler,
  }
}

const findEnclosingScope = (ts: TsModule, node: TsNode, sf: TsSourceFile): TsNode => {
  let cur: TsNode | undefined = node.parent
  while (cur !== undefined) {
    if (ts.isFunctionDeclaration(cur) || ts.isFunctionExpression(cur) || ts.isArrowFunction(cur) || ts.isMethodDeclaration(cur)) {
      return cur
    }
    cur = cur.parent
  }
  return sf
}

const findMaxReconnectBound = (ts: TsModule, root: TsNode, sf: TsSourceFile, consts: ReadonlyMap<string, number>): number | undefined => {
  for (const [name, val] of consts.entries()) {
    if (/max.*(?:reconnect|retr|attempt)|(?:reconnect|retr|attempt).*max|(?:reconnect|retr).*limit/i.test(name)) {
      return val
    }
  }
  let found: number | undefined
  const walk = (node: TsNode): void => {
    if (found !== undefined) return
    if (ts.isBinaryExpression(node) && (node.operatorToken.kind === ts.SyntaxKind.LessThanToken || node.operatorToken.kind === ts.SyntaxKind.LessThanEqualsToken)) {
      const lhs = node.left.getText(sf)
      if (/reconnect|retr|attempt/i.test(lhs)) {
        const bound = numericValue(ts, node.right, consts)
        if (bound !== undefined) found = bound
      }
    }
    ts.forEachChild(node, walk)
  }
  walk(root)
  return found
}

const hasFetchBodyReader = (ts: TsModule, scope: TsNode): boolean => {
  let found = false
  const walk = (node: TsNode): void => {
    if (found) return
    if (ts.isPropertyAccessExpression(node) && (node.name.text === "getReader" || node.name.text === "body")) found = true
    if (ts.isIdentifier(node) && /reader|eventSource|sse|stream/i.test(node.text)) found = true
    ts.forEachChild(node, walk)
  }
  walk(scope)
  return found
}

const isUseEffectCallback = (ts: TsModule, scope: TsNode): boolean => {
  if (ts.isArrowFunction(scope) || ts.isFunctionExpression(scope)) {
    const p = scope.parent
    if (p !== undefined && ts.isCallExpression(p)) {
      const name = calleeName(ts, p.expression)
      return name === "useEffect" || name === "useLayoutEffect"
    }
  }
  return false
}

/** Extract bounded `TimedAutomaton` models and SSE `SseFsmSpec` abort lifecycles from TS/TSX AST. */
export const extractTiming = async (options: ExtractTimingOptions): Promise<TimingExtractionResult> => {
  const ts = await loadTs(options.ts)
  if (ts === undefined) return { automata: [], sseFsms: [] }
  const sf =
    options.sourceFile ??
    (options.source !== undefined
      ? ts.createSourceFile(options.filePath, options.source, ts.ScriptTarget.Latest, true, options.filePath.endsWith(".tsx") ? ts.ScriptKind.TSX : ts.ScriptKind.TS)
      : undefined)
  if (sf === undefined) return { automata: [], sseFsms: [] }

  const numericConsts = new Map<string, number>()
  const indexConsts = (node: TsNode): void => {
    if (ts.isVariableDeclaration(node) && ts.isIdentifier(node.name) && node.initializer !== undefined) {
      const val = numericValue(ts, node.initializer, numericConsts)
      if (val !== undefined && val >= 0) numericConsts.set(node.name.text, val)
    }
    ts.forEachChild(node, indexConsts)
  }
  indexConsts(sf)

  const automata: ExtractedTimedAutomaton[] = []
  const sseFsms: ExtractedSseFsm[] = []
  const seenSseScopes = new Set<TsNode>()
  let timerCount = 0

  const visit = (node: TsNode): void => {
    if (ts.isCallExpression(node)) {
      const name = calleeName(ts, node.expression)
      if ((name === "setTimeout" || name === "setInterval") && node.arguments.length >= 2) {
        const delayMs = numericValue(ts, node.arguments[1]!, numericConsts)
        if (delayMs !== undefined && delayMs > 0) {
          timerCount += 1
          const scope = findEnclosingScope(ts, node, sf)
          const sig = collectSubtreeSignals(ts, scope)
          const isInterval = name === "setInterval"
          const cleaned = isInterval ? sig.hasClearInterval : sig.hasClearTimeout || sig.hasAbortCall
          const inEffect = isUseEffectCallback(ts, scope)
          // Only report cleanup timer check conservatively when inside an effect or when an explicit clear/abort cue matters.
          const clock = `t${timerCount}`
          const id = `${options.filePath}:${lineOf(sf, node.getStart(sf))}:${name}`
          const automaton: TimedAutomaton = {
            id,
            clocks: [clock],
            initial: "idle",
            locations: [
              { id: "idle" },
              {
                id: "waiting",
                invariants: [{ clock, op: "<=", value: delayMs }],
                activeTimers: [clock],
              },
              { id: "done", tags: ["done"], isTerminal: true },
              {
                id: "cleanup",
                tags: ["cleanup"],
                isCleanup: true,
                isTerminal: true,
                activeTimers: !cleaned && (inEffect || isInterval) ? [clock] : [],
              },
            ],
            transitions: [
              { id: "start", from: "idle", to: "waiting", event: "start", resets: [clock] },
              { id: "fire", from: "waiting", to: "done", event: "fire", guards: [{ clock, op: ">=", value: delayMs }] },
              { id: "unmount", from: "waiting", to: "cleanup", event: "cleanup" },
            ],
          }
          const properties: TimingProperty[] = [
            { kind: "deadline", id: `${id}_deadline`, tag: "waiting", clock, maxValue: delayMs },
            { kind: "timerCleanup", id: `${id}_cleanup`, cleanupTag: "cleanup", timerClocks: [clock] },
          ]
          automata.push({ name: id, file: options.filePath, line: lineOf(sf, node.getStart(sf)), automaton, properties })
        }
      }

      if (name === "fetch") {
        const scope = findEnclosingScope(ts, node, sf)
        if (!seenSseScopes.has(scope) && hasFetchBodyReader(ts, scope)) {
          const second = node.arguments[1]
          const hasArgSignal = second !== undefined && collectSubtreeSignals(ts, second).hasSignalOption
          const sig = collectSubtreeSignals(ts, scope)
          if (sig.hasAbortCall || sig.hasSignalOption || hasArgSignal || sig.hasReaderCancel) {
            seenSseScopes.add(scope)
            const cancelsReader = sig.hasAbortCall || sig.hasReaderCancel
            const clearsTimer = sig.hasClearTimeout || sig.hasClearInterval || !sig.hasReconnectCue
            const maxReconnectAttempts = sig.hasReconnectCue ? (findMaxReconnectBound(ts, scope, sf, numericConsts) ?? 21) : 0
            const transitions: SseTransition[] = [
              { from: "idle", to: "connecting", event: "connect" },
              { from: "connecting", to: "open", event: "open" },
              { from: "open", to: "streaming", event: "chunk", checksEpoch: sig.hasEpochGuard },
              { from: "streaming", to: "streaming", event: "chunk", checksEpoch: sig.hasEpochGuard },
              { from: "connecting", to: "aborted", event: "abort", cancelsReader },
              { from: "open", to: "aborted", event: "abort", cancelsReader },
              { from: "streaming", to: "aborted", event: "abort", cancelsReader },
              ...(sig.hasReconnectCue
                ? ([
                    { from: "streaming", to: "reconnecting", event: "error" },
                    { from: "reconnecting", to: "connecting", event: "reconnect" },
                    { from: "reconnecting", to: "aborted", event: "abort", cancelsReader, clearsTimer },
                  ] satisfies SseTransition[])
                : []),
              ...(sig.hasErrorHandler
                ? ([
                    { from: "connecting", to: "error", event: "error" },
                    { from: "error", to: "closed", event: "close" },
                  ] satisfies SseTransition[])
                : []),
            ]
            const line = lineOf(sf, node.getStart(sf))
            sseFsms.push({
              name: `${options.filePath}:${line}:fetch-sse`,
              file: options.filePath,
              line,
              spec: { initial: "idle", maxReconnectAttempts, transitions },
            })
          }
        }
      }
    }

    if (ts.isNewExpression(node)) {
      const ctor = calleeName(ts, node.expression)
      if (ctor === "EventSource") {
        const scope = findEnclosingScope(ts, node, sf)
        if (!seenSseScopes.has(scope)) {
          seenSseScopes.add(scope)
          const sig = collectSubtreeSignals(ts, scope)
          const cancelsReader = sig.hasEventSourceClose || sig.hasAbortCall
          const clearsTimer = sig.hasClearTimeout || sig.hasClearInterval || !sig.hasReconnectCue
          const maxReconnectAttempts = sig.hasReconnectCue ? (findMaxReconnectBound(ts, scope, sf, numericConsts) ?? 21) : 0
          const transitions: SseTransition[] = [
            { from: "idle", to: "connecting", event: "connect" },
            { from: "connecting", to: "open", event: "open" },
            { from: "open", to: "streaming", event: "chunk", checksEpoch: sig.hasEpochGuard },
            { from: "streaming", to: "streaming", event: "chunk", checksEpoch: sig.hasEpochGuard },
            ...(cancelsReader
              ? ([
                  { from: "connecting", to: "closed", event: "abort", cancelsReader: true },
                  { from: "open", to: "closed", event: "abort", cancelsReader: true },
                  { from: "streaming", to: "closed", event: "abort", cancelsReader: true },
                ] satisfies SseTransition[])
              : []),
            ...(sig.hasReconnectCue
              ? ([
                  { from: "streaming", to: "reconnecting", event: "error" },
                  { from: "reconnecting", to: "connecting", event: "reconnect" },
                  ...(cancelsReader ? ([{ from: "reconnecting", to: "closed", event: "abort", cancelsReader: true, clearsTimer }] satisfies SseTransition[]) : []),
                ] satisfies SseTransition[])
              : []),
            ...(sig.hasErrorHandler
              ? ([
                  { from: "connecting", to: "error", event: "error" },
                  { from: "error", to: "closed", event: "close" },
                ] satisfies SseTransition[])
              : []),
          ]
          const line = lineOf(sf, node.getStart(sf))
          sseFsms.push({
            name: `${options.filePath}:${line}:EventSource`,
            file: options.filePath,
            line,
            spec: { initial: "idle", maxReconnectAttempts, transitions },
          })
        }
      }
    }

    ts.forEachChild(node, visit)
  }

  visit(sf)
  return { automata, sseFsms }
}
