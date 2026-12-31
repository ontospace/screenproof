// lemmascript-exempt(io-adapter): Auto-extracts EffectUiSpec models and Effect UI hazards from files importing effect/effect/*/@effect/*.
import type {
  EffectCommandConcurrency,
  EffectCommandSpec,
  EffectQuerySpec,
  EffectRetrySpec,
  EffectSchemaSpec,
  EffectStreamSpec,
  EffectSubscriptionSpec,
  EffectUiSpec,
} from "../effect/ui-types"

type TsModule = typeof import("typescript")
type TsNode = import("typescript").Node
type TsSourceFile = import("typescript").SourceFile
type TsExpression = import("typescript").Expression

/** Structural Effect UI hazard detected directly during AST extraction. */
export interface EffectHazard {
  readonly code: "missing-layer-dependency" | "unguarded-stream"
  readonly severity: "error" | "warning"
  readonly file: string
  readonly line: number
  readonly name: string
  readonly message: string
}

/** Combined extraction output for one Effect TS/TSX file. */
export interface ExtractedEffectUi {
  readonly file: string
  readonly importsEffect: boolean
  readonly spec: EffectUiSpec
  readonly hazards: readonly EffectHazard[]
}

/** Input options for AST-based Effect UI extraction. */
export interface ExtractEffectUiOptions {
  readonly filePath: string
  readonly source?: string
  readonly sourceFile?: TsSourceFile
  readonly ts?: TsModule
}

const EFFECT_IMPORT_RE = /^(?:effect(?:\/|$)|@effect\/)/
const UNGUARDED_STREAM_CTORS = new Set(["async", "asyncScoped", "fromEventListener", "fromReadableStream", "fromPubSub"])
const VALID_CONCURRENCY = new Set<EffectCommandConcurrency>(["queue", "drop", "exhaust", "switch"])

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

const callPath = (ts: TsModule, expr: TsExpression): string | undefined => {
  const u = unwrapExpr(ts, expr)
  if (ts.isIdentifier(u)) return u.text
  if (ts.isPropertyAccessExpression(u)) {
    const left = callPath(ts, u.expression)
    return left !== undefined ? `${left}.${u.name.text}` : u.name.text
  }
  return undefined
}

const getObjProp = (ts: TsModule, obj: import("typescript").ObjectLiteralExpression, key: string): TsExpression | undefined => {
  for (const prop of obj.properties) {
    if (ts.isPropertyAssignment(prop) && (ts.isIdentifier(prop.name) || ts.isStringLiteral(prop.name)) && prop.name.text === key) {
      return prop.initializer
    }
  }
  return undefined
}

const parseDurationMs = (raw: string): number | undefined => {
  const m = /^(\d+(?:\.\d+)?)\s*(ms|millis|milliseconds?|s|sec|seconds?)$/i.exec(raw.trim())
  if (m === null || m[1] === undefined || m[2] === undefined) return undefined
  const n = Number.parseFloat(m[1])
  if (!Number.isFinite(n)) return undefined
  return m[2].toLowerCase().startsWith("s") ? n * 1000 : n
}

const hasEffectImport = (ts: TsModule, sf: TsSourceFile): boolean => {
  for (const stmt of sf.statements) {
    if (ts.isImportDeclaration(stmt) && ts.isStringLiteral(stmt.moduleSpecifier) && EFFECT_IMPORT_RE.test(stmt.moduleSpecifier.text)) {
      return true
    }
  }
  return false
}

const extractTagString = (ts: TsModule, expr: TsExpression | undefined): string | undefined => {
  if (expr === undefined) return undefined
  const u = unwrapExpr(ts, expr)
  if (ts.isStringLiteral(u) || ts.isNoSubstitutionTemplateLiteral(u)) return u.text
  return undefined
}

const hasStreamGuardInChain = (node: TsNode, fileText: string): boolean => {
  let cur: TsNode | undefined = node.parent
  let depth = 0
  while (cur !== undefined && depth < 6) {
    const text = cur.getText()
    if (/\b(?:ensuring|addFinalizer|acquireRelease|acquireUseRelease|interruptWhen|AbortSignal|signal|abort)\b/.test(text)) {
      return true
    }
    cur = cur.parent
    depth += 1
  }
  return /Effect\.addFinalizer|Stream\.acquireRelease|Stream\.finalizer/.test(fileText)
}

/** Extract `EffectUiSpec` and Effect UI hazards from a TS/TSX file importing `effect`. */
export const extractEffectUi = async (options: ExtractEffectUiOptions): Promise<ExtractedEffectUi> => {
  const empty: ExtractedEffectUi = { file: options.filePath, importsEffect: false, spec: { name: options.filePath }, hazards: [] }
  const ts = await loadTs(options.ts)
  if (ts === undefined) return empty
  const sf =
    options.sourceFile ??
    (options.source !== undefined
      ? ts.createSourceFile(options.filePath, options.source, ts.ScriptTarget.Latest, true, options.filePath.endsWith(".tsx") ? ts.ScriptKind.TSX : ts.ScriptKind.TS)
      : undefined)
  if (sf === undefined || !hasEffectImport(ts, sf)) return empty

  const fileText = sf.getFullText()
  const queries: EffectQuerySpec[] = []
  const streams: EffectStreamSpec[] = []
  const commands: EffectCommandSpec[] = []
  const subscriptions: EffectSubscriptionSpec[] = []
  const retries: EffectRetrySpec[] = []
  const taggedErrors: string[] = []
  const handledErrorTags = new Set<string>()
  const providedServices = new Set<string>()
  const requiredServices = new Map<string, number>()
  const hazards: EffectHazard[] = []
  let hasRunBoundary = false
  const hasTestClock = /\bTestClock\b/.test(fileText)

  const visit = (node: TsNode): void => {
    // Track Schema.TaggedError("MyError") and curried Schema.TaggedError<T>()("MyError", ...) class declarations
    if (ts.isClassDeclaration(node) && node.heritageClauses !== undefined) {
      for (const hc of node.heritageClauses) {
        for (const t of hc.types) {
          const expr = unwrapExpr(ts, t.expression)
          if (ts.isCallExpression(expr)) {
            const inner = unwrapExpr(ts, expr.expression)
            const baseExpr = ts.isCallExpression(inner) ? unwrapExpr(ts, inner.expression) : inner
            const p = callPath(ts, baseExpr)
            if (p !== undefined && (p === "Schema.TaggedError" || p === "TaggedError" || p === "Data.TaggedError")) {
              const tag = extractTagString(ts, expr.arguments[0]) ?? node.name?.text
              if (tag !== undefined) taggedErrors.push(tag)
            }
          }
        }
      }
    }

    // Track `yield* ServiceName` requirements
    if (ts.isYieldExpression(node) && node.asteriskToken !== undefined && node.expression !== undefined) {
      const expr = unwrapExpr(ts, node.expression)
      if (ts.isIdentifier(expr) && /^[A-Z][A-Za-z0-9_]*$/.test(expr.text)) {
        requiredServices.set(expr.text, lineOf(sf, expr.getStart(sf)))
      }
    }

    if (ts.isCallExpression(node)) {
      const path = callPath(ts, node.expression) ?? ""
      const line = lineOf(sf, node.getStart(sf))

      if (path === "Effect.catchTag" || path === "catchTag" || path === "Match.tag") {
        const tag = extractTagString(ts, node.arguments[0])
        if (tag !== undefined) handledErrorTags.add(tag)
      } else if (path === "Effect.catchTags" || path === "catchTags") {
        const arg = node.arguments[0] !== undefined ? unwrapExpr(ts, node.arguments[0]) : undefined
        if (arg !== undefined && ts.isObjectLiteralExpression(arg)) {
          for (const prop of arg.properties) {
            if (ts.isPropertyAssignment(prop) || ts.isMethodDeclaration(prop)) {
              if (ts.isIdentifier(prop.name) || ts.isStringLiteral(prop.name)) handledErrorTags.add(prop.name.text)
            }
          }
        }
      }

      if (path === "Effect.runPromise" || path === "Effect.runSync" || path === "Effect.runFork" || path === "ManagedRuntime.make") {
        hasRunBoundary = true
      }

      if (path === "Layer.succeed" || path === "Layer.effect" || path === "Layer.scoped" || path === "Layer.sync" || path === "Effect.provideService") {
        const svc = node.arguments[0] !== undefined ? unwrapExpr(ts, node.arguments[0]) : undefined
        if (svc !== undefined && ts.isIdentifier(svc)) providedServices.add(svc.text)
      }
      if (path === "Effect.provide") {
        const arg = node.arguments[0] !== undefined ? unwrapExpr(ts, node.arguments[0]) : undefined
        if (arg !== undefined && ts.isIdentifier(arg)) providedServices.add(arg.text)
      }

      if (path === "Query.Service" || path === "Query.InfiniteService" || path === "Query.make") {
        const isInfinite = path === "Query.InfiniteService"
        const arg = node.arguments[0] !== undefined ? unwrapExpr(ts, node.arguments[0]) : undefined
        const obj = arg !== undefined && ts.isObjectLiteralExpression(arg) ? arg : undefined
        const id = (obj !== undefined ? extractTagString(ts, getObjProp(ts, obj, "id")) : undefined) ?? `query:${line}`
        queries.push({
          id,
          kind: isInfinite ? "infinite" : "query",
          cacheKey: (params) => [id, JSON.stringify(params)],
          ...(isInfinite
            ? {
                resetsPageOnKeyChange: /resetPage|resetOnKey|page:\s*0|page:\s*1/i.test(node.getText()),
                dedupesPages: /dedupe|Set\(|uniq/i.test(node.getText()),
              }
            : {}),
        })
      }

      if (path === "Query.StreamService") {
        const arg = node.arguments[0] !== undefined ? unwrapExpr(ts, node.arguments[0]) : undefined
        const obj = arg !== undefined && ts.isObjectLiteralExpression(arg) ? arg : undefined
        const id = (obj !== undefined ? extractTagString(ts, getObjProp(ts, obj, "id")) : undefined) ?? `stream:${line}`
        const text = node.getText()
        streams.push({
          id,
          handlesDisconnectPause: /pause|disconnect/i.test(text),
          handlesReconnect: /reconnect|retry/i.test(text),
          handlesRevocationTerminal: /revok/i.test(text),
        })
      }

      if (path.startsWith("Stream.")) {
        const method = path.slice("Stream.".length)
        if (UNGUARDED_STREAM_CTORS.has(method) && !hasStreamGuardInChain(node, fileText)) {
          hazards.push({
            code: "unguarded-stream",
            severity: "warning",
            file: options.filePath,
            line,
            name: path,
            message: `${path} has no apparent AbortSignal, ensuring, or acquireRelease finalizer for teardown.`,
          })
        }
      }

      if (path === "Command.Service" || path === "Command.make") {
        const arg = node.arguments[0] !== undefined ? unwrapExpr(ts, node.arguments[0]) : undefined
        const obj = arg !== undefined && ts.isObjectLiteralExpression(arg) ? arg : undefined
        const id = (obj !== undefined ? extractTagString(ts, getObjProp(ts, obj, "id")) : undefined) ?? `command:${line}`
        const concRaw = obj !== undefined ? extractTagString(ts, getObjProp(ts, obj, "concurrency")) : undefined
        const concurrency: EffectCommandConcurrency =
          concRaw !== undefined && VALID_CONCURRENCY.has(concRaw as EffectCommandConcurrency) ? (concRaw as EffectCommandConcurrency) : "queue"
        const text = node.getText()
        commands.push({
          id,
          concurrency,
          ...(concurrency === "switch" ? { cancelsInFlight: /cancel|abort|interrupt/i.test(text) } : {}),
        })
      }

      if (path === "Subscription.make") {
        const text = node.getText()
        subscriptions.push({
          id: `subscription:${line}`,
          acquiresResource: /addEventListener|subscribe|open|connect|new WebSocket|new EventSource/i.test(text),
          hasCleanup: /removeEventListener|unsubscribe|close|abort|return\s*\(\s*\)\s*=>|addFinalizer/i.test(text),
        })
      }

      if (path === "Schedule.exponential") {
        const first = node.arguments[0] !== undefined ? extractTagString(ts, node.arguments[0]) : undefined
        const baseDelayMs = first !== undefined ? (parseDurationMs(first) ?? 100) : 100
        retries.push({
          id: `retry:${line}`,
          maxRetries: 3,
          baseDelayMs,
          usesTestClock: hasTestClock,
        })
      }
    }

    ts.forEachChild(node, visit)
  }

  visit(sf)

  // Only flag missing-layer-dependency when this file has a run boundary (Effect.runPromise / runSync / ManagedRuntime.make).
  if (hasRunBoundary) {
    for (const [svc, line] of requiredServices.entries()) {
      if (providedServices.has(svc)) continue
      const isProvidedText = new RegExp(`(?:Layer\\.(?:succeed|effect|scoped|sync)|provideService)\\s*\\(\\s*${svc}\\b|${svc}Live\\b|${svc}Layer\\b`).test(fileText)
      if (!isProvidedText) {
        hazards.push({
          code: "missing-layer-dependency",
          severity: "error",
          file: options.filePath,
          line,
          name: svc,
          message: `Effect service "${svc}" is yielded before a run boundary with no matching Layer/provideService in "${options.filePath}".`,
        })
      }
    }
  }

  const schemas: EffectSchemaSpec[] =
    taggedErrors.length > 0
      ? [
          {
            id: `${options.filePath}:errors`,
            encode: (v) => v,
            decode: (v) => ({ ok: true, value: v }),
            samples: [],
            taggedErrors: [...new Set(taggedErrors)],
            handledErrorTags: [...handledErrorTags],
          },
        ]
      : []

  const spec: EffectUiSpec = {
    name: options.filePath,
    ...(queries.length > 0 ? { queries } : {}),
    ...(streams.length > 0 ? { streams } : {}),
    ...(commands.length > 0 ? { commands } : {}),
    ...(subscriptions.length > 0 ? { subscriptions } : {}),
    ...(retries.length > 0 ? { retries } : {}),
    ...(schemas.length > 0 ? { schemas } : {}),
  }

  return { file: options.filePath, importsEffect: true, spec, hazards }
}
