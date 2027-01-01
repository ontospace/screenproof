import type { CallExpression, Expression, FunctionLikeDeclaration, Node, SourceFile, Statement } from "typescript"
import { loadTypeScript, unwrapExpr, type TsModule } from "../../verify/ast-utils"
import { createDataflowProgram } from "../../verify/ts-dataflow"
import { createEffectBindings, type EffectBindings } from "./bindings"
import { extractOperator, extractStreamOperator, simpleValue, snapshotPrimitiveExpression } from "./extract-operators"
import { lowerLayer } from "./extract-layer"
import { isRunPath, literalGuard, opaqueStep, opPosition, receiverAndMethod, refIdentity, type ExtractCtx, type ExtractRecurse } from "./extract-helpers"
import { collectUnsupportedOperators, visitEffectSteps, type EffectPipeline, type EffectStep } from "./ir"

export { collectUnsupportedOperators, type EffectBindingKind, type EffectPipeline, type EffectStep } from "./ir"

const SIMPLE_OPERATORS = new Set(["Effect.void", "Effect.unit", "Effect.scope", "Effect.never", "Effect.interrupt", "Effect.yieldNow", "Stream.empty", "Stream.never"])
const PIPE_MODULES = new Set(["pipe", "Function.pipe"])

export const rootContext = (bindings: EffectBindings, sf: SourceFile): ExtractCtx => ({ bindings, sf, resolving: new Set(), reads: new Map(), guardInputs: new Set() })

const isRun = (step: EffectStep): boolean => isRunPath(step.op) || step.op === "ManagedRuntime.runPromise" || (step.kind === "gen" && step.inner.some(isRun))

const isStreamPath = (path: string | undefined): boolean => path?.startsWith("Stream.") === true
const isStreamStep = (step: EffectStep): boolean => step.op.startsWith("Stream.") && step.kind !== "streamRun"

const isEffectInput = (ctx: ExtractCtx, input: Expression | undefined, seen = new Set<Node>()): boolean => {
  if (input === undefined) return false
  const { ts } = ctx.bindings.program
  const expr = ctx.bindings.constValue(input)
  if (seen.has(expr)) return false
  seen.add(expr)
  if (ts.isCallExpression(expr)) {
    const p = ctx.bindings.path(expr.expression)
    if (p !== undefined) {
      if (PIPE_MODULES.has(p)) return isEffectInput(ctx, expr.arguments[0], seen)
      return /^(Effect|Stream|Fiber|Deferred|Queue|Semaphore|Ref|STM|SubscriptionRef|Channel)\./.test(p)
    }
    const method = receiverAndMethod(ctx, expr)
    if (method?.method === "pipe") return isEffectInput(ctx, method.receiver, seen) || expr.arguments.some((a) => isEffectInput(ctx, a, seen))
    if (method !== undefined && (method.method === "runPromise" || method.method === "runFork")) {
      const value = ctx.bindings.constValue(method.receiver)
      if (ts.isCallExpression(value) && ctx.bindings.path(value.expression) === "ManagedRuntime.make") return true
    }
    const fn = ctx.bindings.functionOf(expr.expression)
    return fn?.body !== undefined && hasEffectBody(ctx, fn.body, seen)
  }
  if (ts.isConditionalExpression(expr)) return isEffectInput(ctx, expr.whenTrue, seen) || isEffectInput(ctx, expr.whenFalse, seen)
  return SIMPLE_OPERATORS.has(ctx.bindings.path(expr) ?? "")
}

const hasEffectBody = (ctx: ExtractCtx, node: Node, seen = new Set<Node>()): boolean => {
  const { ts } = ctx.bindings.program
  if (seen.has(node)) return false
  if (ts.isReturnStatement(node)) return isEffectInput(ctx, node.expression, seen)
  if (ts.isExpressionStatement(node)) return isEffectInput(ctx, node.expression, seen)
  if (ts.isVariableStatement(node))
    return node.declarationList.declarations.some(
      (d) => d.initializer !== undefined && ts.isCallExpression(d.initializer) && isRunPath(ctx.bindings.path(d.initializer.expression))
    )
  if (ts.isFunctionLike(node)) return false
  if (ts.isBlock(node) || ts.isIfStatement(node) || ts.isTryStatement(node) || ts.isIterationStatement(node, false)) {
    return ts.forEachChild(node, (part) => (hasEffectBody(ctx, part, seen) ? true : undefined)) === true
  }
  if (ts.isExpression(node)) return isEffectInput(ctx, node, seen)
  return false
}

const pureExpression = (ctx: ExtractCtx, value: Expression): boolean => {
  const { ts } = ctx.bindings.program
  const e = unwrapExpr(ts, value)
  if (
    ts.isLiteralExpression(e) ||
    ts.isIdentifier(e) ||
    ts.isArrowFunction(e) ||
    ts.isFunctionExpression(e) ||
    e.kind === ts.SyntaxKind.TrueKeyword ||
    e.kind === ts.SyntaxKind.FalseKeyword ||
    e.kind === ts.SyntaxKind.NullKeyword
  )
    return true
  if (ts.isArrayLiteralExpression(e)) return e.elements.every((item) => !ts.isSpreadElement(item) && pureExpression(ctx, item))
  if (ts.isObjectLiteralExpression(e))
    return e.properties.every(
      (p) => (ts.isPropertyAssignment(p) && !ts.isComputedPropertyName(p.name) && pureExpression(ctx, p.initializer)) || ts.isShorthandPropertyAssignment(p)
    )
  return false
}

const simple = (ctx: ExtractCtx, expr: Expression): readonly EffectStep[] | undefined => {
  const p = ctx.bindings.path(expr)
  if (p === undefined || !SIMPLE_OPERATORS.has(p)) return undefined
  const pos = opPosition(expr, p)
  if (p === "Stream.empty" || p === "Stream.never") {
    return [{ kind: "streamSource", sourceKind: "iterable", ...(p === "Stream.empty" ? { count: 0 } : {}), ...pos }]
  }
  return [{ kind: p === "Effect.never" ? "never" : p === "Effect.interrupt" ? "selfInterrupt" : "effectValue", ...pos }]
}

const branch = (ctx: ExtractCtx, condition: Expression, thenSteps: readonly EffectStep[], elseSteps: readonly EffectStep[], node: Node): readonly EffectStep[] => {
  const guard = literalGuard(ctx, condition)
  if (guard?.kind === "literal") return guard.value ? thenSteps : elseSteps
  return [{ kind: "branch", ...(guard !== undefined ? { guard } : {}), thenSteps, elseSteps, ...opPosition(node, "if") }]
}

const runPipeOperator = (ctx: ExtractCtx, acc: readonly EffectStep[], step: Expression): readonly EffectStep[] => {
  const { ts } = ctx.bindings.program
  const u = ctx.bindings.constValue(step)
  if (ts.isCallExpression(u)) return lowerCall(ctx, u, undefined, acc)
  const path = ctx.bindings.path(u)
  if (path === "Effect.scoped") return [{ kind: "scoped", inner: acc, ...opPosition(u, path) }]
  if (path === "Effect.fork" || path === "Effect.forkChild" || path === "Effect.forkScoped" || path === "Effect.forkDaemon" || path === "Effect.forkDetach") {
    return [{ kind: "fork", scoped: path === "Effect.forkScoped", daemon: path === "Effect.forkDaemon" || path === "Effect.forkDetach", inner: acc, ...opPosition(u, path) }]
  }
  if (isRunPath(path)) return [{ kind: "gen", inner: acc, ...opPosition(u, path!) }]
  if (path === "Stream.runDrain" || path === "Stream.runCollect") {
    return [{ kind: "streamRun", mode: path === "Stream.runDrain" ? "drain" : "collect", stream: acc, ...opPosition(u, path) }]
  }
  return [opaqueStep(u, path ?? `pipe operator ${u.getText()}`)]
}

const lowerCall = (ctx: ExtractCtx, call: CallExpression, target?: string, piped?: readonly EffectStep[]): readonly EffectStep[] => {
  const { ts } = ctx.bindings.program
  const p = ctx.bindings.path(call.expression)
  const pos = opPosition(call, p ?? call.expression.getText())
  if (call.questionDotToken !== undefined) return [opaqueStep(call, "optional Effect call")]
  if (piped === undefined && isRunPath(p)) {
    if (call.arguments.length !== 1) return [opaqueStep(call, `${p}(runtime options)`)]
    return [{ kind: "gen", inner: lowerExpression(ctx, call.arguments[0]), ...pos }]
  }
  if (p === "Effect.gen") {
    const body = call.arguments.length === 1 ? call.arguments[0] : undefined
    return [{ kind: "gen", inner: lowerCallback(ctx, body, "gen"), ...pos }]
  }
  if (piped === undefined && PIPE_MODULES.has(p ?? "")) {
    const [base, ...operators] = call.arguments
    const steps = operators.reduce((acc, op) => runPipeOperator(ctx, acc, op), lowerExpression(ctx, base))
    return setResultTarget(steps, target)
  }
  const receiver = receiverAndMethod(ctx, call)
  if (piped === undefined && receiver?.method === "pipe") {
    const steps = call.arguments.reduce((acc, op) => runPipeOperator(ctx, acc, op), lowerExpression(ctx, receiver.receiver))
    return setResultTarget(steps, target)
  }
  if (p === "Effect.provide" || p === "Effect.provideService" || p === "Effect.provideServiceEffect") {
    const inner = piped ?? lowerExpression(ctx, call.arguments[0])
    const arg = call.arguments[piped !== undefined ? 0 : 1]
    const tag = p !== "Effect.provide" ? ctx.bindings.tag(arg) : undefined
    const steps = p === "Effect.provideServiceEffect" ? lowerExpression(ctx, call.arguments[piped !== undefined ? 1 : 2]) : []
    const layer = tag !== undefined ? { steps, provides: [tag] } : p === "Effect.provide" ? lowerLayer(ctx, arg, recurse) : undefined
    return [{ kind: "provide", layer: layer ?? { provides: [], steps: [opaqueStep(call, `${p}(unresolved provider)`)] }, inner, ...pos }]
  }
  if (p === "Effect.scoped") return [{ kind: "scoped", inner: piped ?? lowerExpression(ctx, call.arguments[0]), ...pos }]
  if (p === "Effect.scopedWith") {
    const callback = call.arguments[0]
    const fn = callback === undefined ? undefined : ctx.bindings.functionOf(callback)
    const param = fn?.parameters[0]?.name
    const scopeTarget = param === undefined ? undefined : ctx.bindings.identity(param)
    if (scopeTarget === undefined) return [opaqueStep(call, "Effect.scopedWith unresolved scope callback")]
    return [{ kind: "scoped", inner: lowerCallback(ctx, callback, "effect"), scopeTarget, ...pos }]
  }
  if (receiver !== undefined && (receiver.method === "runPromise" || receiver.method === "runFork")) {
    const runtime = ctx.bindings.constValue(receiver.receiver)
    if (ts.isCallExpression(runtime) && ctx.bindings.path(runtime.expression) === "ManagedRuntime.make") {
      const layer = lowerLayer(ctx, runtime.arguments[0], recurse)
      if (layer === undefined) return [opaqueStep(call, "ManagedRuntime.make(unresolved Layer)")]
      const runtimeBoundary = opPosition(call, "ManagedRuntime.runPromise")
      return [{ kind: "gen", inner: [{ kind: "provide", layer, inner: lowerExpression(ctx, call.arguments[0]), ...runtimeBoundary }], ...runtimeBoundary }]
    }
  }
  if (isStreamPath(p)) return extractStreamOperator(ctx, call, p!, piped, recurse)
  const lowered = extractOperator(ctx, call, p, target, piped, recurse)
  if (lowered !== undefined) return lowered
  const helper = ctx.bindings.functionOf(call.expression)
  if (piped === undefined && helper?.body !== undefined && helper.parameters.length === 0 && call.arguments.length === 0 && !ctx.resolving.has(helper)) {
    return lowerCallback({ ...ctx, resolving: new Set([...ctx.resolving, helper]) }, helper, "effect")
  }
  return [opaqueStep(call, pos.op)]
}

const setResultTarget = (steps: readonly EffectStep[], target: string | undefined): readonly EffectStep[] => {
  const tail = steps.at(-1)
  if (target === undefined || tail === undefined) return steps
  if (tail.kind === "fork") return [...steps.slice(0, -1), { ...tail, target }]
  if (tail.kind === "queueMake" || tail.kind === "semaphoreMake" || tail.kind === "deferredMake" || tail.kind === "refMake")
    return [...steps.slice(0, -1), { ...tail, name: target }]
  return steps
}

const lowerExpression = (ctx: ExtractCtx, expr: Expression | undefined, target?: string): readonly EffectStep[] => {
  if (expr === undefined) return [opaqueStep(ctx.sf, "missing Effect expression")]
  const v = ctx.bindings.constValue(expr)
  const { ts } = ctx.bindings.program
  if (ctx.resolving.has(v)) return [opaqueStep(expr, `recursive Effect expression ${expr.getText()}`)]
  const next = { ...ctx, resolving: new Set([...ctx.resolving, v]) }
  const tag = ctx.bindings.tag(v)
  if (tag !== undefined) return [{ kind: "serviceRequire", service: tag, ...opPosition(expr, "Context service lookup") }]
  if (ts.isCallExpression(v)) return lowerCall(next, v, target)
  if (ts.isConditionalExpression(v)) return branch(ctx, v.condition, lowerExpression(next, v.whenTrue, target), lowerExpression(next, v.whenFalse, target), v)
  if (ts.isYieldExpression(v) && v.asteriskToken !== undefined) return lowerExpression(next, v.expression, target)
  if (ctx.bindings.path(v) === "Effect.scope") return [{ kind: "scopeGet", ...(target !== undefined ? { target } : {}), ...opPosition(v, "Effect.scope") }]
  const intrinsic = simple(ctx, v)
  if (intrinsic !== undefined) return intrinsic
  if (ts.isPropertyAccessExpression(v)) {
    const name = refIdentity(ctx, v.expression)
    if (name !== undefined && v.name.text === "interrupt") return [{ kind: "interrupt", target: name, ...opPosition(v, "fiber.interrupt") }]
    if (name !== undefined && v.name.text === "await") return [{ kind: "join", awaitOnly: true, target: name, ...opPosition(v, "handle.await") }]
  }
  return [opaqueStep(expr, `unresolved Effect expression ${expr.getText()}`)]
}

const isHostEventTarget = (ctx: ExtractCtx, expression: Expression): boolean => {
  const { ts, checker } = ctx.bindings.program
  const value = ctx.bindings.constValue(expression)
  const host = (node: Expression | Node): boolean =>
    ts.isIdentifier(node) && node.text === "EventTarget" && (ctx.bindings.program.symbolOf(node)?.declarations?.every((d) => d.getSourceFile().isDeclarationFile) ?? true)
  if (ts.isNewExpression(value)) return host(value.expression)
  if (ts.isIdentifier(value)) {
    const declaration = ctx.bindings.program.symbolOf(value)?.valueDeclaration
    if (
      declaration !== undefined &&
      (ts.isParameter(declaration) || ts.isVariableDeclaration(declaration)) &&
      declaration.type !== undefined &&
      ts.isTypeReferenceNode(declaration.type)
    )
      return host(declaration.type.typeName)
  }
  return (
    checker
      .getTypeAtLocation(expression)
      .getSymbol()
      ?.declarations?.every((d) => d.getSourceFile().isDeclarationFile && d.getSourceFile().fileName.endsWith("/lib.dom.d.ts")) === true
  )
}

const synchronousExpression = (ctx: ExtractCtx, expr: Expression): readonly EffectStep[] => {
  const { ts } = ctx.bindings.program
  const u = unwrapExpr(ts, expr)
  if (pureExpression(ctx, u)) return []
  const reads = snapshotPrimitiveExpression(ctx, u)
  if (reads !== undefined && reads.length > 0) return [{ kind: "primitiveSnapshot", reads, ...opPosition(u, "compute an immutable Ref snapshot expression") }]
  if (simpleValue(ctx, u)) return []
  if (ts.isCallExpression(u)) {
    const m = receiverAndMethod(ctx, u)
    if (m !== undefined && (m.method === "addEventListener" || m.method === "removeEventListener") && u.arguments.length === 2) {
      const receiver = refIdentity(ctx, m.receiver)
      const listener = refIdentity(ctx, u.arguments[1])
      const event = ctx.bindings.key(u.arguments[0])
      if (receiver !== undefined && listener !== undefined && event !== undefined && isHostEventTarget(ctx, m.receiver)) {
        return [
          {
            kind: "resource",
            resource: JSON.stringify([receiver, event, listener]),
            action: m.method === "addEventListener" ? "open" : "close",
            ...opPosition(u, `EventTarget.${m.method}`),
          },
        ]
      }
    }
  }
  return [opaqueStep(expr, `JavaScript effect ${expr.getText()}`)]
}

const lowerStatements = (ctx: ExtractCtx, stmts: readonly Statement[], mode: "gen" | "effect" | "sync"): readonly EffectStep[] => {
  const { ts } = ctx.bindings.program
  const out: EffectStep[] = []
  const active = mode === "gen" || mode === "sync"
  for (const stmt of stmts) {
    if (ts.isVariableStatement(stmt)) {
      if ((stmt.declarationList.flags & ts.NodeFlags.Const) === 0) {
        out.push(opaqueStep(stmt, "mutable local binding"))
        continue
      }
      for (const decl of stmt.declarationList.declarations) {
        if (decl.initializer === undefined) continue
        const expr = unwrapExpr(ts, decl.initializer)
        if (mode === "gen" && ts.isYieldExpression(expr) && ts.isIdentifier(decl.name)) {
          const target = ctx.bindings.identity(decl.name)
          const steps = lowerExpression(ctx, expr, target)
          out.push(...steps)
          if (target !== undefined && steps.length === 1 && steps[0]?.kind === "refOp" && steps[0].action === "get") ctx.reads.set(target, target)
        } else if (ts.isCallExpression(expr) && isRunPath(ctx.bindings.path(expr.expression))) {
          out.push(...(mode === "effect" ? lowerExpression(ctx, expr) : [opaqueStep(expr, "nested independent Effect runtime")]))
        } else if (!pureExpression(ctx, expr) && !isEffectInput(ctx, expr)) out.push(...synchronousExpression(ctx, expr))
      }
    } else if (ts.isExpressionStatement(stmt)) {
      const e = unwrapExpr(ts, stmt.expression)
      if (mode === "gen" && ts.isYieldExpression(e)) out.push(...lowerExpression(ctx, e))
      else if (mode === "effect" && isEffectInput(ctx, e)) out.push(...lowerExpression(ctx, e))
      else if (ts.isCallExpression(e) && isRunPath(ctx.bindings.path(e.expression))) out.push(opaqueStep(e, "nested independent Effect runtime"))
      else if (!isEffectInput(ctx, e)) out.push(...synchronousExpression(ctx, e))
    } else if (ts.isReturnStatement(stmt)) {
      if (stmt.expression !== undefined) {
        const e = unwrapExpr(ts, stmt.expression)
        if (mode === "effect") out.push(...lowerExpression(ctx, e))
        else if (mode === "gen" && ts.isYieldExpression(e)) out.push(...lowerExpression(ctx, e))
        else if (!isEffectInput(ctx, e)) out.push(...synchronousExpression(ctx, e))
      }
      out.push({ kind: "return", ...opPosition(stmt, "return") })
      break
    } else if (ts.isIfStatement(stmt)) {
      out.push(
        ...branch(
          ctx,
          stmt.expression,
          lowerStatements(ctx, [stmt.thenStatement], mode),
          stmt.elseStatement !== undefined ? lowerStatements(ctx, [stmt.elseStatement], mode) : [],
          stmt
        )
      )
    } else if (ts.isBlock(stmt)) {
      out.push(...lowerStatements(ctx, stmt.statements, mode))
    } else if (!ts.isEmptyStatement(stmt) && !ts.isFunctionDeclaration(stmt) && (active || hasEffectBody(ctx, stmt))) {
      const name = ts.isForOfStatement(stmt)
        ? "for-of"
        : ts.isForInStatement(stmt)
          ? "for-in"
          : ts.isForStatement(stmt)
            ? "for"
            : ts.isWhileStatement(stmt)
              ? "while"
              : ts.isDoStatement(stmt)
                ? "do"
                : ts.isSwitchStatement(stmt)
                  ? "switch"
                  : ts.isTryStatement(stmt)
                    ? "try"
                    : ts.SyntaxKind[stmt.kind]
      out.push(opaqueStep(stmt, name))
    }
  }
  return out
}

const lowerCallback = (ctx: ExtractCtx, expr: Expression | FunctionLikeDeclaration | undefined, mode: "effect" | "gen" | "sync"): readonly EffectStep[] => {
  if (expr === undefined) return [opaqueStep(ctx.sf, "missing Effect callback")]
  const { ts } = ctx.bindings.program
  const fn = ts.isFunctionDeclaration(expr) || ts.isMethodDeclaration(expr) ? expr : ctx.bindings.functionOf(expr as Expression)
  if (fn?.body === undefined) return [opaqueStep(expr, `unresolved ${mode} callback`)]
  if (fn.modifiers?.some((m) => m.kind === ts.SyntaxKind.AsyncKeyword)) return [opaqueStep(fn, "asynchronous JavaScript callback")]
  const content = ts.isBlock(fn.body) ? lowerStatements(ctx, fn.body.statements, mode) : mode === "sync" ? synchronousExpression(ctx, fn.body) : lowerExpression(ctx, fn.body)
  return mode === "gen" || ts.isBlock(fn.body) ? [{ kind: "gen", inner: content, ...opPosition(fn, mode) }] : content
}

const lowerLayerEntry: ExtractRecurse["layer"] = (ctx, expr) => lowerLayer(ctx, expr, recurse)
const recurse: ExtractRecurse = { effect: lowerExpression, callback: lowerCallback, layer: lowerLayerEntry }

export const lowerEffectExpression = lowerExpression
export const lowerEffectCallback = (ctx: ExtractCtx, expression: Expression | FunctionLikeDeclaration, mode: "effect" | "gen" | "sync"): readonly EffectStep[] => {
  const { ts } = ctx.bindings.program
  const fn = ts.isFunctionDeclaration(expression) || ts.isMethodDeclaration(expression) ? expression : ctx.bindings.functionOf(expression as Expression)
  const guardInputs = new Set(
    fn?.parameters.flatMap((param) => {
      const name = ctx.bindings.identity(param.name)
      return name === undefined ? [] : [name]
    }) ?? []
  )
  return lowerCallback({ ...ctx, guardInputs }, expression, mode)
}

/** Inspect only real Effect values or runners resolved through TypeScript's binding table. */
export const extractFilePipelines = (bindings: EffectBindings, sf: SourceFile, path: string): readonly EffectPipeline[] => {
  const { ts } = bindings.program
  const pipelines: EffectPipeline[] = []
  const push = (id: string, node: Node, steps: readonly EffectStep[]): void => {
    if (steps.length === 0) return
    let stream = false
    let hasRunBoundary = false
    visitEffectSteps(steps, (step) => {
      stream ||= isStreamStep(step) || step.kind === "streamRun"
      hasRunBoundary ||= isRun(step)
    })
    pipelines.push({
      id,
      kind: stream ? "stream" : "effect",
      file: path,
      line: opPosition(node, "").line,
      hasRunBoundary,
      steps,
      unsupportedOperators: collectUnsupportedOperators(steps),
    })
  }
  for (const stmt of sf.statements) {
    const ctx = rootContext(bindings, sf)
    if (ts.isVariableStatement(stmt)) {
      for (const d of stmt.declarationList.declarations) {
        if (!ts.isIdentifier(d.name) || d.initializer === undefined) continue
        const e = unwrapExpr(ts, d.initializer)
        if (ts.isArrowFunction(e) || ts.isFunctionExpression(e)) {
          if (hasEffectBody(ctx, e.body)) push(d.name.text, d, lowerEffectCallback(ctx, e, "effect"))
        } else if (isEffectInput(ctx, e)) push(d.name.text, d, lowerExpression(ctx, e))
      }
    } else if (ts.isFunctionDeclaration(stmt) && stmt.body !== undefined && hasEffectBody(ctx, stmt.body)) {
      push(stmt.name?.text ?? `function:${opPosition(stmt, "").line}`, stmt, lowerEffectCallback(ctx, stmt, "effect"))
    } else if (ts.isExpressionStatement(stmt) && isEffectInput(ctx, stmt.expression)) {
      const steps = lowerExpression(ctx, stmt.expression)
      if (steps.some(isRun)) push(`run:${opPosition(stmt, "").line}`, stmt, steps)
    }
  }
  return pipelines
}

export const extractEffectPipelines = async (filePath: string, source: string, tsInput?: TsModule, sourceFile?: SourceFile): Promise<readonly EffectPipeline[]> => {
  const ts = await loadTypeScript(tsInput)
  if (ts === undefined) return []
  const program = createDataflowProgram(ts, [{ path: filePath, code: sourceFile?.getFullText() ?? source }])
  const sf = program.getSourceFile(filePath)
  return sf === undefined ? [] : extractFilePipelines(createEffectBindings(program), sf, filePath)
}
