import { flatMapAsync, forEachChildAsync, reduceAsync, someAsync } from "../../lang/ts/async"
import type { CallExpression, Expression, FunctionLikeDeclaration, Node, SourceFile, Statement } from "../../lang/ts"
import { loadTypeScript, unwrapExpr, type TsModule } from "../../verify/ast-utils"
import { createDataflowProgram } from "../../verify/ts-dataflow"
import { createEffectBindings, type EffectBindings } from "./bindings"
import { extractOperator, extractStreamOperator, simpleValue, snapshotPrimitiveExpression } from "./extract-operators"
import { lowerLayer } from "./extract-layer"
import {
  clearVoidBoolean,
  declaredEffectErrorTag,
  isRunPath,
  literalGuard,
  opaqueStep,
  opPosition,
  receiverAndMethod,
  refIdentity,
  type ExtractCtx,
  type ExtractRecurse,
} from "./extract-helpers"
import { collectUnsupportedOperators, visitEffectSteps, type EffectPipeline, type EffectStep } from "./ir"

export { collectUnsupportedOperators, type EffectBindingKind, type EffectPipeline, type EffectStep } from "./ir"

const SIMPLE_OPERATORS = new Set(["Effect.void", "Effect.unit", "Effect.scope", "Effect.never", "Effect.interrupt", "Effect.yieldNow", "Stream.empty", "Stream.never"])
const PIPE_MODULES = new Set(["pipe", "Function.pipe"])

export const rootContext = (bindings: EffectBindings, sf: SourceFile): ExtractCtx => ({ bindings, sf, resolving: new Set(), reads: new Map(), guardInputs: new Set() })

const isRun = (step: EffectStep): boolean => isRunPath(step.op) || step.op === "ManagedRuntime.runPromise" || (step.kind === "gen" && step.inner.some(isRun))

const isStreamPath = (path: string | undefined): boolean => path?.startsWith("Stream.") === true
const isStreamStep = (step: EffectStep): boolean => step.op.startsWith("Stream.") && step.kind !== "streamRun"

const isEffectInput = async (ctx: ExtractCtx, input: Expression | undefined, seen = new Set<Node>()): Promise<boolean> => {
  if (input === undefined) return false
  const { ts } = ctx.bindings.program
  const expr = await ctx.bindings.constValue(input)
  if (seen.has(expr)) return false
  seen.add(expr)
  if (ts.isCallExpression(expr)) {
    const p = await ctx.bindings.path(expr.expression)
    if (p !== undefined) {
      if (PIPE_MODULES.has(p)) return await isEffectInput(ctx, expr.arguments[0], seen)
      return /^(Effect|Stream|Fiber|Deferred|Queue|Semaphore|Ref|STM|SubscriptionRef|Channel)\./.test(p)
    }
    const method = receiverAndMethod(ctx, expr)
    if (method?.method === "pipe") return (await isEffectInput(ctx, method.receiver, seen)) || (await someAsync(expr.arguments, async (a) => await isEffectInput(ctx, a, seen)))
    if (method !== undefined && (method.method === "runPromise" || method.method === "runFork")) {
      const value = await ctx.bindings.constValue(method.receiver)
      if (ts.isCallExpression(value) && (await ctx.bindings.path(value.expression)) === "ManagedRuntime.make") return true
    }
    const fn = await ctx.bindings.functionOf(expr.expression)
    return fn?.body !== undefined && (await hasEffectBody(ctx, fn.body, seen))
  }
  if (ts.isConditionalExpression(expr)) return (await isEffectInput(ctx, expr.whenTrue, seen)) || (await isEffectInput(ctx, expr.whenFalse, seen))
  return SIMPLE_OPERATORS.has((await ctx.bindings.path(expr)) ?? "")
}

const hasEffectBody = async (ctx: ExtractCtx, node: Node, seen = new Set<Node>()): Promise<boolean> => {
  const { ts } = ctx.bindings.program
  if (seen.has(node)) return false
  if (ts.isReturnStatement(node)) return await isEffectInput(ctx, node.expression, seen)
  if (ts.isExpressionStatement(node)) return await isEffectInput(ctx, node.expression, seen)
  if (ts.isVariableStatement(node))
    return await someAsync(
      node.declarationList.declarations,
      async (d) => d.initializer !== undefined && ts.isCallExpression(d.initializer) && isRunPath(await ctx.bindings.path(d.initializer.expression))
    )
  if (ts.isFunctionLike(node)) return false
  if (ts.isBlock(node) || ts.isIfStatement(node) || ts.isTryStatement(node) || ts.isIterationStatement(node, false)) {
    return (await forEachChildAsync(node, async (part) => ((await hasEffectBody(ctx, part, seen)) ? true : undefined))) === true
  }
  if (ts.isExpression(node)) return await isEffectInput(ctx, node, seen)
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

const simple = async (ctx: ExtractCtx, expr: Expression): Promise<readonly EffectStep[] | undefined> => {
  const p = await ctx.bindings.path(expr)
  if (p === undefined || !SIMPLE_OPERATORS.has(p)) return undefined
  const pos = opPosition(expr, p)
  if (p === "Stream.empty" || p === "Stream.never") {
    return [{ kind: "streamSource", sourceKind: "iterable", ...(p === "Stream.empty" ? { count: 0 } : {}), ...pos }]
  }
  return [{ kind: p === "Effect.never" ? "never" : p === "Effect.interrupt" ? "selfInterrupt" : "effectValue", ...pos }]
}

const branch = async (ctx: ExtractCtx, condition: Expression, thenSteps: readonly EffectStep[], elseSteps: readonly EffectStep[], node: Node): Promise<readonly EffectStep[]> => {
  const guard = await literalGuard(ctx, condition)
  if (guard?.kind === "literal") return guard.value ? thenSteps : elseSteps
  return [{ kind: "branch", ...(guard !== undefined ? { guard } : {}), thenSteps, elseSteps, ...opPosition(node, "if") }]
}

const runPipeOperator = async (ctx: ExtractCtx, acc: readonly EffectStep[], step: Expression): Promise<readonly EffectStep[]> => {
  const { ts } = ctx.bindings.program
  const u = await ctx.bindings.constValue(step)
  if (ts.isCallExpression(u)) return await lowerCall(ctx, u, undefined, acc)
  const path = await ctx.bindings.path(u)
  if (path === "Effect.scoped") return [{ kind: "scoped", inner: acc, ...opPosition(u, path) }]
  if (path === "Effect.asVoid") return clearVoidBoolean(acc)
  if (path === "Effect.fork" || path === "Effect.forkChild" || path === "Effect.forkScoped" || path === "Effect.forkDaemon" || path === "Effect.forkDetach") {
    return [{ kind: "fork", scoped: path === "Effect.forkScoped", daemon: path === "Effect.forkDaemon" || path === "Effect.forkDetach", inner: acc, ...opPosition(u, path) }]
  }
  if (isRunPath(path)) return [{ kind: "gen", inner: acc, ...opPosition(u, path!) }]
  if (path === "Stream.runDrain" || path === "Stream.runCollect") {
    return [{ kind: "streamRun", mode: path === "Stream.runDrain" ? "drain" : "collect", stream: acc, ...opPosition(u, path) }]
  }
  return [opaqueStep(u, path ?? `pipe operator ${u.getText()}`)]
}

const lowerCall = async (ctx: ExtractCtx, call: CallExpression, target?: string, piped?: readonly EffectStep[]): Promise<readonly EffectStep[]> => {
  const { ts } = ctx.bindings.program
  const p = await ctx.bindings.path(call.expression)
  const pos = opPosition(call, p ?? call.expression.getText())
  if (call.questionDotToken !== undefined) return [opaqueStep(call, "optional Effect call")]
  if (piped === undefined && isRunPath(p)) {
    if (call.arguments.length !== 1) return [opaqueStep(call, `${p}(runtime options)`)]
    return [{ kind: "gen", inner: await lowerExpression(ctx, call.arguments[0]), ...pos }]
  }
  if (p === "Effect.gen") {
    const body = call.arguments.length === 1 ? call.arguments[0] : undefined
    return [{ kind: "gen", inner: await lowerCallback(ctx, body, "gen"), ...pos }]
  }
  if (p === "Effect.fnUntraced") {
    const [bodyArg, ...operators] = call.arguments
    const fn = bodyArg === undefined ? undefined : await ctx.bindings.functionOf(bodyArg)
    if (fn?.body === undefined) return [opaqueStep(call, "Effect.fnUntraced(unresolved body)")]
    const base = await lowerEffectCallback(ctx, fn, fn.asteriskToken !== undefined ? "gen" : "effect")
    return await reduceAsync(operators, async (acc, op) => await runPipeOperator(ctx, acc, op), base)
  }
  if (piped === undefined && PIPE_MODULES.has(p ?? "")) {
    const [base, ...operators] = call.arguments
    const steps = await reduceAsync(operators, async (acc, op) => await runPipeOperator(ctx, acc, op), await lowerExpression(ctx, base))
    return setResultTarget(steps, target)
  }
  const receiver = receiverAndMethod(ctx, call)
  if (piped === undefined && receiver?.method === "pipe") {
    const steps = await reduceAsync(call.arguments, async (acc, op) => await runPipeOperator(ctx, acc, op), await lowerExpression(ctx, receiver.receiver))
    return setResultTarget(steps, target)
  }
  if (p === "Effect.provide" || p === "Effect.provideService" || p === "Effect.provideServiceEffect") {
    const inner = piped ?? (await lowerExpression(ctx, call.arguments[0]))
    const arg = call.arguments[piped !== undefined ? 0 : 1]
    const tag = p !== "Effect.provide" ? await ctx.bindings.tag(arg) : undefined
    const steps = p === "Effect.provideServiceEffect" ? await lowerExpression(ctx, call.arguments[piped !== undefined ? 1 : 2]) : []
    const layer = tag !== undefined ? { steps, provides: [tag] } : p === "Effect.provide" ? await lowerLayer(ctx, arg, recurse) : undefined
    return [{ kind: "provide", layer: layer ?? { provides: [], steps: [opaqueStep(call, `${p}(unresolved provider)`)] }, inner, ...pos }]
  }
  if (p === "Effect.scoped") return [{ kind: "scoped", inner: piped ?? (await lowerExpression(ctx, call.arguments[0])), ...pos }]
  if (p === "Effect.scopedWith") {
    const callback = call.arguments[0]
    const fn = callback === undefined ? undefined : await ctx.bindings.functionOf(callback)
    const param = fn?.parameters[0]?.name
    const scopeTarget = param === undefined ? undefined : await ctx.bindings.identity(param)
    if (scopeTarget === undefined) return [opaqueStep(call, "Effect.scopedWith unresolved scope callback")]
    return [{ kind: "scoped", inner: await lowerCallback(ctx, callback, "effect"), scopeTarget, ...pos }]
  }
  if (receiver !== undefined && (receiver.method === "runPromise" || receiver.method === "runFork")) {
    const runtime = await ctx.bindings.constValue(receiver.receiver)
    if (ts.isCallExpression(runtime) && (await ctx.bindings.path(runtime.expression)) === "ManagedRuntime.make") {
      const layer = await lowerLayer(ctx, runtime.arguments[0], recurse)
      if (layer === undefined) return [opaqueStep(call, "ManagedRuntime.make(unresolved Layer)")]
      const runtimeBoundary = opPosition(call, "ManagedRuntime.runPromise")
      return [{ kind: "gen", inner: [{ kind: "provide", layer, inner: await lowerExpression(ctx, call.arguments[0]), ...runtimeBoundary }], ...runtimeBoundary }]
    }
  }
  if (isStreamPath(p)) return await extractStreamOperator(ctx, call, p!, piped, recurse)
  const lowered = await extractOperator(ctx, call, p, target, piped, recurse)
  if (lowered !== undefined) return lowered
  const helper = await ctx.bindings.functionOf(call.expression)
  if (piped === undefined && helper?.body !== undefined && helper.parameters.length === 0 && call.arguments.length === 0 && !ctx.resolving.has(helper)) {
    return await lowerCallback({ ...ctx, resolving: new Set([...ctx.resolving, helper]) }, helper, "effect")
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

const lowerExpression = async (ctx: ExtractCtx, expr: Expression | undefined, target?: string): Promise<readonly EffectStep[]> => {
  if (expr === undefined) return [opaqueStep(ctx.sf, "missing Effect expression")]
  const v = await ctx.bindings.constValue(expr)
  const { ts } = ctx.bindings.program
  if (ctx.resolving.has(v)) return [opaqueStep(expr, `recursive Effect expression ${expr.getText()}`)]
  const next = { ...ctx, resolving: new Set([...ctx.resolving, v]) }
  const tag = await ctx.bindings.tag(v)
  if (tag !== undefined) return [{ kind: "serviceRequire", service: tag, ...opPosition(expr, "Context service lookup") }]
  if (ts.isCallExpression(v)) return await lowerCall(next, v, target)
  if (ts.isConditionalExpression(v)) return await branch(ctx, v.condition, await lowerExpression(next, v.whenTrue, target), await lowerExpression(next, v.whenFalse, target), v)
  if (ts.isYieldExpression(v) && v.asteriskToken !== undefined) return await lowerExpression(next, v.expression, target)
  if ((await ctx.bindings.path(v)) === "Effect.scope") return [{ kind: "scopeGet", ...(target !== undefined ? { target } : {}), ...opPosition(v, "Effect.scope") }]
  const intrinsic = await simple(ctx, v)
  if (intrinsic !== undefined) return intrinsic
  if (ts.isPropertyAccessExpression(v)) {
    const name = await refIdentity(ctx, v.expression)
    if (name !== undefined && v.name.text === "interrupt") return [{ kind: "interrupt", target: name, ...opPosition(v, "fiber.interrupt") }]
    if (name !== undefined && v.name.text === "await") return [{ kind: "join", awaitOnly: true, target: name, ...opPosition(v, "handle.await") }]
  }
  return [opaqueStep(expr, `unresolved Effect expression ${expr.getText()}`)]
}

const isHostEventTarget = async (ctx: ExtractCtx, expression: Expression): Promise<boolean> => {
  const { ts, checker } = ctx.bindings.program
  const value = await ctx.bindings.constValue(expression)
  const host = async (node: Expression | Node): Promise<boolean> =>
    ts.isIdentifier(node) && node.text === "EventTarget" && ((await ctx.bindings.program.symbolOf(node))?.declarations?.every((d) => d.getSourceFile().isDeclarationFile) ?? true)
  if (ts.isNewExpression(value)) return await host(value.expression)
  if (ts.isIdentifier(value)) {
    const declaration = (await ctx.bindings.program.symbolOf(value))?.valueDeclaration
    if (
      declaration !== undefined &&
      (ts.isParameter(declaration) || ts.isVariableDeclaration(declaration)) &&
      declaration.type !== undefined &&
      ts.isTypeReferenceNode(declaration.type)
    )
      return await host(declaration.type.typeName)
  }
  return (
    (await checker.getTypeAtLocation(expression))
      .getSymbol()
      ?.declarations?.every((d) => d.getSourceFile().isDeclarationFile && d.getSourceFile().fileName.endsWith("/lib.dom.d.ts")) === true
  )
}

const synchronousExpression = async (ctx: ExtractCtx, expr: Expression): Promise<readonly EffectStep[]> => {
  const { ts } = ctx.bindings.program
  const u = unwrapExpr(ts, expr)
  if (pureExpression(ctx, u)) return []
  const reads = await snapshotPrimitiveExpression(ctx, u)
  if (reads !== undefined && reads.length > 0) return [{ kind: "primitiveSnapshot", reads, ...opPosition(u, "compute an immutable Ref snapshot expression") }]
  if (await simpleValue(ctx, u)) return []
  if (ts.isCallExpression(u)) {
    const m = receiverAndMethod(ctx, u)
    if (m !== undefined && (m.method === "addEventListener" || m.method === "removeEventListener") && u.arguments.length === 2) {
      const receiver = await refIdentity(ctx, m.receiver)
      const listener = await refIdentity(ctx, u.arguments[1])
      const event = await ctx.bindings.key(u.arguments[0])
      if (receiver !== undefined && listener !== undefined && event !== undefined && (await isHostEventTarget(ctx, m.receiver))) {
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

const lowerStatements = async (ctx: ExtractCtx, stmts: readonly Statement[], mode: "gen" | "effect" | "sync"): Promise<readonly EffectStep[]> => {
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
          const target = await ctx.bindings.identity(decl.name)
          const steps = await lowerExpression(ctx, expr, target)
          out.push(...steps)
          if (target !== undefined && steps.length === 1 && steps[0]?.kind === "refOp" && steps[0].action === "get") ctx.reads.set(target, target)
        } else if (ts.isCallExpression(expr) && isRunPath(await ctx.bindings.path(expr.expression))) {
          out.push(...(mode === "effect" ? await lowerExpression(ctx, expr) : [opaqueStep(expr, "nested independent Effect runtime")]))
        } else if (!pureExpression(ctx, expr) && !(await isEffectInput(ctx, expr))) out.push(...(await synchronousExpression(ctx, expr)))
      }
    } else if (ts.isExpressionStatement(stmt)) {
      const e = unwrapExpr(ts, stmt.expression)
      if (mode === "gen" && ts.isYieldExpression(e)) out.push(...(await lowerExpression(ctx, e)))
      else if (mode === "effect" && (await isEffectInput(ctx, e))) out.push(...(await lowerExpression(ctx, e)))
      else if (ts.isCallExpression(e) && isRunPath(await ctx.bindings.path(e.expression))) out.push(opaqueStep(e, "nested independent Effect runtime"))
      else if (!(await isEffectInput(ctx, e))) out.push(...(await synchronousExpression(ctx, e)))
    } else if (ts.isReturnStatement(stmt)) {
      if (stmt.expression !== undefined) {
        const e = unwrapExpr(ts, stmt.expression)
        if (mode === "effect") out.push(...(await lowerExpression(ctx, e)))
        else if (mode === "gen" && ts.isYieldExpression(e)) out.push(...(await lowerExpression(ctx, e)))
        else if (!(await isEffectInput(ctx, e))) out.push(...(await synchronousExpression(ctx, e)))
      }
      out.push({ kind: "return", ...opPosition(stmt, "return") })
      break
    } else if (ts.isIfStatement(stmt)) {
      out.push(
        ...(await branch(
          ctx,
          stmt.expression,
          await lowerStatements(ctx, [stmt.thenStatement], mode),
          stmt.elseStatement !== undefined ? await lowerStatements(ctx, [stmt.elseStatement], mode) : [],
          stmt
        ))
      )
    } else if (ts.isBlock(stmt)) {
      out.push(...(await lowerStatements(ctx, stmt.statements, mode)))
    } else if (!ts.isEmptyStatement(stmt) && !ts.isFunctionDeclaration(stmt) && (active || (await hasEffectBody(ctx, stmt)))) {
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

const lowerCallback = async (ctx: ExtractCtx, expr: Expression | FunctionLikeDeclaration | undefined, mode: "effect" | "gen" | "sync"): Promise<readonly EffectStep[]> => {
  if (expr === undefined) return [opaqueStep(ctx.sf, "missing Effect callback")]
  const { ts } = ctx.bindings.program
  const fn = ts.isFunctionDeclaration(expr) || ts.isMethodDeclaration(expr) ? expr : await ctx.bindings.functionOf(expr as Expression)
  if (fn?.body === undefined) return [opaqueStep(expr, `unresolved ${mode} callback`)]
  if (fn.modifiers?.some((m) => m.kind === ts.SyntaxKind.AsyncKeyword)) return [opaqueStep(fn, "asynchronous JavaScript callback")]
  const content = ts.isBlock(fn.body)
    ? await lowerStatements(ctx, fn.body.statements, mode)
    : mode === "sync"
      ? await synchronousExpression(ctx, fn.body)
      : await lowerExpression(ctx, fn.body)
  return mode === "gen" || ts.isBlock(fn.body) ? [{ kind: "gen", inner: content, ...opPosition(fn, mode) }] : content
}

const lowerLayerEntry: ExtractRecurse["layer"] = async (ctx, expr) => await lowerLayer(ctx, expr, recurse)
const recurse: ExtractRecurse = { effect: lowerExpression, callback: lowerCallback, layer: lowerLayerEntry }

export const lowerEffectExpression = lowerExpression
export const lowerEffectCallback = async (ctx: ExtractCtx, expression: Expression | FunctionLikeDeclaration, mode: "effect" | "gen" | "sync"): Promise<readonly EffectStep[]> => {
  const { ts } = ctx.bindings.program
  const fn = ts.isFunctionDeclaration(expression) || ts.isMethodDeclaration(expression) ? expression : await ctx.bindings.functionOf(expression as Expression)
  const guardInputs = new Set(
    await flatMapAsync(fn?.parameters ?? [], async (param) => {
      const name = await ctx.bindings.identity(param.name)
      return name === undefined ? [] : [name]
    })
  )
  const returnErrorTag = fn !== undefined ? await declaredEffectErrorTag(ctx, fn) : undefined
  return await lowerCallback({ ...ctx, guardInputs, ...(returnErrorTag !== undefined ? { returnErrorTag } : {}) }, expression, mode)
}

/** Inspect only real Effect values or runners resolved through TypeScript's binding table. */
export const extractFilePipelines = async (bindings: EffectBindings, sf: SourceFile, path: string): Promise<readonly EffectPipeline[]> => {
  const { ts } = bindings.program
  const pipelines: EffectPipeline[] = []
  const push = (id: string, node: Node, steps: readonly EffectStep[], isErrorHelper = false): void => {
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
      ...(isErrorHelper ? { isErrorHelper: true } : {}),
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
          if (await hasEffectBody(ctx, e.body)) push(d.name.text, d, await lowerEffectCallback(ctx, e, "effect"), e.parameters.length > 0)
        } else if (await isEffectInput(ctx, e)) push(d.name.text, d, await lowerExpression(ctx, e))
      }
    } else if (ts.isFunctionDeclaration(stmt) && stmt.body !== undefined && (await hasEffectBody(ctx, stmt.body))) {
      push(stmt.name?.text ?? `function:${opPosition(stmt, "").line}`, stmt, await lowerEffectCallback(ctx, stmt, "effect"), stmt.parameters.length > 0)
    } else if (ts.isExpressionStatement(stmt) && (await isEffectInput(ctx, stmt.expression))) {
      const steps = await lowerExpression(ctx, stmt.expression)
      if (steps.some(isRun)) push(`run:${opPosition(stmt, "").line}`, stmt, steps)
    }
  }
  return pipelines
}

export const extractEffectPipelines = async (filePath: string, source: string, tsInput?: TsModule, sourceFile?: SourceFile): Promise<readonly EffectPipeline[]> => {
  const ts = await loadTypeScript(tsInput)
  if (ts === undefined) return []
  const program = await createDataflowProgram(ts, [{ path: filePath, code: sourceFile?.getFullText() ?? source }])
  const sf = program.getSourceFile(filePath)
  return sf === undefined ? [] : await extractFilePipelines(createEffectBindings(program), sf, filePath)
}
