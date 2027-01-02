import { everyAsync, mapAsync } from "../../lang/ts/async"
import type { CallExpression, Expression } from "../../lang/ts"
import { expressionProp } from "./bindings"
import {
  arrayElements,
  clearVoidBoolean,
  concurrency,
  integer,
  itemError,
  literalGuard,
  opaqueStep,
  opPosition,
  receiverAndMethod,
  refIdentity,
  resolveErrorTag,
  resolveStreamSourceError,
  type ExtractCtx,
  type ExtractRecurse,
} from "./extract-helpers"
import type { EffectStep } from "./ir"

const childForks = new Set(["Effect.fork", "Effect.forkChild", "Effect.forkScoped", "Effect.forkDaemon", "Effect.forkDetach"])

export const extractOperator = async (
  ctx: ExtractCtx,
  call: CallExpression,
  path: string | undefined,
  target: string | undefined,
  piped: readonly EffectStep[] | undefined,
  recurse: ExtractRecurse
): Promise<readonly EffectStep[] | undefined> => {
  const { ts } = ctx.bindings.program
  const p = path ?? call.expression.getText()
  const pos = opPosition(call, p)
  const arg = (i: number) => call.arguments[i]
  const data = (i: number) => arg(piped !== undefined ? i : i + 1)
  const base = async () => piped ?? (await recurse.effect(ctx, arg(0)))
  const unknown = (reason: string): readonly EffectStep[] => [opaqueStep(call, `${p}(${reason})`)]
  const named = target === undefined ? {} : { name: target }
  if (childForks.has(p)) {
    const opts = data(0)
    if (opts !== undefined) return unknown("fork options or curried fork")
    return [
      {
        kind: "fork",
        ...(target !== undefined ? { target } : {}),
        scoped: p === "Effect.forkScoped",
        daemon: p === "Effect.forkDaemon" || p === "Effect.forkDetach",
        inner: await base(),
        ...pos,
      },
    ]
  }
  if (p === "Effect.forkIn") {
    const scopeHandle = await refIdentity(ctx, data(0))
    if (scopeHandle === undefined || data(1) !== undefined) return unknown("unresolved or configured target scope")
    return [{ kind: "fork", ...(target !== undefined ? { target } : {}), scoped: true, daemon: false, scopeHandle, inner: await base(), ...pos }]
  }
  if (p === "Fiber.interrupt" || p === "Fiber.join" || p === "Fiber.await") {
    const id = await refIdentity(ctx, arg(0))
    return id === undefined
      ? unknown("unresolved fiber")
      : [{ kind: p === "Fiber.interrupt" ? "interrupt" : "join", target: id, ...(p === "Fiber.await" ? { awaitOnly: true } : {}), ...pos }]
  }
  if (p === "Effect.acquireRelease" || p === "Effect.acquireUseRelease") {
    const acquire = await base()
    const release = await recurse.callback(ctx, data(p === "Effect.acquireUseRelease" ? 1 : 0), "effect")
    const resource = `acquisition@${call.getSourceFile().fileName}:${call.pos}`
    const config = p === "Effect.acquireRelease" ? data(1) : data(2)
    const props = await ctx.bindings.props(config)
    const interruptible = expressionProp(ctx.bindings, props, "interruptible")
    if (config !== undefined && (props === undefined || [...props.keys()].some((key) => key !== "interruptible"))) return unknown("unresolved acquisition options")
    const flag = interruptible === undefined ? undefined : await literalGuard(ctx, interruptible)
    if (interruptible !== undefined && flag?.kind !== "literal") return unknown("dynamic acquisition interruptibility")
    const acquisition: EffectStep = {
      kind: "acquireRelease",
      acquire,
      release,
      hasRelease: true,
      resource,
      ...pos,
      ...(flag?.kind === "literal" ? { interruptibleAcquire: flag.value } : {}),
    }
    if (p === "Effect.acquireRelease") return [acquisition]
    return [{ kind: "scoped", inner: [acquisition, ...(await recurse.callback(ctx, data(0), "effect"))], ...pos }]
  }
  if (p === "Scope.addFinalizer") {
    const scopeHandle = await refIdentity(ctx, arg(0))
    if (scopeHandle === undefined) return unknown("unresolved explicit finalizer Scope")
    return [{ kind: "addFinalizer", scopeHandle, finalizer: await recurse.effect(ctx, arg(1)), ...pos }]
  }
  if (p === "Effect.ensuring" || p === "Effect.onInterrupt" || p === "Effect.addFinalizer") {
    const finalizer =
      p === "Effect.onInterrupt" || p === "Effect.addFinalizer"
        ? await recurse.callback(ctx, p === "Effect.addFinalizer" ? arg(0) : data(0), "effect")
        : await recurse.effect(ctx, data(0))
    if (p === "Effect.addFinalizer") return [{ kind: "addFinalizer", finalizer, ...pos }]
    return [{ kind: p === "Effect.ensuring" ? "ensuring" : "onInterrupt", inner: await base(), finalizer, ...pos }]
  }
  if (p === "Effect.makeSemaphore" || p === "Semaphore.make" || p === "Semaphore.unsafeMake" || p === "Semaphore.makeUnsafe") {
    const permits = await integer(ctx, arg(0))
    return permits !== undefined ? [{ kind: "semaphoreMake", permits, ...named, ...pos }] : unknown("dynamic permits")
  }
  const callee = await ctx.bindings.constValue(call.expression)
  const applying = ts.isCallExpression(callee) ? callee : piped !== undefined ? call : undefined
  if (applying !== undefined) {
    const method = receiverAndMethod(ctx, applying)
    if (method?.method === "withPermits" || method?.method === "withPermit") {
      const name = await refIdentity(ctx, method.receiver)
      const permits = method.method === "withPermit" ? 1 : await integer(ctx, applying.arguments[0], 1)
      return permits !== undefined && name !== undefined
        ? [{ kind: "semaphoreWithPermits", permits, name, inner: piped ?? (await recurse.effect(ctx, arg(0))), ...opPosition(call, `Semaphore.${method.method}`) }]
        : unknown("unresolved semaphore or permits")
    }
  }
  if (p === "Queue.bounded" || p === "Queue.sliding" || p === "Queue.dropping" || p === "Queue.unbounded" || p === "Queue.make") {
    const strategy = p === "Queue.unbounded" ? "unbounded" : p === "Queue.dropping" ? "dropping" : p === "Queue.sliding" ? "sliding" : "bounded"
    const cap = await integer(ctx, arg(0), 1)
    return strategy === "unbounded"
      ? [{ kind: "queueMake", strategy, ...named, ...pos }]
      : cap !== undefined && p !== "Queue.make"
        ? [{ kind: "queueMake", strategy, capacity: cap, ...named, ...pos }]
        : unknown("dynamic queue strategy or capacity")
  }
  if (p === "Queue.offer" || p === "Queue.take" || p === "Queue.shutdown") {
    const name = await refIdentity(ctx, arg(0))
    return name === undefined ? unknown("unresolved queue") : [{ kind: "queueOp", action: p === "Queue.offer" ? "offer" : p === "Queue.take" ? "take" : "shutdown", name, ...pos }]
  }
  if (p === "Deferred.make") return [{ kind: "deferredMake", ...named, ...pos }]
  if (p === "Deferred.succeed" || p === "Deferred.fail" || p === "Deferred.await" || p === "Deferred.interrupt") {
    const name = await refIdentity(ctx, arg(0))
    const action = p === "Deferred.succeed" ? "succeed" : p === "Deferred.fail" ? "fail" : p === "Deferred.await" ? "await" : "interrupt"
    const errorTag = await itemError(ctx, arg(1))
    return name === undefined ? unknown("unresolved deferred") : [{ kind: "deferredOp", name, action, ...(errorTag !== undefined ? { errorTag } : {}), ...pos }]
  }
  if (p === "Ref.make") return [{ kind: "refMake", primitive: await primitiveLiteral(ctx, arg(0)), ...named, ...pos }]
  if (p === "Ref.get" || p === "Ref.set" || p === "Ref.update" || p === "Ref.modify" || p === "Ref.getAndUpdate" || p === "Ref.updateAndGet") {
    const name = await refIdentity(ctx, arg(0))
    if (name === undefined) return unknown("unresolved Ref")
    const action = p === "Ref.get" ? "get" : p === "Ref.set" ? "set" : p === "Ref.modify" ? "modify" : "update"
    const assigned = arg(1)
    const snapshotExpression = assigned === undefined || action !== "set" ? undefined : await snapshotPrimitiveExpression(ctx, assigned)
    const reads = snapshotExpression ?? (assigned === undefined || action !== "set" ? [] : await snapshotReads(ctx, assigned))
    if (action === "set" && assigned !== undefined && snapshotExpression === undefined && !(await simpleValue(ctx, assigned))) {
      return unknown("opaque Ref.set expression")
    }
    let writesPrimitive = action === "set" && (snapshotExpression !== undefined || (await primitiveLiteral(ctx, assigned)))
    if (action === "update" || action === "modify") {
      const callback = arg(1)
      const fn = callback === undefined ? undefined : await ctx.bindings.functionOf(callback)
      if (fn?.body === undefined || ts.isBlock(fn.body) || !(await simpleValue(ctx, fn.body))) return unknown("opaque Ref callback")
      const actual = await ctx.bindings.constValue(fn.body)
      const result = action === "modify" && ts.isArrayLiteralExpression(actual) ? actual.elements[1] : actual
      const parameter = fn.parameters[0]?.name
      const same = result !== undefined && parameter !== undefined && ts.isIdentifier(result) && (await ctx.bindings.identity(result)) === (await ctx.bindings.identity(parameter))
      writesPrimitive =
        same || (await primitiveLiteral(ctx, result)) || (result !== undefined && ts.isBinaryExpression(result) && binaryPrimitiveTypes.has(result.operatorToken.getText()))
    }
    return [
      {
        kind: "refOp",
        action,
        name,
        atomic: action !== "set" && action !== "get",
        ...(reads.length > 0 ? { fromReads: reads } : {}),
        ...(action === "set" ? { readsPrimitive: snapshotExpression !== undefined } : {}),
        ...(action !== "get" ? { writesPrimitive } : {}),
        ...(target !== undefined ? { result: target } : {}),
        ...pos,
      },
    ]
  }
  if (p === "Effect.race" || p === "Effect.raceFirst" || p === "Effect.raceAll" || p === "Effect.all") {
    const all = p === "Effect.all"
    const list = all || p === "Effect.raceAll" ? await arrayElements(ctx, arg(0)) : [...call.arguments]
    const conc = all ? await concurrency(ctx, arg(1)) : "unbounded"
    const options = arg(1) === undefined ? undefined : await ctx.bindings.props(arg(1))
    if (list === undefined || conc === undefined || (all && options !== undefined && [...options.keys()].some((k) => k !== "concurrency")))
      return unknown("opaque branches, concurrency, or result mode")
    return [
      {
        kind: all ? "all" : "race",
        branches: await mapAsync(list, async (expr) => await recurse.effect(ctx, expr)),
        concurrency: conc,
        settle: p === "Effect.raceFirst" ? "first" : "success",
        ...pos,
      },
    ]
  }
  if (p === "Effect.flatMap" || p === "Effect.andThen" || p === "Effect.tap" || p === "Effect.map" || p === "Effect.as" || p === "Effect.asVoid") {
    if (p === "Effect.as") return await base()
    if (p === "Effect.asVoid") return clearVoidBoolean(await base())
    if (p === "Effect.map") {
      const callback = data(0)
      const fn = callback === undefined ? undefined : await ctx.bindings.functionOf(callback)
      return fn?.body !== undefined && !ts.isBlock(fn.body) && (await simpleValue(ctx, fn.body)) ? await base() : [...(await base()), ...unknown("opaque map callback")]
    }
    const callback = data(0)
    const input = await base()
    const last = input.at(-1)
    const fn = callback === undefined ? undefined : await ctx.bindings.functionOf(callback)
    const param = fn?.parameters[0]?.name
    const id = param === undefined ? undefined : await ctx.bindings.identity(param)
    const next =
      id !== undefined && last?.kind === "effectValue" && last.booleanResult !== undefined
        ? { ...ctx, guardValues: new Map([...(ctx.guardValues ?? []), [id, last.booleanResult]]) }
        : ctx
    const more = callback !== undefined && fn === undefined && p === "Effect.andThen" ? await recurse.effect(ctx, callback) : await recurse.callback(next, callback, "effect")
    return [...input, ...more]
  }
  if (p === "Effect.catchTag" || p === "Effect.catchTags" || p === "Effect.catchAll" || p === "Effect.catch") {
    return await handler(ctx, call, await base(), piped !== undefined, p, recurse)
  }
  if (p === "Effect.fail") {
    const { tag, unresolvedExternalError } = await resolveErrorTag(ctx, arg(0))
    return [{ kind: "fail", ...(tag !== undefined ? { tag } : {}), ...(unresolvedExternalError !== undefined ? { unresolvedExternalError } : {}), ...pos }]
  }
  if (p === "Effect.service" || p === "Effect.contextWithService") {
    const tag = await ctx.bindings.tag(arg(0))
    return tag !== undefined && p === "Effect.service" ? [{ kind: "serviceRequire", service: tag, ...pos }] : unknown("unresolved service lookup")
  }
  if (p === "Effect.sync") return await recurse.callback(ctx, arg(0), "sync")
  if (p === "Effect.suspend") return await recurse.callback(ctx, arg(0), "effect")
  if (p === "Effect.succeed" || p === "Effect.void" || p === "Effect.unit" || p === "Effect.yieldNow") {
    const input = arg(0)
    const bool = input === undefined ? undefined : await literalGuard(ctx, input)
    return input === undefined || (await simpleValue(ctx, input))
      ? [{ kind: "effectValue", ...(bool !== undefined ? { booleanResult: bool } : {}), ...pos }]
      : unknown("opaque eager expression")
  }
  return undefined
}

const primitiveLiteral = async (ctx: ExtractCtx, input: Expression | undefined): Promise<boolean> => {
  if (input === undefined) return false
  const { ts } = ctx.bindings.program
  const value = await ctx.bindings.constValue(input)
  return (
    ts.isNumericLiteral(value) ||
    ts.isStringLiteralLike(value) ||
    value.kind === ts.SyntaxKind.TrueKeyword ||
    value.kind === ts.SyntaxKind.FalseKeyword ||
    value.kind === ts.SyntaxKind.NullKeyword
  )
}

const binaryPrimitiveTypes = new Set(["+", "-", "*", "/", "%", "**", "&", "|", "^", ">>>", "<<", ">>", "===", "!==", "<", ">", "<=", ">="])

const snapshotReads = async (ctx: ExtractCtx, expression: Expression, seen = new Set<Expression>()): Promise<readonly string[]> => {
  const { ts } = ctx.bindings.program
  const v = await ctx.bindings.constValue(expression)
  if (seen.has(expression)) return []
  seen.add(expression)
  const ref = ts.isIdentifier(expression) ? await ctx.bindings.bindingIdentity(expression) : undefined
  if (ref !== undefined && ctx.reads.has(ref)) return [ref]
  if (ts.isBinaryExpression(v) && binaryPrimitiveTypes.has(v.operatorToken.getText())) {
    return [...new Set([...(await snapshotReads(ctx, v.left, new Set(seen))), ...(await snapshotReads(ctx, v.right, new Set(seen)))])]
  }
  return []
}

/**
 * Validate the JS expression skeleton. The interpreter separately checks that
 * every reaching Ref snapshot actually contains a primitive before applying it.
 */
export const snapshotPrimitiveExpression = async (ctx: ExtractCtx, expression: Expression, seen = new Set<Expression>()): Promise<readonly string[] | undefined> => {
  const { ts } = ctx.bindings.program
  if (seen.has(expression)) return undefined
  seen.add(expression)
  const ref = ts.isIdentifier(expression) ? await ctx.bindings.bindingIdentity(expression) : undefined
  if (ref !== undefined && ctx.reads.has(ref)) return [ref]
  const v = await ctx.bindings.constValue(expression)
  if (!ts.isBinaryExpression(v) || !binaryPrimitiveTypes.has(v.operatorToken.getText())) return (await primitiveLiteral(ctx, v)) ? [] : undefined
  const left = await snapshotPrimitiveExpression(ctx, v.left, new Set(seen))
  const right = await snapshotPrimitiveExpression(ctx, v.right, new Set(seen))
  return left === undefined || right === undefined ? undefined : [...new Set([...left, ...right])]
}

export const simpleValue = async (ctx: ExtractCtx, expression: Expression): Promise<boolean> => {
  const { ts, checker } = ctx.bindings.program
  const expr = await ctx.bindings.constValue(expression)
  if (
    ts.isLiteralExpression(expr) ||
    ts.isIdentifier(expr) ||
    expr.kind === ts.SyntaxKind.TrueKeyword ||
    expr.kind === ts.SyntaxKind.FalseKeyword ||
    expr.kind === ts.SyntaxKind.NullKeyword
  )
    return true
  if (ts.isCallExpression(expr) && ts.isPropertyAccessExpression(expr.expression)) {
    const owner = await ctx.bindings.constValue(expr.expression.expression)
    return (
      ts.isCallExpression(owner) &&
      (await ctx.bindings.path(owner.expression)) === "UI.UiSchema.TaggedEnum" &&
      (await ctx.bindings.props(owner.arguments[0]))?.has(expr.expression.name.text) === true &&
      (await everyAsync(expr.arguments, async (part) => await simpleValue(ctx, part)))
    )
  }
  if (ts.isBinaryExpression(expr)) {
    const flags = ts.TypeFlags.NumberLike | ts.TypeFlags.BooleanLike | ts.TypeFlags.StringLike
    return (
      ((await checker.getTypeAtLocation(expr.left)).flags & flags) !== 0 &&
      ((await checker.getTypeAtLocation(expr.right)).flags & flags) !== 0 &&
      expr.operatorToken.kind >= ts.SyntaxKind.FirstBinaryOperator &&
      expr.operatorToken.kind < ts.SyntaxKind.FirstAssignment &&
      (await simpleValue(ctx, expr.left)) &&
      (await simpleValue(ctx, expr.right))
    )
  }
  if (ts.isObjectLiteralExpression(expr))
    return await everyAsync(expr.properties, async (p) => ts.isPropertyAssignment(p) && !ts.isComputedPropertyName(p.name) && (await simpleValue(ctx, p.initializer)))
  if (ts.isArrayLiteralExpression(expr)) return await everyAsync(expr.elements, async (e) => !ts.isSpreadElement(e) && (await simpleValue(ctx, e)))
  return false
}

const handler = async (ctx: ExtractCtx, call: CallExpression, inner: readonly EffectStep[], piped: boolean, p: string, recurse: ExtractRecurse): Promise<readonly EffectStep[]> => {
  const i = piped ? 0 : 1
  const pos = opPosition(call, p)
  if (p.endsWith(".catchTags")) {
    const props = await ctx.bindings.props(call.arguments[i])
    if (props === undefined || props.has("orElse")) return [opaqueStep(call, `${p}(dynamic handlers)`)]
    return [{ kind: "recover", inner, handlers: await mapAsync([...props], async ([tag, fn]) => ({ tag, steps: await recurse.callback(ctx, fn, "effect") })), ...pos }]
  }
  if (p.endsWith(".catchTag")) {
    const tag = await ctx.bindings.key(call.arguments[i])
    const members = tag === undefined ? await arrayElements(ctx, call.arguments[i]) : undefined
    const tags = tag !== undefined ? [tag] : members && (await mapAsync(members, ctx.bindings.key))
    if (tags === undefined || tags.some((t) => t === undefined)) return [opaqueStep(call, `${p}(dynamic tags)`)]
    return [
      {
        kind: "recover",
        inner,
        handlers: await mapAsync(tags, async (t) => ({ ...(t !== undefined ? { tag: t } : {}), steps: await recurse.callback(ctx, call.arguments[i + 1], "effect") })),
        ...pos,
      },
    ]
  }
  return [{ kind: "recover", inner, handlers: [{ steps: await recurse.callback(ctx, call.arguments[i], "effect") }], ...pos }]
}

export const extractStreamOperator = async (
  ctx: ExtractCtx,
  call: CallExpression,
  p: string,
  piped: readonly EffectStep[] | undefined,
  recurse: ExtractRecurse
): Promise<readonly EffectStep[]> => {
  const { ts } = ctx.bindings.program
  const method = p.slice("Stream.".length)
  const pos = opPosition(call, p)
  const data = (i: number) => call.arguments[piped !== undefined ? i : i + 1]
  const source = async () => piped ?? (await recurse.effect(ctx, call.arguments[0]))
  const unknown = (reason: string): readonly EffectStep[] => [opaqueStep(call, `${p}(${reason})`)]
  if (method === "fromIterable" || method === "fromArray" || method === "make") {
    const values = method === "make" ? call.arguments : await arrayElements(ctx, call.arguments[0])
    return values !== undefined && (await everyAsync(values, async (value) => await simpleValue(ctx, value)))
      ? [{ kind: "streamSource", sourceKind: "iterable", count: values.length, ...pos }]
      : unknown("unresolved iterator or eager elements")
  }
  if (method === "succeed" || method === "fromEffect" || method === "fromEffectDrain") {
    return [
      {
        kind: "streamSource",
        sourceKind: "effect",
        count: method === "fromEffectDrain" ? 0 : 1,
        inner: method === "succeed" ? [] : await recurse.effect(ctx, call.arguments[0]),
        ...pos,
      },
    ]
  }
  if (method === "fromEventListener" || method === "fromReadableStream" || method === "fromPubSub" || method === "fromQueue") {
    const kind = method === "fromEventListener" ? "eventListener" : method === "fromReadableStream" ? "readableStream" : method === "fromPubSub" ? "pubSub" : "queue"
    const options = await ctx.bindings.props(call.arguments[2])
    const cap = await integer(ctx, expressionProp(ctx.bindings, options, "bufferSize"), 1)
    if (kind === "eventListener" && call.arguments[0] === undefined) return unknown("missing EventTarget")
    const failError = kind === "readableStream" ? await resolveStreamSourceError(ctx, (await ctx.bindings.props(call.arguments[0]))?.get("onError")) : undefined
    return [
      {
        kind: "streamSource",
        sourceKind: kind,
        ...(cap !== undefined ? { capacity: cap } : {}),
        ...(kind === "readableStream" ? { mayFail: true, ...(failError !== undefined ? { failError } : {}) } : {}),
        ...pos,
      },
    ]
  }
  if (method === "async" || method === "asyncScoped" || method === "asyncEffect" || method === "asyncPush" || method === "callback") {
    const fn = call.arguments[0]
    const resolved = fn === undefined ? undefined : await ctx.bindings.functionOf(fn)
    const empty = resolved?.body !== undefined && ts.isBlock(resolved.body) && resolved.body.statements.length === 0
    const inner = empty ? [] : method === "async" ? await recurse.callback(ctx, fn, "sync") : await recurse.callback(ctx, fn, "effect")
    return [{ kind: "streamSource", sourceKind: "async", inner, ...pos }]
  }
  if (method === "buffer" || method === "bufferUnbounded" || method === "bufferSliding" || method === "bufferDropping") {
    const option = data(0)
    const props = await ctx.bindings.props(option)
    const raw = expressionProp(ctx.bindings, props, "capacity")
    const strategyValue = await ctx.bindings.key(expressionProp(ctx.bindings, props, "strategy"))
    const cap = await integer(ctx, raw ?? option, 1)
    const strategy =
      method === "bufferUnbounded" || (await ctx.bindings.key(raw)) === "unbounded"
        ? "unbounded"
        : method === "bufferSliding" || strategyValue === "sliding"
          ? "sliding"
          : method === "bufferDropping" || strategyValue === "dropping"
            ? "dropping"
            : "bounded"
    if (strategy !== "unbounded" && cap === undefined) return unknown("dynamic buffer capacity")
    return [...(await source()), { kind: "streamBuffer", strategy, ...(cap !== undefined ? { capacity: cap } : {}), ...pos }]
  }
  if (method === "ensuring") return [{ kind: "ensuring", inner: await source(), finalizer: await recurse.effect(ctx, data(0)), ...pos }]
  if (method === "finalizer") return [{ kind: "addFinalizer", finalizer: await recurse.effect(ctx, call.arguments[0]), ...pos }]
  if (method === "acquireRelease")
    return [
      {
        kind: "acquireRelease",
        resource: `stream-resource:${call.pos}`,
        hasRelease: true,
        acquire: await recurse.effect(ctx, call.arguments[0]),
        release: await recurse.callback(ctx, call.arguments[1], "effect"),
        ...pos,
      },
    ]
  if (method === "interruptWhen") return [...(await source()), { kind: "streamInterruptWhen", inner: await recurse.effect(ctx, data(0)), ...pos }]
  if (method === "runDrain" || method === "runCollect" || method === "runForEach" || method === "runForEachScoped") {
    const consumer = method === "runForEach" || method === "runForEachScoped" ? await recurse.callback(ctx, data(0), "effect") : undefined
    return [
      {
        kind: "streamRun",
        mode: method === "runDrain" ? "drain" : method === "runCollect" ? "collect" : "forEach",
        stream: await source(),
        ...(consumer !== undefined ? { consumer } : {}),
        ...pos,
      },
    ]
  }
  if (method === "switchMap" || method === "flatMap" || method === "mapEffect") {
    const parallel = await concurrency(ctx, data(1))
    if (parallel === undefined) return unknown("dynamic mapping concurrency")
    return [
      ...(await source()),
      {
        kind: method === "switchMap" ? "switchMap" : method === "flatMap" ? "flatMap" : "map",
        inner: await recurse.callback(ctx, data(0), "effect"),
        concurrency: parallel,
        ...pos,
      },
    ]
  }
  if (method === "map" || method === "filter") {
    const arg = data(0)
    const fn = arg === undefined ? undefined : await ctx.bindings.functionOf(arg)
    if (fn?.body === undefined || ts.isBlock(fn.body) || !(await simpleValue(ctx, fn.body))) return [...(await source()), ...unknown("opaque JavaScript transform")]
    const pred = await literalGuard(ctx, fn.body)
    return method === "map"
      ? await source()
      : [...(await source()), { kind: "streamTransform", transform: "filter", ...(pred?.kind === "literal" ? { retain: pred.value } : {}), ...pos }]
  }
  if (method === "take") {
    const limit = await integer(ctx, data(0))
    return limit === undefined ? unknown("dynamic take limit") : [...(await source()), { kind: "streamTransform", transform: "take", limit, ...pos }]
  }
  if (method === "changes") return [...(await source()), { kind: "streamTransform", transform: "changes", ...pos }]
  if (method === "catchAll" || method === "catch" || method === "catchTag" || method === "catchTags")
    return await handler(ctx, call, await source(), piped !== undefined, p, recurse)
  if (method === "fail") {
    const { tag, unresolvedExternalError } = await resolveErrorTag(ctx, call.arguments[0])
    return [{ kind: "fail", ...(tag !== undefined ? { tag } : {}), ...(unresolvedExternalError !== undefined ? { unresolvedExternalError } : {}), ...pos }]
  }
  if (method === "pipeThroughChannel") {
    const upstream = await source()
    const ch = data(0)
    const chExpr = ch === undefined ? undefined : await ctx.bindings.constValue(ch)
    const chCall = chExpr !== undefined && ts.isCallExpression(chExpr) ? chExpr : undefined
    const chPath = chCall !== undefined ? await ctx.bindings.path(chCall.expression) : chExpr !== undefined ? await ctx.bindings.path(chExpr) : undefined
    if (chPath === "Channel.identity") return upstream
    if (chPath === "Channel.fail" && chCall !== undefined) {
      const { tag, unresolvedExternalError } = await resolveErrorTag(ctx, chCall.arguments[0])
      return [...upstream, { kind: "fail", ...(tag !== undefined ? { tag } : {}), ...(unresolvedExternalError !== undefined ? { unresolvedExternalError } : {}), ...pos }]
    }
    return [...upstream, ...unknown("unresolved channel")]
  }
  return unknown("unsupported Stream operator")
}
