import type { CallExpression, Expression } from "typescript"
import { expressionProp } from "./bindings"
import {
  arrayElements,
  concurrency,
  integer,
  itemError,
  literalGuard,
  opaqueStep,
  opPosition,
  receiverAndMethod,
  refIdentity,
  type ExtractCtx,
  type ExtractRecurse,
} from "./extract-helpers"
import type { EffectStep } from "./ir"

const childForks = new Set(["Effect.fork", "Effect.forkChild", "Effect.forkScoped", "Effect.forkDaemon", "Effect.forkDetach"])

export const extractOperator = (
  ctx: ExtractCtx,
  call: CallExpression,
  path: string | undefined,
  target: string | undefined,
  piped: readonly EffectStep[] | undefined,
  recurse: ExtractRecurse
): readonly EffectStep[] | undefined => {
  const { ts } = ctx.bindings.program
  const p = path ?? call.expression.getText()
  const pos = opPosition(call, p)
  const arg = (i: number) => call.arguments[i]
  const data = (i: number) => arg(piped !== undefined ? i : i + 1)
  const base = () => piped ?? recurse.effect(ctx, arg(0))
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
        inner: base(),
        ...pos,
      },
    ]
  }
  if (p === "Effect.forkIn") {
    const scopeHandle = refIdentity(ctx, data(0))
    if (scopeHandle === undefined || data(1) !== undefined) return unknown("unresolved or configured target scope")
    return [{ kind: "fork", ...(target !== undefined ? { target } : {}), scoped: true, daemon: false, scopeHandle, inner: base(), ...pos }]
  }
  if (p === "Fiber.interrupt" || p === "Fiber.join" || p === "Fiber.await") {
    const id = refIdentity(ctx, arg(0))
    return id === undefined
      ? unknown("unresolved fiber")
      : [{ kind: p === "Fiber.interrupt" ? "interrupt" : "join", target: id, ...(p === "Fiber.await" ? { awaitOnly: true } : {}), ...pos }]
  }
  if (p === "Effect.acquireRelease" || p === "Effect.acquireUseRelease") {
    const acquire = base()
    const release = recurse.callback(ctx, data(p === "Effect.acquireUseRelease" ? 1 : 0), "effect")
    const resource = `acquisition@${call.getSourceFile().fileName}:${call.pos}`
    const config = p === "Effect.acquireRelease" ? data(1) : data(2)
    const props = ctx.bindings.props(config)
    const interruptible = expressionProp(ctx.bindings, props, "interruptible")
    if (config !== undefined && (props === undefined || [...props.keys()].some((key) => key !== "interruptible"))) return unknown("unresolved acquisition options")
    const flag = interruptible === undefined ? undefined : literalGuard(ctx, interruptible)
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
    return [{ kind: "scoped", inner: [acquisition, ...recurse.callback(ctx, data(0), "effect")], ...pos }]
  }
  if (p === "Scope.addFinalizer") {
    const scopeHandle = refIdentity(ctx, arg(0))
    if (scopeHandle === undefined) return unknown("unresolved explicit finalizer Scope")
    return [{ kind: "addFinalizer", scopeHandle, finalizer: recurse.effect(ctx, arg(1)), ...pos }]
  }
  if (p === "Effect.ensuring" || p === "Effect.onInterrupt" || p === "Effect.addFinalizer") {
    const finalizer =
      p === "Effect.onInterrupt" || p === "Effect.addFinalizer" ? recurse.callback(ctx, p === "Effect.addFinalizer" ? arg(0) : data(0), "effect") : recurse.effect(ctx, data(0))
    if (p === "Effect.addFinalizer") return [{ kind: "addFinalizer", finalizer, ...pos }]
    return [{ kind: p === "Effect.ensuring" ? "ensuring" : "onInterrupt", inner: base(), finalizer, ...pos }]
  }
  if (p === "Effect.makeSemaphore" || p === "Semaphore.make" || p === "Semaphore.unsafeMake" || p === "Semaphore.makeUnsafe") {
    const permits = integer(ctx, arg(0))
    return permits !== undefined ? [{ kind: "semaphoreMake", permits, ...named, ...pos }] : unknown("dynamic permits")
  }
  const callee = ctx.bindings.constValue(call.expression)
  const applying = ts.isCallExpression(callee) ? callee : piped !== undefined ? call : undefined
  if (applying !== undefined) {
    const method = receiverAndMethod(ctx, applying)
    if (method?.method === "withPermits" || method?.method === "withPermit") {
      const name = refIdentity(ctx, method.receiver)
      const permits = method.method === "withPermit" ? 1 : integer(ctx, applying.arguments[0], 1)
      return permits !== undefined && name !== undefined
        ? [{ kind: "semaphoreWithPermits", permits, name, inner: piped ?? recurse.effect(ctx, arg(0)), ...opPosition(call, `Semaphore.${method.method}`) }]
        : unknown("unresolved semaphore or permits")
    }
  }
  if (p === "Queue.bounded" || p === "Queue.sliding" || p === "Queue.dropping" || p === "Queue.unbounded" || p === "Queue.make") {
    const strategy = p === "Queue.unbounded" ? "unbounded" : p === "Queue.dropping" ? "dropping" : p === "Queue.sliding" ? "sliding" : "bounded"
    const cap = integer(ctx, arg(0), 1)
    return strategy === "unbounded"
      ? [{ kind: "queueMake", strategy, ...named, ...pos }]
      : cap !== undefined && p !== "Queue.make"
        ? [{ kind: "queueMake", strategy, capacity: cap, ...named, ...pos }]
        : unknown("dynamic queue strategy or capacity")
  }
  if (p === "Queue.offer" || p === "Queue.take" || p === "Queue.shutdown") {
    const name = refIdentity(ctx, arg(0))
    return name === undefined ? unknown("unresolved queue") : [{ kind: "queueOp", action: p === "Queue.offer" ? "offer" : p === "Queue.take" ? "take" : "shutdown", name, ...pos }]
  }
  if (p === "Deferred.make") return [{ kind: "deferredMake", ...named, ...pos }]
  if (p === "Deferred.succeed" || p === "Deferred.fail" || p === "Deferred.await" || p === "Deferred.interrupt") {
    const name = refIdentity(ctx, arg(0))
    const action = p === "Deferred.succeed" ? "succeed" : p === "Deferred.fail" ? "fail" : p === "Deferred.await" ? "await" : "interrupt"
    const errorTag = itemError(ctx, arg(1))
    return name === undefined ? unknown("unresolved deferred") : [{ kind: "deferredOp", name, action, ...(errorTag !== undefined ? { errorTag } : {}), ...pos }]
  }
  if (p === "Ref.make") return [{ kind: "refMake", primitive: primitiveLiteral(ctx, arg(0)), ...named, ...pos }]
  if (p === "Ref.get" || p === "Ref.set" || p === "Ref.update" || p === "Ref.modify" || p === "Ref.getAndUpdate" || p === "Ref.updateAndGet") {
    const name = refIdentity(ctx, arg(0))
    if (name === undefined) return unknown("unresolved Ref")
    const action = p === "Ref.get" ? "get" : p === "Ref.set" ? "set" : p === "Ref.modify" ? "modify" : "update"
    const assigned = arg(1)
    const snapshotExpression = assigned === undefined || action !== "set" ? undefined : snapshotPrimitiveExpression(ctx, assigned)
    const reads = snapshotExpression ?? (assigned === undefined || action !== "set" ? [] : snapshotReads(ctx, assigned))
    if (action === "set" && assigned !== undefined && snapshotExpression === undefined && !simpleValue(ctx, assigned)) {
      return unknown("opaque Ref.set expression")
    }
    let writesPrimitive = action === "set" && (snapshotExpression !== undefined || primitiveLiteral(ctx, assigned))
    if (action === "update" || action === "modify") {
      const callback = arg(1)
      const fn = callback === undefined ? undefined : ctx.bindings.functionOf(callback)
      if (fn?.body === undefined || ts.isBlock(fn.body) || !simpleValue(ctx, fn.body)) return unknown("opaque Ref callback")
      const actual = ctx.bindings.constValue(fn.body)
      const result = action === "modify" && ts.isArrayLiteralExpression(actual) ? actual.elements[1] : actual
      const parameter = fn.parameters[0]?.name
      const same = result !== undefined && parameter !== undefined && ts.isIdentifier(result) && ctx.bindings.identity(result) === ctx.bindings.identity(parameter)
      writesPrimitive = same || primitiveLiteral(ctx, result) || (result !== undefined && ts.isBinaryExpression(result) && binaryPrimitiveTypes.has(result.operatorToken.getText()))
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
    const list = all || p === "Effect.raceAll" ? arrayElements(ctx, arg(0)) : [...call.arguments]
    const conc = all ? concurrency(ctx, arg(1)) : "unbounded"
    const options = arg(1) === undefined ? undefined : ctx.bindings.props(arg(1))
    if (list === undefined || conc === undefined || (all && options !== undefined && [...options.keys()].some((k) => k !== "concurrency")))
      return unknown("opaque branches, concurrency, or result mode")
    return [
      { kind: all ? "all" : "race", branches: list.map((expr) => recurse.effect(ctx, expr)), concurrency: conc, settle: p === "Effect.raceFirst" ? "first" : "success", ...pos },
    ]
  }
  if (p === "Effect.flatMap" || p === "Effect.andThen" || p === "Effect.tap" || p === "Effect.map" || p === "Effect.as") {
    if (p === "Effect.as") return base()
    if (p === "Effect.map") {
      const callback = data(0)
      const fn = callback === undefined ? undefined : ctx.bindings.functionOf(callback)
      return fn?.body !== undefined && !ts.isBlock(fn.body) && simpleValue(ctx, fn.body) ? base() : [...base(), ...unknown("opaque map callback")]
    }
    const callback = data(0)
    const input = base()
    const last = input.at(-1)
    const fn = callback === undefined ? undefined : ctx.bindings.functionOf(callback)
    const param = fn?.parameters[0]?.name
    const id = param === undefined ? undefined : ctx.bindings.identity(param)
    const next =
      id !== undefined && last?.kind === "effectValue" && last.booleanResult !== undefined
        ? { ...ctx, guardValues: new Map([...(ctx.guardValues ?? []), [id, last.booleanResult]]) }
        : ctx
    const more = callback !== undefined && fn === undefined && p === "Effect.andThen" ? recurse.effect(ctx, callback) : recurse.callback(next, callback, "effect")
    return [...input, ...more]
  }
  if (p === "Effect.catchTag" || p === "Effect.catchTags" || p === "Effect.catchAll" || p === "Effect.catch") {
    return handler(ctx, call, base(), piped !== undefined, p, recurse)
  }
  if (p === "Effect.fail") {
    const tag = itemError(ctx, arg(0))
    return [{ kind: "fail", ...(tag !== undefined ? { tag } : {}), ...pos }]
  }
  if (p === "Effect.service" || p === "Effect.contextWithService") {
    const tag = ctx.bindings.tag(arg(0))
    return tag !== undefined && p === "Effect.service" ? [{ kind: "serviceRequire", service: tag, ...pos }] : unknown("unresolved service lookup")
  }
  if (p === "Effect.sync") return recurse.callback(ctx, arg(0), "sync")
  if (p === "Effect.suspend") return recurse.callback(ctx, arg(0), "effect")
  if (p === "Effect.succeed" || p === "Effect.void" || p === "Effect.unit" || p === "Effect.yieldNow") {
    const input = arg(0)
    const bool = input === undefined ? undefined : literalGuard(ctx, input)
    return input === undefined || simpleValue(ctx, input)
      ? [{ kind: "effectValue", ...(bool !== undefined ? { booleanResult: bool } : {}), ...pos }]
      : unknown("opaque eager expression")
  }
  return undefined
}

const primitiveLiteral = (ctx: ExtractCtx, input: Expression | undefined): boolean => {
  if (input === undefined) return false
  const { ts } = ctx.bindings.program
  const value = ctx.bindings.constValue(input)
  return (
    ts.isNumericLiteral(value) ||
    ts.isStringLiteralLike(value) ||
    value.kind === ts.SyntaxKind.TrueKeyword ||
    value.kind === ts.SyntaxKind.FalseKeyword ||
    value.kind === ts.SyntaxKind.NullKeyword
  )
}

const binaryPrimitiveTypes = new Set(["+", "-", "*", "/", "%", "**", "&", "|", "^", ">>>", "<<", ">>", "===", "!==", "<", ">", "<=", ">="])

const snapshotReads = (ctx: ExtractCtx, expression: Expression, seen = new Set<Expression>()): readonly string[] => {
  const { ts } = ctx.bindings.program
  const v = ctx.bindings.constValue(expression)
  if (seen.has(expression)) return []
  seen.add(expression)
  const ref = ts.isIdentifier(expression) ? ctx.bindings.bindingIdentity(expression) : undefined
  if (ref !== undefined && ctx.reads.has(ref)) return [ref]
  if (ts.isBinaryExpression(v) && binaryPrimitiveTypes.has(v.operatorToken.getText())) {
    return [...new Set([...snapshotReads(ctx, v.left, new Set(seen)), ...snapshotReads(ctx, v.right, new Set(seen))])]
  }
  return []
}

/**
 * Validate the JS expression skeleton. The interpreter separately checks that
 * every reaching Ref snapshot actually contains a primitive before applying it.
 */
export const snapshotPrimitiveExpression = (ctx: ExtractCtx, expression: Expression, seen = new Set<Expression>()): readonly string[] | undefined => {
  const { ts } = ctx.bindings.program
  if (seen.has(expression)) return undefined
  seen.add(expression)
  const ref = ts.isIdentifier(expression) ? ctx.bindings.bindingIdentity(expression) : undefined
  if (ref !== undefined && ctx.reads.has(ref)) return [ref]
  const v = ctx.bindings.constValue(expression)
  if (!ts.isBinaryExpression(v) || !binaryPrimitiveTypes.has(v.operatorToken.getText())) return primitiveLiteral(ctx, v) ? [] : undefined
  const left = snapshotPrimitiveExpression(ctx, v.left, new Set(seen))
  const right = snapshotPrimitiveExpression(ctx, v.right, new Set(seen))
  return left === undefined || right === undefined ? undefined : [...new Set([...left, ...right])]
}

export const simpleValue = (ctx: ExtractCtx, expression: Expression): boolean => {
  const { ts, checker } = ctx.bindings.program
  const expr = ctx.bindings.constValue(expression)
  if (
    ts.isLiteralExpression(expr) ||
    ts.isIdentifier(expr) ||
    expr.kind === ts.SyntaxKind.TrueKeyword ||
    expr.kind === ts.SyntaxKind.FalseKeyword ||
    expr.kind === ts.SyntaxKind.NullKeyword
  )
    return true
  if (ts.isCallExpression(expr) && ts.isPropertyAccessExpression(expr.expression)) {
    const owner = ctx.bindings.constValue(expr.expression.expression)
    return (
      ts.isCallExpression(owner) &&
      ctx.bindings.path(owner.expression) === "UI.UiSchema.TaggedEnum" &&
      ctx.bindings.props(owner.arguments[0])?.has(expr.expression.name.text) === true &&
      expr.arguments.every((part) => simpleValue(ctx, part))
    )
  }
  if (ts.isBinaryExpression(expr)) {
    const flags = ts.TypeFlags.NumberLike | ts.TypeFlags.BooleanLike | ts.TypeFlags.StringLike
    return (
      (checker.getTypeAtLocation(expr.left).flags & flags) !== 0 &&
      (checker.getTypeAtLocation(expr.right).flags & flags) !== 0 &&
      expr.operatorToken.kind >= ts.SyntaxKind.FirstBinaryOperator &&
      expr.operatorToken.kind < ts.SyntaxKind.FirstAssignment &&
      simpleValue(ctx, expr.left) &&
      simpleValue(ctx, expr.right)
    )
  }
  if (ts.isObjectLiteralExpression(expr)) return expr.properties.every((p) => ts.isPropertyAssignment(p) && !ts.isComputedPropertyName(p.name) && simpleValue(ctx, p.initializer))
  if (ts.isArrayLiteralExpression(expr)) return expr.elements.every((e) => !ts.isSpreadElement(e) && simpleValue(ctx, e))
  return false
}

const handler = (ctx: ExtractCtx, call: CallExpression, inner: readonly EffectStep[], piped: boolean, p: string, recurse: ExtractRecurse): readonly EffectStep[] => {
  const i = piped ? 0 : 1
  const pos = opPosition(call, p)
  if (p.endsWith(".catchTags")) {
    const props = ctx.bindings.props(call.arguments[i])
    if (props === undefined || props.has("orElse")) return [opaqueStep(call, `${p}(dynamic handlers)`)]
    return [{ kind: "recover", inner, handlers: [...props].map(([tag, fn]) => ({ tag, steps: recurse.callback(ctx, fn, "effect") })), ...pos }]
  }
  if (p.endsWith(".catchTag")) {
    const tag = ctx.bindings.key(call.arguments[i])
    const tags = tag !== undefined ? [tag] : arrayElements(ctx, call.arguments[i])?.map(ctx.bindings.key)
    if (tags === undefined || tags.some((t) => t === undefined)) return [opaqueStep(call, `${p}(dynamic tags)`)]
    return [
      { kind: "recover", inner, handlers: tags.map((t) => ({ ...(t !== undefined ? { tag: t } : {}), steps: recurse.callback(ctx, call.arguments[i + 1], "effect") })), ...pos },
    ]
  }
  return [{ kind: "recover", inner, handlers: [{ steps: recurse.callback(ctx, call.arguments[i], "effect") }], ...pos }]
}

export const extractStreamOperator = (
  ctx: ExtractCtx,
  call: CallExpression,
  p: string,
  piped: readonly EffectStep[] | undefined,
  recurse: ExtractRecurse
): readonly EffectStep[] => {
  const { ts } = ctx.bindings.program
  const method = p.slice("Stream.".length)
  const pos = opPosition(call, p)
  const data = (i: number) => call.arguments[piped !== undefined ? i : i + 1]
  const source = () => piped ?? recurse.effect(ctx, call.arguments[0])
  const unknown = (reason: string): readonly EffectStep[] => [opaqueStep(call, `${p}(${reason})`)]
  if (method === "fromIterable" || method === "fromArray" || method === "make") {
    const values = method === "make" ? call.arguments : arrayElements(ctx, call.arguments[0])
    return values !== undefined && values.every((value) => simpleValue(ctx, value))
      ? [{ kind: "streamSource", sourceKind: "iterable", count: values.length, ...pos }]
      : unknown("unresolved iterator or eager elements")
  }
  if (method === "succeed" || method === "fromEffect" || method === "fromEffectDrain") {
    return [
      {
        kind: "streamSource",
        sourceKind: "effect",
        count: method === "fromEffectDrain" ? 0 : 1,
        inner: method === "succeed" ? [] : recurse.effect(ctx, call.arguments[0]),
        ...pos,
      },
    ]
  }
  if (method === "fromEventListener" || method === "fromReadableStream" || method === "fromPubSub" || method === "fromQueue") {
    const kind = method === "fromEventListener" ? "eventListener" : method === "fromReadableStream" ? "readableStream" : method === "fromPubSub" ? "pubSub" : "queue"
    const options = ctx.bindings.props(call.arguments[2])
    const cap = integer(ctx, expressionProp(ctx.bindings, options, "bufferSize"), 1)
    if (kind === "eventListener" && call.arguments[0] === undefined) return unknown("missing EventTarget")
    return [{ kind: "streamSource", sourceKind: kind, ...(cap !== undefined ? { capacity: cap } : {}), mayFail: kind === "readableStream", ...pos }]
  }
  if (method === "async" || method === "asyncScoped" || method === "asyncEffect" || method === "asyncPush" || method === "callback") {
    const fn = call.arguments[0]
    const resolved = fn === undefined ? undefined : ctx.bindings.functionOf(fn)
    const empty = resolved?.body !== undefined && ts.isBlock(resolved.body) && resolved.body.statements.length === 0
    const inner = empty ? [] : method === "async" ? recurse.callback(ctx, fn, "sync") : recurse.callback(ctx, fn, "effect")
    return [{ kind: "streamSource", sourceKind: "async", inner, ...pos }]
  }
  if (method === "buffer" || method === "bufferUnbounded" || method === "bufferSliding" || method === "bufferDropping") {
    const option = data(0)
    const props = ctx.bindings.props(option)
    const raw = expressionProp(ctx.bindings, props, "capacity")
    const strategyValue = ctx.bindings.key(expressionProp(ctx.bindings, props, "strategy"))
    const cap = integer(ctx, raw ?? option, 1)
    const strategy =
      method === "bufferUnbounded" || ctx.bindings.key(raw) === "unbounded"
        ? "unbounded"
        : method === "bufferSliding" || strategyValue === "sliding"
          ? "sliding"
          : method === "bufferDropping" || strategyValue === "dropping"
            ? "dropping"
            : "bounded"
    if (strategy !== "unbounded" && cap === undefined) return unknown("dynamic buffer capacity")
    return [...source(), { kind: "streamBuffer", strategy, ...(cap !== undefined ? { capacity: cap } : {}), ...pos }]
  }
  if (method === "ensuring") return [{ kind: "ensuring", inner: source(), finalizer: recurse.effect(ctx, data(0)), ...pos }]
  if (method === "finalizer") return [{ kind: "addFinalizer", finalizer: recurse.effect(ctx, call.arguments[0]), ...pos }]
  if (method === "acquireRelease")
    return [
      {
        kind: "acquireRelease",
        resource: `stream-resource:${call.pos}`,
        hasRelease: true,
        acquire: recurse.effect(ctx, call.arguments[0]),
        release: recurse.callback(ctx, call.arguments[1], "effect"),
        ...pos,
      },
    ]
  if (method === "interruptWhen") return [...source(), { kind: "streamInterruptWhen", inner: recurse.effect(ctx, data(0)), ...pos }]
  if (method === "runDrain" || method === "runCollect" || method === "runForEach" || method === "runForEachScoped") {
    const consumer = method === "runForEach" || method === "runForEachScoped" ? recurse.callback(ctx, data(0), "effect") : undefined
    return [
      {
        kind: "streamRun",
        mode: method === "runDrain" ? "drain" : method === "runCollect" ? "collect" : "forEach",
        stream: source(),
        ...(consumer !== undefined ? { consumer } : {}),
        ...pos,
      },
    ]
  }
  if (method === "switchMap" || method === "flatMap" || method === "mapEffect") {
    const parallel = concurrency(ctx, data(1))
    if (parallel === undefined) return unknown("dynamic mapping concurrency")
    return [
      ...source(),
      { kind: method === "switchMap" ? "switchMap" : method === "flatMap" ? "flatMap" : "map", inner: recurse.callback(ctx, data(0), "effect"), concurrency: parallel, ...pos },
    ]
  }
  if (method === "map" || method === "filter") {
    const arg = data(0)
    const fn = arg === undefined ? undefined : ctx.bindings.functionOf(arg)
    if (fn?.body === undefined || ts.isBlock(fn.body) || !simpleValue(ctx, fn.body)) return [...source(), ...unknown("opaque JavaScript transform")]
    const pred = literalGuard(ctx, fn.body)
    return method === "map" ? source() : [...source(), { kind: "streamTransform", transform: "filter", ...(pred?.kind === "literal" ? { retain: pred.value } : {}), ...pos }]
  }
  if (method === "take") {
    const limit = integer(ctx, data(0))
    return limit === undefined ? unknown("dynamic take limit") : [...source(), { kind: "streamTransform", transform: "take", limit, ...pos }]
  }
  if (method === "changes") return [...source(), { kind: "streamTransform", transform: "changes", ...pos }]
  if (method === "catchAll" || method === "catch" || method === "catchTag" || method === "catchTags") return handler(ctx, call, source(), piped !== undefined, p, recurse)
  if (method === "fail") {
    const tag = itemError(ctx, call.arguments[0])
    return [{ kind: "fail", ...(tag !== undefined ? { tag } : {}), ...pos }]
  }
  return unknown("unsupported Stream operator")
}
