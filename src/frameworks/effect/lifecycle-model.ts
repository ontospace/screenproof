import { heritageExpression } from "../../lang/ts"
import type { Expression, FunctionLikeDeclaration, Node } from "../../lang/ts"
import type { Statechart, Transition } from "../../statechart/types"
import type { EffectBindings } from "./bindings"
import { expressionProp } from "./bindings"
import { integer } from "./extract-helpers"
import { rootContext } from "./extract"
import { safeEffectIdent } from "./lower"
import type { EffectUiDefinition } from "./ui-extract"

import { DEFAULT_ROLES, type StreamLifecycleModel } from "../../effect/lifecycle"
export * from "../../effect/lifecycle"

interface TagFlow {
  readonly action: "retry" | "terminal" | "resume" | "close"
  readonly waiting: boolean
}

interface LifecycleLayer {
  readonly operators: readonly StreamOp[]
}
type Test = (tag: string) => boolean
type StreamOp =
  | { readonly kind: "mark"; readonly tag?: string; readonly predicate?: Test }
  | { readonly kind: "retry"; readonly accepts: Test }
  | { readonly kind: "catch"; readonly tag?: string; readonly empty: boolean }
  | { readonly kind: "identity" }

const returnedValue = async (b: EffectBindings, input: Expression | FunctionLikeDeclaration | undefined): Promise<Expression | undefined> => {
  if (input === undefined) return undefined
  const { ts } = b.program
  const fn = ts.isMethodDeclaration(input) ? input : await b.functionOf(input as Expression)
  if (fn?.body === undefined) return undefined
  if (!ts.isBlock(fn.body)) return fn.body
  if (fn.body.statements.length !== 1) return undefined
  const result = fn.body.statements[0]
  return result !== undefined && ts.isReturnStatement(result) ? result.expression : undefined
}

const propertyPath = async (b: EffectBindings, expression: Expression, binder: Node): Promise<readonly string[] | undefined> => {
  const { ts } = b.program
  const v = await b.constValue(expression)
  if (ts.isIdentifier(v)) {
    if ((await b.identity(v)) === (await b.identity(binder))) return []
    const decl = (await b.program.symbolOf(v))?.declarations?.[0]
    if (
      decl !== undefined &&
      ts.isBindingElement(decl) &&
      decl.parent.parent.kind === ts.SyntaxKind.Parameter &&
      (decl.parent.parent as import("../../lang/ts").ParameterDeclaration).name === binder &&
      decl.initializer === undefined &&
      decl.dotDotDotToken === undefined
    ) {
      const name = decl.propertyName ?? decl.name!
      return ts.isIdentifier(name) || ts.isStringLiteral(name) ? [name.text] : undefined
    }
  }
  if (ts.isPropertyAccessExpression(v) && v.questionDotToken === undefined) {
    const base = await propertyPath(b, v.expression, binder)
    return base !== undefined ? [...base, v.name.text] : undefined
  }
  return undefined
}

const tagPredicate = async (b: EffectBindings, input: Expression, param: Node, path: readonly string[]): Promise<Test | undefined> => {
  const { ts } = b.program
  const expr = await b.constValue(input)
  if (expr.kind === ts.SyntaxKind.TrueKeyword) return () => true
  if (expr.kind === ts.SyntaxKind.FalseKeyword) return () => false
  if (ts.isPrefixUnaryExpression(expr) && expr.operator === ts.SyntaxKind.ExclamationToken) {
    const inner = await tagPredicate(b, expr.operand, param, path)
    return inner === undefined ? undefined : (tag) => !inner(tag)
  }
  if (!ts.isBinaryExpression(expr)) return undefined
  const op = expr.operatorToken.kind
  if (op === ts.SyntaxKind.AmpersandAmpersandToken || op === ts.SyntaxKind.BarBarToken) {
    const a = await tagPredicate(b, expr.left, param, path)
    const c = await tagPredicate(b, expr.right, param, path)
    return a === undefined || c === undefined ? undefined : op === ts.SyntaxKind.AmpersandAmpersandToken ? (tag) => a(tag) && c(tag) : (tag) => a(tag) || c(tag)
  }
  if (op !== ts.SyntaxKind.EqualsEqualsEqualsToken && op !== ts.SyntaxKind.ExclamationEqualsEqualsToken) return undefined
  const literal = (await b.key(expr.right)) ?? (await b.key(expr.left))
  const field = (await b.key(expr.right)) !== undefined ? expr.left : expr.right
  const actual = await propertyPath(b, field, param)
  if (literal === undefined || actual === undefined || actual.join(".") !== path.join(".")) return undefined
  return op === ts.SyntaxKind.EqualsEqualsEqualsToken ? (tag) => tag === literal : (tag) => tag !== literal
}

const schedule = async (b: EffectBindings, input: Expression | undefined): Promise<Test | undefined> => {
  if (input === undefined) return undefined
  const { ts } = b.program
  const expr = await b.constValue(input)
  const path = await b.path(expr)
  if (path === "Schedule.forever" || path === "Schedule.once") return () => true
  if (!ts.isCallExpression(expr)) return undefined
  const p = await b.path(expr.expression)
  const base = expr.arguments[0]
  const ctx = rootContext(b, expr.getSourceFile())
  if (p === "Schedule.recurs") {
    const count = await integer(ctx, base)
    return count === undefined ? undefined : () => count > 0
  }
  if (p === "Schedule.spaced" || p === "Schedule.fixed" || p === "Schedule.exponential") {
    const time = await b.key(base)
    const ms = await integer(ctx, base)
    // Positive documented unit strings and numeric millisecond durations.
    if ((ms !== undefined && ms >= 0) || (time !== undefined && /^\d+(?:\.\d+)? (?:millis|seconds|minutes|hours)$/.test(time))) return () => true
    return undefined
  }
  if (p === "Schedule.while" || p === "Schedule.whileInput") {
    const inner = await schedule(b, base)
    const fnArg = expr.arguments[1]
    const fn = fnArg === undefined ? undefined : await b.functionOf(fnArg)
    const body = await returnedValue(b, fn)
    const param = fn?.parameters[0]?.name
    const test = body === undefined || param === undefined ? undefined : await tagPredicate(b, body, param, p === "Schedule.while" ? ["input", "_tag"] : ["_tag"])
    return inner === undefined || test === undefined ? undefined : (tag) => inner(tag) && test(tag)
  }
  if (ts.isPropertyAccessExpression(expr.expression) && expr.expression.name.text === "pipe") {
    let accepts = await schedule(b, expr.expression.expression)
    for (const item of expr.arguments) {
      if (accepts === undefined) return undefined
      const op = await b.constValue(item)
      if (!ts.isCallExpression(op)) return undefined
      const method = await b.path(op.expression)
      if (method !== "Schedule.while" && method !== "Schedule.whileInput") return undefined
      const fnArg = op.arguments[0]
      const fn = fnArg === undefined ? undefined : await b.functionOf(fnArg)
      const body = await returnedValue(b, fn)
      const param = fn?.parameters[0]?.name
      if (body === undefined || param === undefined) return undefined
      const pred = await tagPredicate(b, body, param, method === "Schedule.while" ? ["input", "_tag"] : ["_tag"])
      if (pred === undefined) return undefined
      const previous = accepts
      accepts = (tag) => previous(tag) && pred(tag)
    }
    return accepts
  }
  return undefined
}

const operation = async (b: EffectBindings, p: string | undefined, operands: readonly Expression[]): Promise<StreamOp | undefined> => {
  const arg = operands[0]
  if (p === "Stream.retry") {
    const accepts = await schedule(b, arg)
    return accepts === undefined ? undefined : { kind: "retry", accepts }
  }
  if (p === "Stream.tapErrorTag" || p === "Stream.tapError") {
    const tag = p === "Stream.tapErrorTag" ? await b.key(arg) : undefined
    const callback = operands[p === "Stream.tapErrorTag" ? 1 : 0]
    const out = await returnedValue(b, callback)
    if (out === undefined || (p === "Stream.tapErrorTag" && tag === undefined)) return undefined
    if ((await b.path(out)) === "UI.Query.reconnecting") return tag === undefined ? { kind: "mark" } : { kind: "mark", tag }
    const { ts } = b.program
    const value = await b.constValue(out)
    const param = callback === undefined ? undefined : (await b.functionOf(callback))?.parameters[0]?.name
    if (
      param !== undefined &&
      ts.isConditionalExpression(value) &&
      (await b.path(value.whenTrue)) === "UI.Query.reconnecting" &&
      ((await b.path(value.whenFalse)) === "Effect.void" || (await b.path(value.whenFalse)) === "Effect.unit")
    ) {
      const predicate = await tagPredicate(b, value.condition, param, ["_tag"])
      if (predicate !== undefined) return { kind: "mark", predicate, ...(tag !== undefined ? { tag } : {}) }
    }
    return (await b.path(value)) === "Effect.void" || (await b.path(value)) === "Effect.unit" ? { kind: "identity" } : undefined
  }
  if (p === "Stream.catchTag" || p === "Stream.catchAll" || p === "Stream.catch") {
    const tag = p === "Stream.catchTag" ? await b.key(arg) : undefined
    const out = await returnedValue(b, operands[p === "Stream.catchTag" ? 1 : 0])
    if (out === undefined || (p === "Stream.catchTag" && tag === undefined)) return undefined
    const path = await b.path(out)
    const { ts } = b.program
    const value = await b.constValue(out)
    if (path === "Stream.empty") return { kind: "catch", empty: true, ...(tag !== undefined ? { tag } : {}) }
    if (ts.isCallExpression(value)) {
      const src = await b.path(value.expression)
      if (src === "Stream.succeed" || src === "Stream.make" || src === "Stream.fromIterable") return { kind: "catch", empty: false, ...(tag !== undefined ? { tag } : {}) }
    }
  }
  return undefined
}

const streamLayer = async (b: EffectBindings, expression: Expression, seen = new Set<Expression>()): Promise<LifecycleLayer | undefined> => {
  const { ts } = b.program
  const expr = await b.constValue(expression)
  if (seen.has(expr)) return undefined
  seen.add(expr)
  if (!ts.isCallExpression(expr)) return undefined
  if (ts.isPropertyAccessExpression(expr.expression) && expr.expression.name.text === "pipe") {
    const base = await streamLayer(b, expr.expression.expression, seen)
    if (base === undefined) return undefined
    const ops: StreamOp[] = [...base.operators]
    for (const next of expr.arguments) {
      const value = await b.constValue(next)
      if (!ts.isCallExpression(value)) return undefined
      const op = await operation(b, await b.path(value.expression), value.arguments)
      if (op === undefined) return undefined
      ops.push(op)
    }
    return { operators: ops }
  }
  const p = await b.path(expr.expression)
  if (p === "Stream.fromReadableStream" || p === "Stream.callback" || p === "Stream.async" || p === "Stream.asyncScoped") return { operators: [] }
  if (p === "Stream.retry" || p === "Stream.tapErrorTag" || p === "Stream.tapError" || p === "Stream.catchTag" || p === "Stream.catchAll" || p === "Stream.catch") {
    const base = expr.arguments[0] === undefined ? undefined : await streamLayer(b, expr.arguments[0], seen)
    const op = await operation(b, p, expr.arguments.slice(1))
    return base === undefined || op === undefined ? undefined : { operators: [...base.operators, op] }
  }
  // An external transport may emit, disconnect, or revoke through its declared error channel.
  // A call to another Stream primitive is not an opaque transport with those guarantees.
  return p === undefined ? { operators: [] } : undefined
}

const flow = (layer: LifecycleLayer, tag: string): TagFlow => {
  let waiting = false
  for (const op of layer.operators) {
    if (op.kind === "mark" && (op.tag === undefined || op.tag === tag) && (op.predicate === undefined || op.predicate(tag))) waiting = true
    if (op.kind === "retry" && op.accepts(tag)) return { action: "retry", waiting }
    if (op.kind === "catch" && (op.tag === undefined || op.tag === tag)) return { action: op.empty ? "close" : "resume", waiting }
  }
  return { action: "terminal", waiting }
}

const schemaErrorTags = async (b: EffectBindings, input: Expression | undefined, seen = new Set<Expression>()): Promise<ReadonlySet<string> | undefined> => {
  if (input === undefined) return undefined
  const { ts } = b.program
  const expr = await b.constValue(input)
  if (seen.has(expr)) return undefined
  seen.add(expr)
  if ((await b.path(expr)) === "Schema.Never") return new Set()
  const decl = (await b.program.symbolOf(expr))?.valueDeclaration
  if (decl !== undefined && (ts.isClassDeclaration(decl) || ts.isClassExpression(decl))) {
    for (const clause of decl.heritageClauses ?? []) {
      for (const base of clause.types.map(heritageExpression)) {
        if (!ts.isCallExpression(base)) continue
        const callee = base.expression
        const kind = await b.path(ts.isCallExpression(callee) ? callee.expression : callee)
        if (kind === "Schema.TaggedError" || kind === "Schema.TaggedErrorClass" || kind === "Schema.TaggedClass") {
          const tag = await b.key(base.arguments[0])
          if (tag !== undefined) return new Set([tag])
        }
      }
    }
  }
  if (ts.isCallExpression(expr) && (await b.path(expr.expression)) === "Schema.Union") {
    const first = expr.arguments[0]
    const list = first !== undefined && ts.isArrayLiteralExpression(first) ? first.elements : expr.arguments
    const tags = new Set<string>()
    for (const member of list) {
      if (ts.isSpreadElement(member)) return undefined
      const lower = await schemaErrorTags(b, member, new Set(seen))
      if (lower === undefined) return undefined
      for (const tag of lower) tags.add(tag)
    }
    return tags
  }
  return undefined
}

export const extractStreamLifecycle = async (
  bindings: EffectBindings,
  def: EffectUiDefinition,
  tags: { readonly disconnected?: string; readonly revoked?: string } = {}
): Promise<StreamLifecycleModel | undefined> => {
  if (def.options === undefined) return undefined
  const disconnected = tags.disconnected ?? "Disconnected"
  const revoked = tags.revoked ?? "Revoked"
  const declared = await schemaErrorTags(bindings, expressionProp(bindings, def.options, "error"))
  if (declared === undefined || !declared.has(disconnected) || !declared.has(revoked) || disconnected === revoked) return undefined
  const expression = await returnedValue(bindings, def.implementation)
  if (expression === undefined) return undefined
  const layer = await streamLayer(bindings, expression)
  if (layer === undefined) return undefined
  const disconnect = flow(layer, disconnected)
  const revoke = flow(layer, revoked)
  const edges: Transition[] = []
  const add = (from: string, event: string, to: string, kind: Transition["kind"] = "normal") => edges.push({ id: `${from}:${event}`, from, event, to, kind })
  add("connecting", "connected", "streaming")
  add("streaming", "data", "streaming")
  const disconnectTarget = disconnect.action === "retry" ? (disconnect.waiting ? "paused" : "connecting") : disconnect.action === "resume" ? "streaming" : "closed"
  add("streaming", "disconnect", disconnectTarget)
  if (disconnectTarget === "paused") add("paused", "reconnect", "connecting", "recovery")
  if (disconnectTarget === "connecting") add("connecting", "reconnect", "connecting", "recovery")
  for (const status of disconnectTarget === "paused" ? ["connecting", "streaming", "paused"] : ["connecting", "streaming"]) add(status, "revoke", "revoked")
  if (revoke.action === "retry" || revoke.action === "resume")
    add("revoked", revoke.action === "retry" ? "retry" : "fallback", revoke.action === "retry" ? "connecting" : "streaming")
  const used = new Set(edges.flatMap((edge) => [edge.from, edge.to]))
  const chart: Statechart = {
    id: def.id,
    initial: "connecting",
    nodes: [...used].map((id) => ({
      id,
      kind: "atomic",
      ...(id === "revoked" || id === "closed" ? { isTerminal: true } : {}),
      ...(id === "connecting" ? { isRecoveryTarget: true } : {}),
    })),
    transitions: edges,
    ...(used.has("paused") ? { errorStates: ["paused"] } : {}),
  }
  return { chart, roles: DEFAULT_ROLES }
}

export const lifecycleDafnySource = (model: StreamLifecycleModel, name: string): string | undefined => {
  const { chart, roles } = model
  if (
    chart.nodes.length > 40 ||
    chart.transitions.length > 120 ||
    chart.nodes.some((n) => n.kind !== "atomic" || n.parent !== undefined) ||
    chart.transitions.some((edge) => edge.guard !== undefined && edge.guard !== "true" && edge.guard !== "false")
  )
    return undefined
  if (new Set(chart.nodes.map((n) => n.id)).size !== chart.nodes.length) return undefined
  const indices = new Map(chart.nodes.map((n, i) => [n.id, i]))
  if (chart.transitions.some((edge) => !indices.has(edge.from) || !indices.has(edge.to))) return undefined
  const events = new Map([...new Set(chart.transitions.map((e) => e.event))].map((event, i) => [event, i]))
  const encoded = chart.transitions
    .filter((edge) => edge.guard !== "false")
    .map((edge) => `UserStreamEdge(${indices.get(edge.from)}, ${events.get(edge.event)}, ${indices.get(edge.to)})`)
  const state = (name: string) => indices.get(name) ?? -1
  const event = (name: string) => events.get(name) ?? -1
  return `module ${safeEffectIdent(name, "EffectLifecycle")} {
  import opened EffectStreamAndQuery
  lemma UserStreamLifecycle()
    ensures UserLifecycleValid([${encoded.join(", ")}], ${state(chart.initial)}, ${chart.nodes.length}, ${state(roles.streaming)}, ${state(roles.paused)}, ${state(roles.connecting)}, ${state(roles.revoked)}, ${event("disconnect")}, ${event("reconnect")}, ${event("revoke")})
  {}
}`
}
