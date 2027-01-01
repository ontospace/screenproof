// Ordered JavaScript expression evaluation for the server-flow fragment.
import type ts from "typescript"
import { unwrapExpr } from "../../verify/ast-utils"
import { invokeFunction } from "./execute"
import { assignProperty } from "./mutations"
import { promiseOperation } from "./promises"
import { constInitializer, declarationOf, functionValue, lexicalId, moduleExportOf, resolveSourceFn, valueOfLiteral } from "./source"
import {
  asEval,
  isFunction,
  lit,
  setBinding,
  siteOf,
  stop,
  UNDEFINED,
  unwrapOptional,
  type Evaluation,
  type FlowContext,
  type FlowState,
  type StringPart,
  type Value,
} from "./types"
import { equal, isTrue, nullish, testValue, truth } from "./conditions"

type Input = Extract<Value, { readonly kind: "input" }>

export const opaque = (label: string, id = label): Value => ({ kind: "host", role: "opaque", id })
export const freshInput = (node: ts.Node, state: FlowState, label: string, boolean = false): Input => ({
  kind: "input",
  id: `${siteOf(node)}@${state.steps}:${label}`,
  label,
  ...(boolean ? { boolean: true } : {}),
})

export const step = (ctx: FlowContext, state: FlowState, node: ts.Node): FlowState => {
  if (state.completion.kind !== "normal") return state
  ctx.budget.remaining--
  return ctx.budget.remaining < 0 ? stop(state, node, "control-flow exploration budget reached") : { ...state, steps: state.steps + 1 }
}

export const onNormal = (values: readonly Evaluation[], next: (value: Evaluation) => readonly Evaluation[]): Evaluation[] =>
  values.flatMap((current) => (current.state.completion.kind === "normal" ? next(current) : [current]))

export const lookupMember = (ctx: FlowContext, receiver: Value, name: string, state: FlowState, node: ts.Node): Evaluation => {
  const supplied = ctx.spec.member?.(receiver, name, state, node)
  if (supplied !== undefined) return asEval(state, supplied)
  if (receiver.kind === "object") {
    const obj = state.heap.get(receiver.id)
    if (obj?.kind === "array" && name === "length") return asEval(state, lit(obj.length))
    return asEval(state, obj?.props.get(name) ?? (obj?.kind === "array" && name === "forEach" ? { kind: "member", receiver, name } : UNDEFINED))
  }
  if (receiver.kind === "literal") {
    if (receiver.value === null || receiver.value === undefined) {
      return asEval({ ...state, completion: { kind: "throw", value: { kind: "exception", id: siteOf(node) } } })
    }
    if (typeof receiver.value === "string" && name === "length") return asEval(state, lit(receiver.value.length))
    return asEval(state, { kind: "member", receiver, name })
  }
  if (receiver.kind === "input") return asEval(stop(state, node, "property read of unmodeled input object"))
  return asEval(state, { kind: "member", receiver, name })
}

const symbolValue = (ctx: FlowContext, state: FlowState, id: ts.Identifier): readonly Evaluation[] => {
  const { prog } = ctx
  const symbol = lexicalId(prog, id)
  const current = symbol === undefined ? undefined : state.bindings.get(symbol)
  if (current !== undefined) return [asEval(state, current)]
  const supplied = ctx.spec.binding?.(id)
  if (supplied !== undefined) return [asEval(state, supplied)]
  const decl = declarationOf(prog, id)
  const fn = resolveSourceFn(prog, id)
  if (fn !== undefined && prog.ts.isFunctionDeclaration(fn)) return [asEval(state, functionValue(fn))]
  const init = constInitializer(prog, decl)
  // Evaluate immutable data and functions declared outside the analyzed body. Closures inside the
  // active body are read from its bindings. Effectful outer initialization needs its own model.
  if (init !== undefined && init.end < id.getStart()) {
    const raw = unwrapExpr(prog.ts, init)
    if (isFunction(prog.ts, raw)) return [asEval(state, functionValue(raw))]
    const literal = valueOfLiteral(prog, raw)
    if (literal !== undefined) return [asEval(state, literal)]
    if (prog.ts.isIdentifier(raw)) return symbolValue(ctx, state, raw)
  }
  if (id.text === "undefined" && decl === undefined) return [asEval(state, UNDEFINED)]
  if (
    ["Error", "TypeError", "RangeError", "console", "Promise", "fetch", "Response", "Object", "eval", "Reflect", "Function"].includes(id.text) &&
    (decl === undefined || decl.getSourceFile().fileName === "/__sp_dataflow_lib/lib.sp-dataflow.d.ts")
  ) {
    return [asEval(state, opaque(id.text))]
  }
  const external = moduleExportOf(prog, id)
  if (external !== undefined) return [asEval(state, opaque(id.text, `${external.module}:${external.name}`))]
  return [asEval(state, opaque(id.text, symbol ?? id.text))]
}

interface EvalList {
  readonly state: FlowState
  readonly args: readonly Value[]
}

export const evalList = (ctx: FlowContext, state: FlowState, exprs: readonly ts.Expression[]): readonly EvalList[] => {
  let items: readonly EvalList[] = [{ state, args: [] }]
  for (const expr of exprs) {
    items = items.flatMap((item) => {
      if (item.state.completion.kind !== "normal") return [item]
      if (ctx.prog.ts.isSpreadElement(expr)) return [{ ...item, state: stop(item.state, expr, "spread call or array argument") }]
      return evaluate(ctx, item.state, expr).map((output) => ({ state: output.state, args: [...item.args, unwrapOptional(output.value)] }))
    })
  }
  return items
}

export const allocObject = (state: FlowState, node: ts.Node, props: ReadonlyMap<string, Value>, length?: number): Evaluation => {
  const id = `${siteOf(node)}@${state.steps}`
  const obj = length === undefined ? { kind: "record" as const, props } : { kind: "array" as const, props, length }
  return asEval({ ...state, heap: new Map(state.heap).set(id, obj) }, { kind: "object", id })
}

const propertyName = (ts: typeof import("typescript"), node: ts.PropertyName): string | undefined =>
  ts.isIdentifier(node) || ts.isStringLiteralLike(node) || ts.isNumericLiteral(node) ? node.text : undefined

const objectValue = (ctx: FlowContext, state: FlowState, expr: ts.ObjectLiteralExpression): readonly Evaluation[] => {
  const { ts } = ctx.prog
  let open: { readonly state: FlowState; readonly props: ReadonlyMap<string, Value> }[] = [{ state, props: new Map() }]
  for (const prop of expr.properties) {
    open = open.flatMap((item) => {
      if (item.state.completion.kind !== "normal") return [item]
      const name = prop.name === undefined ? undefined : propertyName(ts, prop.name)
      if (name === undefined || name === "__proto__") return [{ ...item, state: stop(item.state, prop, "unsupported object property") }]
      const values = ts.isPropertyAssignment(prop)
        ? evaluate(ctx, item.state, prop.initializer)
        : ts.isShorthandPropertyAssignment(prop)
          ? symbolValue(ctx, item.state, prop.name)
          : ts.isMethodDeclaration(prop)
            ? [asEval(item.state, functionValue(prop))]
            : [asEval(stop(item.state, prop, "object accessor or spread"))]
      return values.map((v) => ({ state: v.state, props: new Map(item.props).set(name, unwrapOptional(v.value)) }))
    })
  }
  return open.map((item) => allocObject(item.state, expr, item.props))
}

const evalAccess = (ctx: FlowContext, state: FlowState, expr: ts.PropertyAccessExpression | ts.ElementAccessExpression): readonly Evaluation[] => {
  const { ts } = ctx.prog
  return onNormal(evaluate(ctx, state, expr.expression), (result) => {
    if (result.value.kind === "optional-short" && ts.isOptionalChain(expr) && !ts.isParenthesizedExpression(expr.expression)) return [result]
    const receiver = { ...result, value: unwrapOptional(result.value) }
    const read = (inState: FlowState): readonly Evaluation[] => {
      const readField = (name: string, s: FlowState): readonly Evaluation[] => {
        const value = receiver.value
        if (value.kind === "input" && value.string === true && name === "startsWith") return [asEval(s, { kind: "member", receiver: value, name })]
        if (value.kind !== "input") return [lookupMember(ctx, value, name, s, expr)]
        return onNormal(nullish(value, s, expr), (test) => {
          if (isTrue(test.value)) return [asEval({ ...test.state, completion: { kind: "throw", value: { kind: "exception", id: siteOf(expr) } } })]
          const written = test.state.heap.get(value.id)?.props.get(name)
          if (written !== undefined) return [asEval(test.state, written)]
          const id = `${value.id}.${name}`
          const type = ctx.prog.checker.getTypeAtLocation(expr)
          const nonNull = ctx.prog.checker.getNonNullableType(type)
          const string = (nonNull.flags & ts.TypeFlags.StringLike) !== 0
          return [
            asEval(test.state, {
              kind: "input",
              id,
              label: `${value.label}.${name}`,
              ...(string ? ({ string: true, nullish: true } as const) : {}),
              ...(value.tenantSources === undefined ? {} : { tenantSources: value.tenantSources }),
            }),
          ]
        })
      }
      if (ts.isPropertyAccessExpression(expr)) return readField(expr.name.text, inState)
      return onNormal(evaluate(ctx, inState, expr.argumentExpression), (arg) => {
        const key = arg.value.kind === "literal" && (typeof arg.value.value === "string" || typeof arg.value.value === "number") ? String(arg.value.value) : undefined
        return key === undefined ? [asEval(stop(arg.state, expr, "computed input property"))] : readField(key, arg.state)
      })
    }
    if (expr.questionDotToken === undefined) return read(receiver.state)
    return onNormal(nullish(receiver.value, receiver.state, expr), (tested) => (isTrue(tested.value) ? [asEval(tested.state, { kind: "optional-short" })] : read(tested.state)))
  })
}

const assign = (ctx: FlowContext, state: FlowState, target: ts.Expression, v: Value): Evaluation => {
  const { ts } = ctx.prog
  const node = unwrapExpr(ts, target)
  const id = ts.isIdentifier(node) ? ctx.prog.symbolId(node) : undefined
  if (id !== undefined && state.bindings.has(id)) {
    if (constInitializer(ctx.prog, declarationOf(ctx.prog, node)) !== undefined) return asEval(stop(state, node, "assignment to an immutable source binding"))
    return asEval(setBinding(state, id, unwrapOptional(v)), v)
  }
  return asEval(stop(state, node, "assignment to nonlocal binding or object property"))
}

const unary = (ctx: FlowContext, state: FlowState, expr: ts.PrefixUnaryExpression | ts.PostfixUnaryExpression): readonly Evaluation[] => {
  const { ts } = ctx.prog
  return onNormal(evaluate(ctx, state, expr.operand), ({ state: at, value: raw }) => {
    const value = unwrapOptional(raw)
    if (expr.operator === ts.SyntaxKind.ExclamationToken) return truth(value, at, expr).map((t) => asEval(t.state, lit(!isTrue(t.value))))
    if (value.kind === "literal" && typeof value.value === "number") {
      if (expr.operator === ts.SyntaxKind.MinusToken) return [asEval(at, lit(-value.value))]
      if (expr.operator === ts.SyntaxKind.PlusToken) return [asEval(at, value)]
      if (expr.operator === ts.SyntaxKind.PlusPlusToken || expr.operator === ts.SyntaxKind.MinusMinusToken) {
        const v = lit(value.value + (expr.operator === ts.SyntaxKind.PlusPlusToken ? 1 : -1))
        const changed = assign(ctx, at, expr.operand, v)
        return [asEval(changed.state, ts.isPostfixUnaryExpression(expr) ? value : v)]
      }
    }
    return [asEval(stop(at, expr, "unsupported unary operation"))]
  })
}

export const stringParts = (value: Value): readonly StringPart[] | undefined => {
  if (value.kind === "string-expr") return value.parts
  if (value.kind === "input" && value.string === true) return [value]
  if (value.kind === "literal") return [String(value.value)]
  return undefined
}

const isKnownString = (value: Value): boolean =>
  value.kind === "string-expr" || (value.kind === "input" && value.string === true) || (value.kind === "literal" && typeof value.value === "string")

const literalBinary = (ts: typeof import("typescript"), op: ts.SyntaxKind, a: Value, b: Value): Value | undefined => {
  if (a.kind !== "literal" || b.kind !== "literal") return undefined
  const l = a.value
  const r = b.value
  if (op === ts.SyntaxKind.PlusToken && (typeof l === "string" || typeof r === "string")) return lit(String(l) + String(r))
  if (typeof l !== "number" || typeof r !== "number") return undefined
  switch (op) {
    case ts.SyntaxKind.PlusToken:
      return lit(l + r)
    case ts.SyntaxKind.MinusToken:
      return lit(l - r)
    case ts.SyntaxKind.AsteriskToken:
      return lit(l * r)
    case ts.SyntaxKind.SlashToken:
      return lit(l / r)
    case ts.SyntaxKind.PercentToken:
      return lit(l % r)
    case ts.SyntaxKind.LessThanToken:
      return lit(l < r)
    case ts.SyntaxKind.LessThanEqualsToken:
      return lit(l <= r)
    case ts.SyntaxKind.GreaterThanToken:
      return lit(l > r)
    case ts.SyntaxKind.GreaterThanEqualsToken:
      return lit(l >= r)
    default:
      return undefined
  }
}

const binary = (ctx: FlowContext, state: FlowState, expr: ts.BinaryExpression): readonly Evaluation[] => {
  const { ts } = ctx.prog
  const op = expr.operatorToken.kind
  if (op === ts.SyntaxKind.EqualsToken) {
    const target = unwrapExpr(ts, expr.left)
    if (ts.isPropertyAccessExpression(target) || ts.isElementAccessExpression(target)) return assignProperty(ctx, state, target, expr.right)
    if (!ts.isIdentifier(target)) return [asEval(stop(state, expr.left, "assignment target needs a modeled source reference"))]
    return onNormal(evaluate(ctx, state, expr.right), (r) => [assign(ctx, r.state, expr.left, r.value)])
  }
  return onNormal(evaluate(ctx, state, expr.left), (rawL) => {
    const l = { ...rawL, value: unwrapOptional(rawL.value) }
    if (op === ts.SyntaxKind.AmpersandAmpersandToken || op === ts.SyntaxKind.BarBarToken || op === ts.SyntaxKind.QuestionQuestionToken) {
      const decisions = op === ts.SyntaxKind.QuestionQuestionToken ? nullish(l.value, l.state, expr.left) : truth(l.value, l.state, expr.left)
      return onNormal(decisions, (test) => (isTrue(test.value) === (op !== ts.SyntaxKind.BarBarToken) ? evaluate(ctx, test.state, expr.right) : [asEval(test.state, l.value)]))
    }
    if (op === ts.SyntaxKind.CommaToken) return evaluate(ctx, l.state, expr.right)
    return onNormal(evaluate(ctx, l.state, expr.right), (rawR) => {
      const r = { ...rawR, value: unwrapOptional(rawR.value) }
      if (op === ts.SyntaxKind.EqualsEqualsEqualsToken || op === ts.SyntaxKind.ExclamationEqualsEqualsToken) {
        return equal(l.value, r.value, r.state, expr).map((t) => (op === ts.SyntaxKind.EqualsEqualsEqualsToken ? t : asEval(t.state, lit(!isTrue(t.value)))))
      }
      if (op === ts.SyntaxKind.EqualsEqualsToken || op === ts.SyntaxKind.ExclamationEqualsToken) {
        const target = [l.value, r.value].findIndex((v) => v.kind === "literal" && (v.value === null || v.value === undefined))
        if (target >= 0)
          return nullish(target === 0 ? r.value : l.value, r.state, expr).map((t) => asEval(t.state, lit(isTrue(t.value) === (op === ts.SyntaxKind.EqualsEqualsToken))))
        if (isKnownString(l.value) && isKnownString(r.value)) {
          return equal(l.value, r.value, r.state, expr).map((t) => asEval(t.state, lit(isTrue(t.value) === (op === ts.SyntaxKind.EqualsEqualsToken))))
        }
        if (
          (l.value.kind === "literal" && l.value.value === undefined && isKnownString(r.value)) ||
          (r.value.kind === "literal" && r.value.value === undefined && isKnownString(l.value))
        ) {
          return [asEval(r.state, lit(op === ts.SyntaxKind.ExclamationEqualsToken))]
        }
      }
      if (op === ts.SyntaxKind.PlusToken && (isKnownString(l.value) || isKnownString(r.value))) {
        const lp = stringParts(l.value)
        const rp = stringParts(r.value)
        if (lp !== undefined && rp !== undefined && [...lp, ...rp].some((p) => typeof p !== "string")) {
          return [asEval(r.state, { kind: "string-expr", parts: [...lp, ...rp] })]
        }
      }
      const computed = literalBinary(ts, op, l.value, r.value)
      return computed === undefined ? [asEval(stop(r.state, expr, "unsupported symbolic operator"))] : [asEval(r.state, computed)]
    })
  })
}

const opaquePass = (ctx: FlowContext, state: FlowState, node: ts.Node, value: Value, seen = new Set<string>()): boolean => {
  if (value.kind === "function" || (value.kind === "host" && value.role !== "opaque" && value.role !== "request-data")) return false
  if (value.kind === "member") return opaquePass(ctx, state, node, value.receiver, seen)
  if (value.kind !== "object" || seen.has(value.id)) return true
  seen.add(value.id)
  return [...(state.heap.get(value.id)?.props.values() ?? [])].every((v) => opaquePass(ctx, state, node, v, seen))
}

// A nullable object result can be an identity source even if only its presence
// is tested via optional chaining. Its type supplies no authentication evidence.
const nullableObjectResult = (prog: FlowContext["prog"], call: ts.CallExpression | ts.NewExpression): boolean => {
  const { checker, ts } = prog
  const type = checker.getTypeAtLocation(call)
  const result = checker.getAwaitedType(type) ?? type
  if (!result.isUnion()) return false
  const present = result.types.filter((part) => !(part.flags & (ts.TypeFlags.Null | ts.TypeFlags.Undefined)))
  return present.length > 0 && present.length < result.types.length && present.every((part) => (part.flags & ts.TypeFlags.Object) !== 0)
}

const externalCall = (ctx: FlowContext, state: FlowState, call: ts.CallExpression | ts.NewExpression, callee: Value, args: readonly Value[]): readonly Evaluation[] => {
  if ([callee, ...args].some((value) => !opaquePass(ctx, state, call, value))) {
    return [asEval(stop(state, call, "unmodeled external call receives a framework value or callback"))]
  }
  const symbol = callee.kind === "host" ? callee.id : undefined
  if (
    symbol === "eval" ||
    symbol === "Function" ||
    (callee.kind === "member" && callee.receiver.kind === "host" && (callee.receiver.id === "Reflect" || (callee.receiver.id === "Object" && callee.name === "assign")))
  ) {
    return [asEval(stop(state, call, "dynamic code, reflection, or external property mutation"))]
  }
  if (ctx.prog.ts.isNewExpression(call) && (symbol === "Error" || symbol === "TypeError" || symbol === "RangeError")) {
    const options = args[1]
    const cause = options?.kind === "object" ? state.heap.get(options.id)?.props.get("cause") : undefined
    return [asEval(state, { kind: "exception", id: `${siteOf(call)}@${state.steps}`, ...(cause === undefined ? {} : { cause }) })]
  }
  if (callee.kind === "member" && callee.receiver.kind === "host" && callee.receiver.id === "console") return [asEval(state)]
  if (callee.kind === "literal") return [asEval({ ...state, completion: { kind: "throw", value: { kind: "exception", id: siteOf(call) } } })]
  const label = call.expression.getText()
  const async = symbol === "fetch" || ctx.prog.isPromiseType(call)
  const completionInput = freshInput(call, state, `${label} completes`, true)
  const returned: Input = {
    ...freshInput(call, state, `${label} result`),
    ...(ctx.spec.unknownIdentity !== true ? {} : { unknownIdentity: label }),
    ...(ctx.spec.unknownIdentity === true && nullableObjectResult(ctx.prog, call) ? { nullableObjectResult: true as const } : {}),
  }
  return onNormal(truth(completionInput, state, call), (test) =>
    isTrue(test.value)
      ? [asEval(test.state, async ? { kind: "promise", value: returned, rejected: false } : returned)]
      : async
        ? [asEval(test.state, { kind: "promise", value: { kind: "exception", id: `${siteOf(call)}@${state.steps}` }, rejected: true })]
        : [
            asEval({
              ...test.state,
              completion: { kind: "throw", value: { kind: "exception", id: `${siteOf(call)}@${state.steps}` } },
            }),
          ]
  )
}

const evalCall = (ctx: FlowContext, state: FlowState, node: ts.CallExpression | ts.NewExpression, awaited: boolean): readonly Evaluation[] => {
  return onNormal(evaluate(ctx, state, node.expression), (result) => {
    if (result.value.kind === "optional-short" && ctx.prog.ts.isOptionalChain(node) && !ctx.prog.ts.isParenthesizedExpression(node.expression)) return [result]
    const callee = { ...result, value: unwrapOptional(result.value) }
    const perform = (at: FlowState): readonly Evaluation[] =>
      evalList(ctx, at, node.arguments ?? []).flatMap(({ state: evaluated, args }) => {
        const target = unwrapExpr(ctx.prog.ts, node.expression)
        if (callee.value.kind === "member" && !ctx.prog.ts.isPropertyAccessExpression(target) && !ctx.prog.ts.isElementAccessExpression(target)) {
          return [asEval(stop(evaluated, node, "detached method call has no receiver binding"))]
        }
        if (evaluated.completion.kind !== "normal") return [asEval(evaluated)]
        const handled = ctx.spec.call?.({ node, callee: callee.value, args, awaited }, evaluated, ctx)
        if (handled !== undefined) return handled
        if (callee.value.kind === "member" && callee.value.name === "startsWith" && isKnownString(callee.value.receiver)) {
          const prefix = args[0]
          const offset = args[1]
          if (
            prefix?.kind === "literal" &&
            typeof prefix.value === "string" &&
            (offset === undefined || (offset.kind === "literal" && (offset.value === 0 || offset.value === undefined)))
          ) {
            return testValue(callee.value.receiver, evaluated, node, "prefix", prefix)
          }
        }
        const promise = promiseOperation(ctx, evaluated, node, callee.value, args)
        if (promise !== undefined) {
          const callback = args.some((arg) => arg.kind === "function")
          if (
            callback &&
            !awaited &&
            !(ctx.prog.ts.isAwaitExpression(node.parent) || ctx.prog.ts.isReturnStatement(node.parent) || ctx.prog.ts.isPropertyAccessExpression(node.parent))
          ) {
            return [asEval(stop(evaluated, node, "detached promise callback can run after the stack unwinds"))]
          }
          return promise
        }
        if (callee.value.kind === "function" && ctx.prog.ts.isCallExpression(node)) return invokeFunction(ctx, evaluated, callee.value.node, args, node, awaited)
        if (callee.value.kind === "member" && callee.value.receiver.kind === "object" && callee.value.name === "forEach") {
          const array = evaluated.heap.get(callee.value.receiver.id)
          const callback = args[0]
          if (array?.kind === "array" && callback?.kind === "function") {
            let states: readonly Evaluation[] = [asEval(evaluated)]
            for (let i = 0; i < (array.length ?? 0); i++) {
              const values = [array.props.get(String(i)) ?? UNDEFINED, lit(i), callee.value.receiver]
              states = onNormal(states, (s) => invokeFunction(ctx, s.state, callback.node, values, node))
            }
            return states.map((result) => asEval(result.state))
          }
        }
        return externalCall(ctx, evaluated, node, callee.value, args)
      })
    if (!("questionDotToken" in node) || node.questionDotToken === undefined) return perform(callee.state)
    return onNormal(nullish(callee.value, callee.state, node), (t) => (isTrue(t.value) ? [asEval(t.state, { kind: "optional-short" })] : perform(t.state)))
  })
}

export const evaluate = (ctx: FlowContext, start: FlowState, node: ts.Expression, awaited = false): readonly Evaluation[] => {
  const { ts } = ctx.prog
  const state = step(ctx, start, node)
  if (state.completion.kind !== "normal") return [asEval(state)]
  const expr = unwrapExpr(ts, node)
  const literal = valueOfLiteral(ctx.prog, expr)
  if (literal !== undefined) return [asEval(state, literal)]
  if (ts.isIdentifier(expr)) return symbolValue(ctx, state, expr)
  if (isFunction(ts, expr)) return [asEval(state, functionValue(expr))]
  if (ts.isPropertyAccessExpression(expr) || ts.isElementAccessExpression(expr)) return evalAccess(ctx, state, expr)
  if (ts.isCallExpression(expr) || ts.isNewExpression(expr)) return evalCall(ctx, state, expr, awaited)
  if (ts.isAwaitExpression(expr)) {
    return onNormal(evaluate(ctx, state, expr.expression, true), (e) => {
      if (e.value.kind !== "promise") return [e]
      if (e.value.rejected) return [asEval({ ...e.state, completion: { kind: "throw", value: e.value.value } })]
      const events = e.value.resolvedEvents === undefined ? e.state.events : [...e.state.events, ...e.value.resolvedEvents]
      return [asEval({ ...e.state, events }, e.value.value)]
    })
  }
  if (ts.isBinaryExpression(expr)) return binary(ctx, state, expr)
  if (ts.isPrefixUnaryExpression(expr) || ts.isPostfixUnaryExpression(expr)) return unary(ctx, state, expr)
  if (ts.isConditionalExpression(expr)) {
    return onNormal(evaluate(ctx, state, expr.condition), (v) =>
      onNormal(truth(v.value, v.state, expr.condition), (t) => evaluate(ctx, t.state, isTrue(t.value) ? expr.whenTrue : expr.whenFalse))
    )
  }
  if (ts.isTemplateExpression(expr)) {
    let open: readonly Evaluation[] = [asEval(state, { kind: "string-expr", parts: [expr.head.text] })]
    for (const span of expr.templateSpans) {
      open = onNormal(open, (prefix) =>
        onNormal(evaluate(ctx, prefix.state, span.expression), (e) => {
          const parts = stringParts(e.value)
          if (parts === undefined || prefix.value.kind !== "string-expr") return [asEval(stop(e.state, span, "unsupported template interpolation"))]
          return [asEval(e.state, { kind: "string-expr", parts: [...prefix.value.parts, ...parts, span.literal.text] })]
        })
      )
    }
    return open
  }
  if (ts.isObjectLiteralExpression(expr)) return objectValue(ctx, state, expr)
  if (ts.isArrayLiteralExpression(expr)) {
    return evalList(ctx, state, expr.elements).map((out) => allocObject(out.state, expr, new Map(out.args.map((v, idx) => [String(idx), v])), out.args.length))
  }
  if (ts.isVoidExpression(expr)) return evaluate(ctx, state, expr.expression).map((out) => asEval(out.state))
  return [asEval(stop(state, expr, `unsupported expression ${ts.SyntaxKind[expr.kind]}`))]
}
