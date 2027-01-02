import type { BindingName, Expression, Identifier, Node, Statement, VariableDeclaration } from "../../../lang/ts"
import { unwrapExpr } from "../../ast-utils"
import { ModelLimit } from "./model-check"
import { standardCall } from "./runtime-native"
import {
  componentScope,
  ApiValue,
  concretePrimitive,
  evaluateResult,
  EXPLICIT_UNDEFINED,
  FunctionValue,
  JsReturn,
  JsThrow,
  ObjectValue,
  PromiseValue,
  Scope,
  truth,
  UNMODELED,
  UnknownValue,
  type Eval,
  type RuntimeContext,
  type RuntimeHeap,
  type RuntimeHooks,
  type Value,
} from "./runtime-values"
import { isBody, propertyName, type SourceModel } from "./source"

export const runtime = function (model: SourceModel, heap: RuntimeHeap, hooks: RuntimeHooks, actor: number): RuntimeContext {
  const { ts } = model
  let callDepth = 0
  const limit = (node: Node, reason: string): never => {
    throw new ModelLimit(`${reason} at line ${model.line(node)}.`)
  }

  const ambientScope = function (node: Node): Scope {
    const owner = componentScope(model, node)
    if (!owner || ts.isSourceFile(owner)) return heap.root
    const prev = heap.roots.get(owner)
    if (prev) return prev
    const scope = new Scope(ambientScope(owner))
    heap.roots.set(owner, scope)
    return scope
  }

  const lookup = async function* (node: Identifier, scope: Scope): Eval {
    const key = await model.key(node)
    const override = hooks.binding?.(node, key, ctx)
    if (override === (EXPLICIT_UNDEFINED as unknown)) return undefined
    if (override !== undefined && override !== UNMODELED) return override
    const frame = scope.owner(key)
    if (frame) return frame.values.get(key)
    const sym = await model.program.checker.getSymbolAtLocation(node)
    const declaration = sym?.valueDeclaration ?? sym?.declarations?.[0]
    if (declaration?.getSourceFile() === model.sf && isBody(ts, declaration) && declaration.body) {
      const fn = new FunctionValue(declaration, scope)
      scope.values.set(key, fn)
      return fn
    }
    if (declaration?.getSourceFile() === model.sf && (ts.isVariableDeclaration(declaration) || ts.isBindingElement(declaration))) {
      const decl = ts.isVariableDeclaration(declaration) ? declaration : enclosingDeclaration(declaration)
      if (decl?.initializer) {
        const owner = ambientScope(decl)
        const existing = owner.owner(key)
        if (existing) return existing.values.get(key)
        if (!heap.initializing.has(key)) {
          heap.initializing.add(key)
          try {
            yield* bind(decl.name, yield* evaluate(decl.initializer, owner), owner)
            return owner.values.get(key)
          } finally {
            heap.initializing.delete(key)
          }
        }
      }
    }
    if (node.text === "undefined" && !declaration) return undefined
    const api = await model.api(node)
    const resolved = hooks.ambient?.(api ?? node.text, node, ctx)
    if (resolved !== undefined && resolved !== UNMODELED) return resolved
    if (api !== undefined) return new ApiValue(api)
    return new UnknownValue(`Cannot resolve ${node.text} at line ${model.line(node)}.`)
  }

  const enclosingDeclaration = function (node: Node): VariableDeclaration | undefined {
    let parent = node.parent
    while (parent && (ts.isBindingElement(parent) || ts.isObjectBindingPattern(parent) || ts.isArrayBindingPattern(parent))) parent = parent.parent
    return parent && ts.isVariableDeclaration(parent) ? parent : undefined
  }

  const read = function (recv: Value, key: string, node: Node): Value {
    const value = hooks.read?.(recv, key, node, ctx)
    if (value !== undefined && value !== UNMODELED) return value
    if (recv instanceof ObjectValue) return recv.properties.get(key)
    if (recv instanceof ApiValue) {
      if (recv.name === "self" || recv.name === "window" || recv.name === "globalThis") return new ApiValue(key)
      return new ApiValue(`${recv.name}.${key}`, recv)
    }
    if (recv instanceof PromiseValue && (key === "then" || key === "catch" || key === "finally")) return new ApiValue(`Promise.${key}`, recv)
    if (Array.isArray(recv)) {
      if (key === "length") return recv.length
      if (/^(0|[1-9]\d*)$/.test(key)) return recv[Number(key)]
      return new ApiValue(`Array.${key}`, recv)
    }
    if (typeof recv === "string") {
      if (key === "length") return recv.length
      if (/^(0|[1-9]\d*)$/.test(key)) return recv[Number(key)]
      return new ApiValue(`String.${key}`, recv)
    }
    if (recv instanceof UnknownValue) return recv
    if (recv === null || recv === undefined) throw new JsThrow(new ObjectValue("TypeError", { name: "TypeError" }))
    return new UnknownValue(`Cannot read ${key} at line ${model.line(node)}.`)
  }

  const write = function (recv: Value, key: string, value: Value, node: Node): void {
    hooks.write?.(recv, key, value, node, ctx)
    if (recv instanceof ObjectValue) recv.properties.set(key, value)
    else if (Array.isArray(recv) && /^(0|[1-9]\d*)$/.test(key)) recv[Number(key)] = value
    else limit(node, `Cannot assign property ${key}`)
  }

  const bind = async function* (name: BindingName, value: Value, scope: Scope): Eval<void> {
    if (ts.isIdentifier(name)) {
      scope.values.set(await model.key(name), value)
      return
    }
    for (const [index, item] of name.elements.entries()) {
      if (ts.isOmittedExpression(item)) continue
      if (item.dotDotDotToken) limit(item, "Cannot lower rest destructuring")
      const prop = ts.isArrayBindingPattern(name) ? String(index) : propertyName(ts, item.propertyName ?? item.name!)
      if (prop === undefined) limit(item, "Cannot lower computed destructuring key")
      const member = read(value, prop!, item)
      yield* bind(item.name!, member === undefined && item.initializer ? yield* evaluate(item.initializer, scope) : member, scope)
    }
  }

  const wait = async function* (value: Value, node: Node): Eval {
    hooks.await?.(value, node, ctx)
    if (value instanceof PromiseValue && value.chain) {
      const { parent, fulfilled, rejected, finalizer, node: site } = value.chain
      try {
        let resolved: Value
        try {
          resolved = yield* wait(parent, site)
        } catch (error) {
          if (!(error instanceof JsThrow) || rejected === undefined || rejected === null) throw error
          const result = yield* invoke(rejected, [error.value], site)
          return result instanceof PromiseValue ? yield* wait(result, site) : result
        }
        if (fulfilled === undefined || fulfilled === null) return resolved
        const result = yield* invoke(fulfilled, [resolved], site)
        return result instanceof PromiseValue ? yield* wait(result, site) : result
      } finally {
        if (finalizer !== undefined && finalizer !== null) {
          const result = yield* invoke(finalizer, [], site)
          if (result instanceof PromiseValue) yield* wait(result, site)
        }
      }
    }
    if (value instanceof UnknownValue || value instanceof ApiValue) return limit(node, "Cannot classify awaited value")
    const resume = yield value instanceof PromiseValue
      ? value.wait
      : {
          kind: "microtask",
          label: "await fulfilled value",
          resume: () => [{ label: "resumes in microtask queue", value }],
        }
    if (resume.throws) throw new JsThrow(resume.value as Value)
    return resume.value as Value
  }

  const invoke = async function* (fn: Value, args: readonly Value[], node: Node): Eval {
    if (fn instanceof ApiValue) {
      const res = hooks.call ? yield* evaluateResult(hooks.call(fn, args, node, ctx)) : UNMODELED
      if (res !== UNMODELED) return res
      return yield* standardCall(ctx, fn, args, node, limit)
    }
    if (!(fn instanceof FunctionValue)) {
      if (fn instanceof UnknownValue) throw new ModelLimit(fn.reason)
      return limit(node, "Cannot resolve called function")
    }
    if (++callDepth > 14 || !fn.fn.body || fn.fn.asteriskToken) return limit(node, "Cannot lower recursive, external or generator function")
    const frame = new Scope(fn.scope)
    try {
      for (const [index, param] of fn.fn.parameters.entries()) {
        const input = param.dotDotDotToken ? args.slice(index) : args[index]
        yield* bind(param.name, input === undefined && param.initializer ? yield* evaluate(param.initializer, frame, fn.thisValue) : input, frame)
      }
      if (!ts.isBlock(fn.fn.body)) {
        return yield* evaluate(fn.fn.body, frame, fn.thisValue)
      }
      yield* statement(fn.fn.body, frame, fn.thisValue)
      return undefined
    } catch (error) {
      if (error instanceof JsReturn) return error.value
      throw error
    } finally {
      callDepth--
    }
  }

  const reference = async function* (expr: Expression, scope: Scope, thisValue: Value): Eval<{ read(): Eval | Value; set(value: Value): void }> {
    if (ts.isIdentifier(expr)) {
      const key = await model.key(expr)
      const declaration = (await model.program.symbolOf(expr))?.valueDeclaration
      return {
        read: () => lookup(expr, scope),
        set: (value) => (scope.owner(key) ?? (declaration ? ambientScope(declaration) : heap.root)).values.set(key, value),
      }
    }
    if (ts.isPropertyAccessExpression(expr) || ts.isElementAccessExpression(expr)) {
      const recv = yield* evaluate(expr.expression, scope, thisValue)
      const property = ts.isPropertyAccessExpression(expr) ? expr.name.text : String(concretePrimitive(yield* evaluate(expr.argumentExpression, scope, thisValue), expr))
      return {
        read: () => read(recv, property, expr),
        set: (value) => write(recv, property, value, expr),
      }
    }
    return limit(expr, "Cannot lower assignment target")
  }

  const evaluate = async function* (expr: Expression, scope: Scope, thisValue?: Value): Eval {
    heap.fuel()
    const e = unwrapExpr(ts, expr)
    const K = ts.SyntaxKind
    if (e.kind === K.TrueKeyword || e.kind === K.FalseKeyword) return e.kind === K.TrueKeyword
    if (e.kind === K.NullKeyword) return null
    if (e.kind === K.ThisKeyword) return thisValue ?? new UnknownValue("The receiver of this is outside the model.")
    if (ts.isStringLiteralLike(e)) return e.text
    if (ts.isNumericLiteral(e)) return Number(e.text)
    if (ts.isBigIntLiteral(e)) return BigInt(e.text.slice(0, -1))
    if (ts.isIdentifier(e)) return yield* lookup(e, scope)
    if (isBody(ts, e)) return new FunctionValue(e, scope, thisValue)
    if (ts.isObjectLiteralExpression(e)) {
      const obj = new ObjectValue("object")
      for (const p of e.properties) {
        if (ts.isSpreadAssignment(p)) {
          const spread = yield* evaluate(p.expression, scope, thisValue)
          if (spread === undefined || spread === null) continue
          if (!(spread instanceof ObjectValue)) return limit(p, "Cannot resolve object spread")
          for (const [key, value] of spread.properties) obj.properties.set(key, value)
          continue
        }
        let name = propertyName(ts, p.name!)
        if (name === undefined && ts.isComputedPropertyName(p.name!)) {
          const keyVal = yield* evaluate(p.name!.expression, scope, thisValue)
          if (typeof keyVal === "string" || typeof keyVal === "number" || typeof keyVal === "bigint") name = String(keyVal)
          else if (keyVal instanceof ApiValue) name = keyVal.name
        }
        if (name === undefined || name === "__proto__") return limit(p, "Cannot lower object member")
        if (ts.isPropertyAssignment(p)) obj.properties.set(name, yield* evaluate(p.initializer, scope, thisValue))
        else if (ts.isShorthandPropertyAssignment(p)) {
          const sym = await model.program.checker.getShorthandAssignmentValueSymbol(p)
          const decl = sym?.valueDeclaration
          const id = decl && "name" in decl && ts.isIdentifier(decl.name as Node) ? (decl.name as Identifier) : p.name
          obj.properties.set(name, yield* lookup(id, scope))
        } else if (ts.isMethodDeclaration(p)) obj.properties.set(name, new FunctionValue(p, scope, obj))
        else return limit(p, "Cannot lower object accessor")
      }
      return obj
    }
    if (ts.isArrayLiteralExpression(e)) return yield* list(e.elements, scope, thisValue)
    if (ts.isPropertyAccessExpression(e) || ts.isElementAccessExpression(e)) {
      const recv = yield* evaluate(e.expression, scope, thisValue)
      if (e.questionDotToken && (recv === null || recv === undefined)) return undefined
      const property = ts.isPropertyAccessExpression(e) ? e.name.text : String(concretePrimitive(yield* evaluate(e.argumentExpression, scope, thisValue), e))
      return read(recv, property, e)
    }
    if (ts.isCallExpression(e) || ts.isNewExpression(e)) {
      const fn = yield* evaluate(e.expression, scope, thisValue)
      if (ts.isCallExpression(e) && e.questionDotToken && (fn === null || fn === undefined)) return undefined
      const args = yield* list(e.arguments ?? [], scope, thisValue)
      if (ts.isNewExpression(e)) {
        if (!(fn instanceof ApiValue)) return limit(e, "Cannot resolve constructor")
        const value = hooks.construct?.(fn, args, e, ctx)
        if (value !== undefined && value !== UNMODELED) return value
        return limit(e, `Cannot lower new ${fn.name}`)
      }
      if (fn instanceof FunctionValue && ts.canHaveModifiers(fn.fn) && ts.getModifiers(fn.fn)?.some((m) => m.kind === K.AsyncKeyword) && !adopted(e)) {
        return limit(e, "Async helper is not consumed by a modeled await")
      }
      return yield* invoke(fn, args, e)
    }
    if (ts.isAwaitExpression(e)) return yield* wait(yield* evaluate(e.expression, scope, thisValue), e)
    if (ts.isConditionalExpression(e)) return yield* evaluate(truth(yield* evaluate(e.condition, scope, thisValue)) ? e.whenTrue : e.whenFalse, scope, thisValue)
    if (ts.isPrefixUnaryExpression(e) || ts.isPostfixUnaryExpression(e)) {
      if (e.operator === K.PlusPlusToken || e.operator === K.MinusMinusToken) {
        const ref = yield* reference(e.operand, scope, thisValue)
        const prev = yield* evaluateResult(ref.read())
        if (typeof prev !== "number") return limit(e, "Cannot lower numeric update")
        const next = e.operator === K.PlusPlusToken ? prev + 1 : prev - 1
        ref.set(next)
        return ts.isPostfixUnaryExpression(e) ? prev : next
      }
      const arg = yield* evaluate(e.operand, scope, thisValue)
      if (e.operator === K.ExclamationToken) return !truth(arg)
      if (e.operator === K.MinusToken && typeof arg === "number") return -arg
      if (e.operator === K.PlusToken && typeof arg === "number") return arg
      return limit(e, "Cannot lower unary expression")
    }
    if (ts.isVoidExpression(e)) {
      yield* evaluate(e.expression, scope, thisValue)
      return undefined
    }
    if (ts.isTypeOfExpression(e)) {
      const arg = yield* evaluate(e.expression, scope, thisValue)
      if (arg instanceof UnknownValue) return arg
      return arg instanceof ApiValue || arg instanceof FunctionValue ? "function" : typeof arg
    }
    if (ts.isTemplateExpression(e)) {
      let str = e.head.text
      for (const span of e.templateSpans) {
        const v = yield* evaluate(span.expression, scope, thisValue)
        if (v instanceof UnknownValue || v instanceof ApiValue) return new UnknownValue(`Dynamic interpolation at line ${model.line(e)}.`)
        str += String(concretePrimitive(v, span.expression)) + span.literal.text
      }
      return str
    }
    if (ts.isBinaryExpression(e)) return yield* binary(e, scope, thisValue)
    return limit(e, `Cannot lower ${K[e.kind]}`)
  }

  const adopted = function (e: Expression): boolean {
    let child: Node = e
    let parent = e.parent
    while (parent && (ts.isParenthesizedExpression(parent) || ts.isAsExpression(parent) || ts.isNonNullExpression(parent) || ts.isSatisfiesExpression(parent))) {
      child = parent
      parent = parent.parent
    }
    return parent !== undefined && (ts.isAwaitExpression(parent) || ts.isReturnStatement(parent) || (ts.isArrowFunction(parent) && parent.body === child))
  }

  const list = async function* (expressions: readonly Expression[], scope: Scope, thisValue: Value): Eval<Value[]> {
    const values: Value[] = []
    for (const expr of expressions) {
      if (ts.isOmittedExpression(expr)) values.push(undefined)
      else if (ts.isSpreadElement(expr)) {
        const spread = yield* evaluate(expr.expression, scope, thisValue)
        if (!Array.isArray(spread) && typeof spread !== "string") return limit(expr, "Cannot resolve iterable spread")
        values.push(...spread)
      } else values.push(yield* evaluate(expr, scope, thisValue))
    }
    return values
  }

  const binary = async function* (e: import("../../../lang/ts").BinaryExpression, scope: Scope, thisValue: Value): Eval {
    const op = e.operatorToken.kind
    const K = ts.SyntaxKind
    if (op === K.EqualsToken || op === K.PlusEqualsToken || op === K.MinusEqualsToken) {
      const ref = yield* reference(unwrapExpr(ts, e.left), scope, thisValue)
      const lhs = op === K.EqualsToken ? undefined : yield* evaluateResult(ref.read())
      const rhs = yield* evaluate(e.right, scope, thisValue)
      const value = op === K.EqualsToken ? rhs : numericOrString(lhs, rhs, op === K.PlusEqualsToken ? "+" : "-", e)
      ref.set(value)
      return value
    }
    const lhs = yield* evaluate(e.left, scope, thisValue)
    if (op === K.AmpersandAmpersandToken) return truth(lhs) ? yield* evaluate(e.right, scope, thisValue) : lhs
    if (op === K.BarBarToken) return truth(lhs) ? lhs : yield* evaluate(e.right, scope, thisValue)
    if (op === K.QuestionQuestionToken) return lhs === undefined || lhs === null ? yield* evaluate(e.right, scope, thisValue) : lhs
    const rhs = yield* evaluate(e.right, scope, thisValue)
    if (lhs instanceof UnknownValue) return lhs
    if (rhs instanceof UnknownValue) return rhs
    if ((lhs instanceof ApiValue || rhs instanceof ApiValue) && op !== K.InstanceOfKeyword)
      return new UnknownValue(`Cannot compare an unresolved external value at line ${model.line(e)}.`)
    if (op === K.CommaToken) return rhs
    if (op === K.EqualsEqualsEqualsToken) return lhs === rhs
    if (op === K.ExclamationEqualsEqualsToken) return lhs !== rhs
    if (op === K.EqualsEqualsToken || op === K.ExclamationEqualsToken) {
      if (typeof lhs !== typeof rhs && lhs != null && rhs != null) return limit(e, "Cannot lower coercive equality")
      const same = lhs === rhs || (lhs == null && rhs == null)
      return op === K.EqualsEqualsToken ? same : !same
    }
    if (op === K.InstanceOfKeyword && rhs instanceof ApiValue && lhs instanceof ObjectValue) return lhs.type === rhs.name || (rhs.name === "Error" && lhs.type.endsWith("Error"))
    if (op === K.PlusToken || op === K.MinusToken || op === K.AsteriskToken || op === K.SlashToken || op === K.PercentToken)
      return numericOrString(lhs, rhs, e.operatorToken.getText(), e)
    if (typeof lhs === "number" && typeof rhs === "number") {
      if (op === K.LessThanToken) return lhs < rhs
      if (op === K.GreaterThanToken) return lhs > rhs
      if (op === K.LessThanEqualsToken) return lhs <= rhs
      if (op === K.GreaterThanEqualsToken) return lhs >= rhs
    }
    return limit(e, `Cannot lower operator ${e.operatorToken.getText()}`)
  }

  const numericOrString = function (lhs: Value, rhs: Value, op: string, e: Expression): Value {
    if (lhs instanceof UnknownValue) return lhs
    if (rhs instanceof UnknownValue) return rhs
    if (op === "+" && (typeof lhs === "string" || typeof rhs === "string")) {
      if (lhs instanceof ApiValue || rhs instanceof ApiValue) return new UnknownValue(`Unresolved string operand at line ${model.line(e)}.`)
      return String(concretePrimitive(lhs, e)) + String(concretePrimitive(rhs, e))
    }
    if (typeof lhs !== "number" || typeof rhs !== "number") return limit(e, "Cannot lower arithmetic operands")
    switch (op) {
      case "+":
        return lhs + rhs
      case "-":
        return lhs - rhs
      case "*":
        return lhs * rhs
      case "/":
        return lhs / rhs
      case "%":
        return lhs % rhs
      default:
        return limit(e, `Cannot lower arithmetic operator ${op}`)
    }
  }

  const statement = async function* (s: Statement, scope: Scope, thisValue?: Value): Eval<void> {
    heap.fuel()
    if (ts.isBlock(s)) {
      const frame = new Scope(scope)
      for (const child of s.statements) yield* statement(child, frame, thisValue)
    } else if (ts.isVariableStatement(s)) {
      for (const v of s.declarationList.declarations) yield* bind(v.name, v.initializer ? yield* evaluate(v.initializer, scope, thisValue) : undefined, scope)
    } else if (ts.isExpressionStatement(s)) {
      const value = yield* evaluate(s.expression, scope, thisValue)
      if (value instanceof PromiseValue && value.chain) {
        if (hooks.detach) hooks.detach(value, s, ctx)
        else limit(s, "Detached Promise chain needs a separate microtask lifetime")
      }
    } else if (ts.isReturnStatement(s)) throw new JsReturn(s.expression ? yield* evaluate(s.expression, scope, thisValue) : undefined)
    else if (ts.isThrowStatement(s)) throw new JsThrow(yield* evaluate(s.expression, scope, thisValue))
    else if (ts.isIfStatement(s)) {
      const next = truth(yield* evaluate(s.expression, scope, thisValue)) ? s.thenStatement : s.elseStatement
      if (next) yield* statement(next, scope, thisValue)
    } else if (ts.isTryStatement(s)) {
      try {
        try {
          yield* statement(s.tryBlock, scope, thisValue)
        } catch (error) {
          if (!(error instanceof JsThrow) || !s.catchClause) throw error
          const frame = new Scope(scope)
          if (s.catchClause.variableDeclaration) yield* bind(s.catchClause.variableDeclaration.name, error.value, frame)
          yield* statement(s.catchClause.block, frame, thisValue)
        }
      } finally {
        if (s.finallyBlock) yield* statement(s.finallyBlock, scope, thisValue)
      }
    } else if (ts.isWhileStatement(s)) {
      while (truth(yield* evaluate(s.expression, scope, thisValue))) yield* statement(s.statement, scope, thisValue)
    } else if (!ts.isEmptyStatement(s) && !ts.isFunctionDeclaration(s) && !ts.isTypeAliasDeclaration(s) && !ts.isInterfaceDeclaration(s)) {
      limit(s, `Cannot lower ${ts.SyntaxKind[s.kind]}`)
    }
  }

  const ctx: RuntimeContext = { model, heap, hooks, actor, execute: statement, evaluate, invoke, read, write, wait, lookup, ambientScope }
  return ctx
}
