import { flatMapAsync, mapAsync, reduceAsync } from "../../../lang/ts/async"
import type { Identifier, PropertyName } from "../../../lang/ts"
import { unwrapExpr, type TsExpression, type TsNode } from "../../ast-utils"
import { allocateArray, browserGlobal, executeBuiltin, expressionCut, ITERATORS, readProperty, writeProperty } from "./execution-browser"
import {
  callRef,
  cloneState,
  constrain,
  emit,
  fresh,
  isFunctionNode,
  isKind,
  isReference,
  isScalar,
  issue,
  keyOf,
  negate,
  nullish,
  putProperty,
  strictEquals,
  symbolKey,
  truth,
  unknown,
  type ExecutionContext,
  type NumericComparison,
  type Path,
  type Reference,
  type State,
  type Value,
} from "./execution-values"

type ValueList = { readonly state: State; readonly values: readonly Value[] }

export const capPaths = <T>(ctx: ExecutionContext, values: T[]): T[] => {
  if (values.length <= ctx.maxPaths) return values
  ctx.truncated = true
  return values.slice(0, ctx.maxPaths)
}

export const branch = (state: State, test: ReturnType<typeof truth>): readonly { state: State; answer: boolean }[] =>
  [true, false].flatMap((answer) => {
    const constrained = constrain(state, test, answer)
    return constrained === undefined ? [] : [{ state: constrained, answer }]
  })

const identifier = async (ctx: ExecutionContext, state: State, node: Identifier): Promise<Value> => {
  const { ts, checker } = ctx.program
  const key = await symbolKey(ctx, node, node.text)
  if (state.env.has(key)) return state.env.get(key)
  const importDecl = (await checker.getSymbolAtLocation(node))?.declarations?.[0]
  if (importDecl && (ts.isImportSpecifier(importDecl) || ts.isNamespaceImport(importDecl) || ts.isImportClause(importDecl))) {
    let root: TsNode = importDecl
    while (!ts.isImportDeclaration(root) && root.parent) root = root.parent
    if (ts.isImportDeclaration(root) && ts.isStringLiteral(root.moduleSpecifier) && root.moduleSpecifier.text === "react")
      return ts.isImportSpecifier(importDecl) ? browserGlobal(importDecl.propertyName?.text ?? importDecl.name.text) : browserGlobal("React")
  }
  const declaration = (await ctx.program.symbolOf(node))?.valueDeclaration
  if (declaration && isFunctionNode(ctx.program, declaration)) return callRef(declaration)
  if (!declaration || declaration.getSourceFile().fileName.includes("/__sp_dataflow_lib/")) return browserGlobal(node.text)
  return { kind: "external", id: key }
}

const evaluateList = async (ctx: ExecutionContext, state: State, expressions: readonly TsExpression[]): Promise<ValueList[]> =>
  await reduceAsync<TsExpression, ValueList[]>(
    expressions,
    async (paths, expression) =>
      capPaths(
        ctx,
        await flatMapAsync(paths, async ({ state: current, values }) => (await evaluate(ctx, current, expression)).map((p) => ({ state: p.state, values: [...values, p.value] })))
      ),
    [{ state, values: [] }]
  )

const nameOf = async (ctx: ExecutionContext, state: State, name: PropertyName): Promise<Path[]> => {
  const { ts } = ctx.program
  if (ts.isComputedPropertyName(name)) return await evaluate(ctx, state, name.expression)
  return [{ state, value: name.text }]
}

const evaluateObject = async (ctx: ExecutionContext, state: State, node: import("../../../lang/ts").ObjectLiteralExpression): Promise<Path[]> => {
  const { ts } = ctx.program
  const receiver: Reference = { kind: "object", id: fresh(ctx, "object") }
  const paths = await reduceAsync(
    node.properties,
    async (states, property) =>
      capPaths(
        ctx,
        await flatMapAsync(states, async (current) => {
          if (ts.isSpreadAssignment(property)) {
            return (await evaluate(ctx, current, property.expression)).map((p) => {
              if (!isReference(p.value) || p.value.kind !== "object") issue(p.state, "Object spread source cannot be resolved.")
              else for (const [key, value] of p.state.heap.get(p.value.id) ?? []) putProperty(p.state, receiver, key, value)
              return p.state
            })
          }
          if (ts.isShorthandPropertyAssignment(property)) {
            putProperty(current, receiver, property.name.text, await identifier(ctx, current, property.name))
            return [current]
          }
          if (ts.isMethodDeclaration(property) && isFunctionNode(ctx.program, property)) {
            return (await nameOf(ctx, current, property.name)).map((p) => {
              const key = keyOf(p.value)
              if (key !== undefined) putProperty(p.state, receiver, key, callRef(property))
              else issue(p.state, "Object method has an unresolved computed name.")
              return p.state
            })
          }
          if (!ts.isPropertyAssignment(property)) {
            issue(current, "Object accessor cannot be lowered.")
            return [current]
          }
          return await flatMapAsync(await nameOf(ctx, current, property.name), async (name) =>
            (await evaluate(ctx, name.state, property.initializer)).map((p) => {
              const key = keyOf(name.value)
              if (key !== undefined) putProperty(p.state, receiver, key, p.value)
              else issue(p.state, "Object property has an unresolved computed name.")
              return p.state
            })
          )
        })
      ),
    [state]
  )
  return paths.map((next) => ({ state: next, value: receiver }))
}

const properties = async (
  ctx: ExecutionContext,
  state: State,
  node: import("../../../lang/ts").PropertyAccessExpression | import("../../../lang/ts").ElementAccessExpression
): Promise<{ readonly state: State; readonly recv: Value; readonly key: string | undefined }[]> => {
  const { ts } = ctx.program
  return await flatMapAsync(await evaluate(ctx, state, node.expression), async (p) => {
    const receivers = node.questionDotToken === undefined ? [{ state: p.state, answer: false }] : branch(p.state, nullish(p.value))
    return await flatMapAsync(receivers, async ({ state: current, answer }) => {
      if (answer) return [{ state: current, recv: undefined as Value, key: undefined }]
      if (ts.isPropertyAccessExpression(node)) return [{ state: current, recv: p.value, key: node.name.text }]
      return (await evaluate(ctx, current, node.argumentExpression)).map((key) => ({ state: key.state, recv: p.value, key: keyOf(key.value) }))
    })
  })
}

type Target = { readonly state: State; readonly get: () => Promise<Value>; readonly put: (state: State, value: Value) => void }

const targets = async (ctx: ExecutionContext, state: State, expr: TsExpression): Promise<Target[]> => {
  const { ts } = ctx.program
  const node = unwrapExpr(ts, expr)
  if (ts.isIdentifier(node)) {
    const key = await symbolKey(ctx, node, node.text)
    return [{ state, get: async () => await identifier(ctx, state, node), put: (s, v) => s.env.set(key, v) }]
  }
  if (ts.isPropertyAccessExpression(node) || ts.isElementAccessExpression(node)) {
    return (await properties(ctx, state, node)).map((p) => {
      const { recv, key } = p
      if (key !== undefined && isReference(recv)) {
        return { state: p.state, get: async () => readProperty(ctx, p.state, node, recv, key), put: (s, v) => writeProperty(s, node, recv, key, v) }
      }
      issue(p.state, "Assignment receiver or property key is unresolved.")
      return { state: p.state, get: async () => unknown(fresh(ctx, "assignment")), put: () => {} }
    })
  }
  issue(state, `Assignment form ${ts.SyntaxKind[node.kind]} cannot be lowered.`)
  return [{ state, get: async () => undefined, put: () => {} }]
}

const primitiveOperation = (ctx: ExecutionContext, kind: TsNode["kind"], left: Value, right: Value): Value => {
  const k = ctx.program.ts.SyntaxKind
  if (kind === k.EqualsEqualsEqualsToken || kind === k.ExclamationEqualsEqualsToken) {
    const equality = strictEquals(left, right)
    return kind === k.EqualsEqualsEqualsToken ? equality : negate(truth(equality))
  }
  if (kind === k.CommaToken) return right
  const comparison: NumericComparison | undefined =
    kind === k.LessThanToken ? "<" : kind === k.LessThanEqualsToken ? "<=" : kind === k.GreaterThanToken ? ">" : kind === k.GreaterThanEqualsToken ? ">=" : undefined
  if (comparison !== undefined) {
    if (isKind(left, "unknown") && left.domain === "number" && typeof right === "number")
      return { kind: "predicate", value: left, test: comparison, expected: right, negated: false }
    if (isKind(right, "unknown") && right.domain === "number" && typeof left === "number") {
      const reverse: Record<NumericComparison, NumericComparison> = { "<": ">", "<=": ">=", ">": "<", ">=": "<=" }
      return { kind: "predicate", value: right, test: reverse[comparison], expected: left, negated: false }
    }
  }
  if (!isScalar(left) || !isScalar(right)) {
    const iterationDependent = (isKind(left, "unknown") && left.iterationDependent === true) || (isKind(right, "unknown") && right.iterationDependent === true)
    return unknown(fresh(ctx, "operator"), "any", iterationDependent, true)
  }
  const a = Number(left),
    b = Number(right)
  switch (kind) {
    case k.PlusToken:
    case k.PlusEqualsToken:
      return typeof left === "string" || typeof right === "string" ? String(left) + String(right) : a + b
    case k.MinusToken:
    case k.MinusEqualsToken:
      return a - b
    case k.AsteriskToken:
    case k.AsteriskEqualsToken:
      return a * b
    case k.AsteriskAsteriskToken:
    case k.AsteriskAsteriskEqualsToken:
      return a ** b
    case k.SlashToken:
    case k.SlashEqualsToken:
      return a / b
    case k.PercentToken:
    case k.PercentEqualsToken:
      return a % b
    case k.LessThanToken:
      return typeof left === "string" && typeof right === "string" ? left < right : a < b
    case k.LessThanEqualsToken:
      return typeof left === "string" && typeof right === "string" ? left <= right : a <= b
    case k.GreaterThanToken:
      return typeof left === "string" && typeof right === "string" ? left > right : a > b
    case k.GreaterThanEqualsToken:
      return typeof left === "string" && typeof right === "string" ? left >= right : a >= b
    case k.EqualsEqualsToken:
      return left === right || (left == null && right == null) || (left != null && right != null && a === b)
    case k.ExclamationEqualsToken:
      return !primitiveOperation(ctx, k.EqualsEqualsToken, left, right)
    case k.BarToken:
    case k.BarEqualsToken:
      return a | b
    case k.AmpersandToken:
    case k.AmpersandEqualsToken:
      return a & b
    case k.CaretToken:
    case k.CaretEqualsToken:
      return a ^ b
    case k.LessThanLessThanToken:
    case k.LessThanLessThanEqualsToken:
      return a << b
    case k.GreaterThanGreaterThanToken:
    case k.GreaterThanGreaterThanEqualsToken:
      return a >> b
    case k.GreaterThanGreaterThanGreaterThanToken:
    case k.GreaterThanGreaterThanGreaterThanEqualsToken:
      return a >>> b
    default:
      return unknown(fresh(ctx, "operator"), "any", false, true)
  }
}

const binary = async (ctx: ExecutionContext, state: State, node: import("../../../lang/ts").BinaryExpression): Promise<Path[]> => {
  const k = ctx.program.ts.SyntaxKind
  const op = node.operatorToken.kind
  if (op >= k.FirstAssignment && op <= k.LastAssignment) {
    return await flatMapAsync(await targets(ctx, state, node.left), async (target) => {
      const prior = op === k.EqualsToken ? undefined : await target.get()
      const logical = op === k.AmpersandAmpersandEqualsToken || op === k.BarBarEqualsToken || op === k.QuestionQuestionEqualsToken
      const assignTest = op === k.QuestionQuestionEqualsToken ? nullish(prior) : op === k.BarBarEqualsToken ? negate(truth(prior)) : truth(prior)
      return await flatMapAsync(logical ? branch(target.state, assignTest) : [{ state: target.state, answer: true }], async (p) => {
        if (!p.answer) return [{ state: p.state, value: prior }]
        return (await evaluate(ctx, p.state, node.right)).map((rhs) => {
          const value = logical || op === k.EqualsToken ? rhs.value : primitiveOperation(ctx, op, prior, rhs.value)
          if (rhs.state.completion === "normal") target.put(rhs.state, value)
          return { state: rhs.state, value }
        })
      })
    })
  }
  return await flatMapAsync(await evaluate(ctx, state, node.left), async (left) => {
    if (op === k.AmpersandAmpersandToken || op === k.BarBarToken || op === k.QuestionQuestionToken) {
      const test = op === k.QuestionQuestionToken ? nullish(left.value) : op === k.BarBarToken ? negate(truth(left.value)) : truth(left.value)
      return await flatMapAsync(branch(left.state, test), async (p) => (p.answer ? await evaluate(ctx, p.state, node.right) : [{ state: p.state, value: left.value }]))
    }
    return (await evaluate(ctx, left.state, node.right)).map((right) => ({ state: right.state, value: primitiveOperation(ctx, op, left.value, right.value) }))
  })
}

export const invoke = async (ctx: ExecutionContext, state: State, node: TsNode, fn: Value, args: readonly Value[]): Promise<Path[]> => {
  if (state.completion !== "normal") return [{ state, value: undefined }]
  if (isKind(fn, "function")) return await ctx.execFunction(state, fn, args)
  if (isKind(fn, "builtin")) {
    if (fn.api.startsWith("array.") && ITERATORS.has(fn.api.slice(6))) return await ctx.iterateCall(state, node, fn, args)
    return [{ state, value: executeBuiltin(ctx, state, node, fn, args) }]
  }
  issue(state, `Opaque call at line ${node.getSourceFile().getLineAndCharacterOfPosition(node.getStart()).line + 1}.`)
  return [{ state, value: { kind: "data", id: fresh(ctx, "opaque result") } }]
}

const call = async (ctx: ExecutionContext, state: State, node: import("../../../lang/ts").CallExpression | import("../../../lang/ts").NewExpression): Promise<Path[]> => {
  const optional = ctx.program.ts.isCallExpression(node) && node.questionDotToken !== undefined
  return await flatMapAsync(await evaluate(ctx, state, node.expression), async (callee) => {
    const branches = optional ? branch(callee.state, nullish(callee.value)) : [{ state: callee.state, answer: false }]
    return await flatMapAsync(branches, async (p) => {
      if (p.answer) return [{ state: p.state, value: undefined }]
      if (node.arguments?.some((arg) => ctx.program.ts.isSpreadElement(arg))) issue(p.state, "Spread call arguments cannot be lowered.")
      return await flatMapAsync(await evaluateList(ctx, p.state, node.arguments ?? []), async (args) => await invoke(ctx, args.state, node, callee.value, args.values))
    })
  })
}

const jsx = async (ctx: ExecutionContext, state: State, node: import("../../../lang/ts").JsxElement | import("../../../lang/ts").JsxSelfClosingElement): Promise<Path[]> => {
  const { ts } = ctx.program
  const opening = ts.isJsxElement(node) ? node.openingElement : node
  emit(state, opening, { kind: "jsx", property: "", value: undefined, heap: state.heap })
  const target: Reference | undefined = ts.isIdentifier(opening.tagName) && /^[a-z]/.test(opening.tagName.text) ? { kind: "dom", id: fresh(ctx, opening.tagName.text) } : undefined
  const props = opening.attributes.properties
  const states = await reduceAsync(
    props,
    async (paths, prop) =>
      await flatMapAsync(paths, async (current) => {
        if (ts.isJsxSpreadAttribute(prop)) {
          return (await evaluate(ctx, current, prop.expression)).map((p) => {
            if (!isReference(p.value) || p.value.kind !== "object") issue(p.state, "JSX spread attributes cannot be resolved.")
            else
              for (const [property, value] of p.state.heap.get(p.value.id) ?? [])
                emit(p.state, prop, { kind: "jsx", property, value, heap: p.state.heap, ...(target ? { target } : {}) })
            return p.state
          })
        }
        const init = prop.initializer
        const evaluated =
          init === undefined
            ? [{ state: current, value: true }]
            : ts.isJsxExpression(init) && init.expression === undefined
              ? [{ state: current, value: undefined }]
              : await evaluate(ctx, current, ts.isJsxExpression(init) ? init.expression! : init)
        return evaluated.map((p) => {
          emit(p.state, prop, { kind: "jsx", property: prop.name.getText(), value: p.value, heap: p.state.heap, ...(target ? { target } : {}) })
          return p.state
        })
      }),
    [state]
  )
  return await flatMapAsync(states, async (p) => {
    const children = ts.isJsxElement(node)
      ? node.children.flatMap((child) => (ts.isJsxText(child) ? [] : ts.isJsxExpression(child) ? (child.expression === undefined ? [] : [child.expression]) : [child]))
      : []
    return (await evaluateList(ctx, p, children)).map((value) => ({ state: value.state, value: { kind: "object", id: fresh(ctx, "jsx") } }))
  })
}

export const evaluate = async (ctx: ExecutionContext, state: State, raw: TsExpression): Promise<Path[]> => {
  if (state.completion !== "normal" || expressionCut(ctx, state)) return [{ state, value: undefined }]
  const { ts } = ctx.program
  const node = unwrapExpr(ts, raw)
  const k = ts.SyntaxKind
  const one = (value: Value): Path[] => [{ state, value }]
  if (ts.isIdentifier(node)) return one(await identifier(ctx, state, node))
  if (ts.isStringLiteralLike(node)) return one(node.text)
  if (ts.isNumericLiteral(node)) return one(Number(node.text))
  if (node.kind === k.TrueKeyword || node.kind === k.FalseKeyword) return one(node.kind === k.TrueKeyword)
  if (node.kind === k.NullKeyword) return one(null)
  if (isFunctionNode(ctx.program, node)) return one({ ...callRef(node), id: fresh(ctx, "function") })
  if (ts.isPropertyAccessExpression(node) || ts.isElementAccessExpression(node)) {
    return (await properties(ctx, state, node)).map((p) => {
      if (p.key !== undefined) return { state: p.state, value: readProperty(ctx, p.state, node, p.recv, p.key) }
      if (p.recv !== undefined) issue(p.state, "Computed member key cannot be resolved.")
      return { state: p.state, value: undefined }
    })
  }
  if (ts.isCallExpression(node) || ts.isNewExpression(node)) return capPaths(ctx, await call(ctx, state, node))
  if (ts.isBinaryExpression(node)) return capPaths(ctx, await binary(ctx, state, node))
  if (ts.isConditionalExpression(node)) {
    return capPaths(
      ctx,
      await flatMapAsync(
        await evaluate(ctx, state, node.condition),
        async (p) => await flatMapAsync(branch(p.state, truth(p.value)), async (b) => await evaluate(ctx, b.state, b.answer ? node.whenTrue : node.whenFalse))
      )
    )
  }
  if (ts.isAwaitExpression(node)) {
    return (await evaluate(ctx, state, node.expression)).map((p) => {
      if (p.state.completion === "normal") emit(p.state, node, { kind: "yield", mayRunTask: !isScalar(p.value), ambient: cloneState(p.state) })
      return p
    })
  }
  if (ts.isVoidExpression(node)) return (await evaluate(ctx, state, node.expression)).map((p) => ({ state: p.state, value: undefined }))
  if (ts.isTypeOfExpression(node)) {
    return (await evaluate(ctx, state, node.expression)).map((p) => ({
      state: p.state,
      value: isScalar(p.value)
        ? typeof p.value
        : isKind(p.value, "function") || isKind(p.value, "builtin")
          ? "function"
          : isReference(p.value)
            ? "object"
            : unknown(fresh(ctx, "typeof"), "string", false, true),
    }))
  }
  if (ts.isPrefixUnaryExpression(node) || ts.isPostfixUnaryExpression(node)) {
    if (node.operator === k.PlusPlusToken || node.operator === k.MinusMinusToken) {
      return await mapAsync(await targets(ctx, state, node.operand), async (target) => {
        const old = await target.get()
        const numeric = isScalar(old) ? Number(old) : unknown(fresh(ctx, "coercion"), "number", false, true)
        const value = primitiveOperation(ctx, node.operator === k.PlusPlusToken ? k.PlusToken : k.MinusToken, numeric, 1)
        target.put(target.state, value)
        return { state: target.state, value: ts.isPostfixUnaryExpression(node) ? numeric : value }
      })
    }
    return (await evaluate(ctx, state, node.operand)).map((p) => {
      if (node.operator === k.ExclamationToken) return { state: p.state, value: negate(truth(p.value)) }
      const numeric = isScalar(p.value) ? Number(p.value) : undefined
      return {
        state: p.state,
        value:
          numeric === undefined
            ? unknown(fresh(ctx, "coercion"), "number", false, true)
            : node.operator === k.MinusToken
              ? -numeric
              : node.operator === k.TildeToken
                ? ~numeric
                : numeric,
      }
    })
  }
  if (ts.isArrayLiteralExpression(node)) {
    return capPaths(
      ctx,
      await reduceAsync<TsExpression, ValueList[]>(
        node.elements,
        async (paths, element) =>
          await flatMapAsync(paths, async (p) => {
            if (ts.isOmittedExpression(element)) return [{ state: p.state, values: [...p.values, undefined] }]
            return (await evaluate(ctx, p.state, ts.isSpreadElement(element) ? element.expression : element)).map((value) => {
              if (!ts.isSpreadElement(element)) return { state: value.state, values: [...p.values, value.value] }
              if (isReference(value.value) && value.value.kind === "array") {
                const recv = value.value
                const items = Array.from({ length: recv.length ?? 0 }, (_, i) => readProperty(ctx, value.state, element, recv, String(i), false))
                return { state: value.state, values: [...p.values, ...items] }
              }
              issue(value.state, "Array spread iterable cannot be resolved.")
              return { state: value.state, values: p.values }
            })
          }),
        [{ state, values: [] }]
      )
    ).map((p) => ({ state: p.state, value: allocateArray(ctx, p.state, p.values) }))
  }
  if (ts.isObjectLiteralExpression(node)) return await evaluateObject(ctx, state, node)
  if (ts.isTemplateExpression(node)) {
    return (
      await evaluateList(
        ctx,
        state,
        node.templateSpans.map((span) => span.expression)
      )
    ).map((p) => ({
      state: p.state,
      value: p.values.every(isScalar)
        ? node.templateSpans.reduce((previous, span, i) => previous + String(p.values[i]) + span.literal.text, node.head.text)
        : unknown(fresh(ctx, "template"), "string"),
    }))
  }
  if (ts.isJsxElement(node) || ts.isJsxSelfClosingElement(node)) return await jsx(ctx, state, node)
  if (ts.isJsxFragment(node)) {
    const children = node.children.flatMap((child) => (ts.isJsxText(child) ? [] : ts.isJsxExpression(child) ? (child.expression === undefined ? [] : [child.expression]) : [child]))
    return (await evaluateList(ctx, state, children)).map((p) => ({ state: p.state, value: { kind: "object", id: fresh(ctx, "jsx fragment") } }))
  }
  issue(state, `Expression ${ts.SyntaxKind[node.kind]} cannot be lowered.`)
  return one(unknown(fresh(ctx, "expression"), "any", false, true))
}
