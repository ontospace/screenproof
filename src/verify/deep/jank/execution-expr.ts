import type { Identifier, PropertyName } from "typescript"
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

const identifier = (ctx: ExecutionContext, state: State, node: Identifier): Value => {
  const { ts, checker } = ctx.program
  const key = symbolKey(ctx, node, node.text)
  if (state.env.has(key)) return state.env.get(key)
  const importDecl = checker.getSymbolAtLocation(node)?.declarations?.[0]
  if (importDecl && (ts.isImportSpecifier(importDecl) || ts.isNamespaceImport(importDecl) || ts.isImportClause(importDecl))) {
    let root: TsNode = importDecl
    while (!ts.isImportDeclaration(root) && root.parent) root = root.parent
    if (ts.isImportDeclaration(root) && ts.isStringLiteral(root.moduleSpecifier) && root.moduleSpecifier.text === "react")
      return ts.isImportSpecifier(importDecl) ? browserGlobal(importDecl.propertyName?.text ?? importDecl.name.text) : browserGlobal("React")
  }
  const declaration = ctx.program.symbolOf(node)?.valueDeclaration
  if (declaration && isFunctionNode(ctx.program, declaration)) return callRef(declaration)
  if (!declaration || declaration.getSourceFile().fileName.includes("/__sp_dataflow_lib/")) return browserGlobal(node.text)
  return { kind: "external", id: key }
}

const evaluateList = (ctx: ExecutionContext, state: State, expressions: readonly TsExpression[]): ValueList[] =>
  expressions.reduce<ValueList[]>(
    (paths, expression) =>
      capPaths(
        ctx,
        paths.flatMap(({ state: current, values }) => evaluate(ctx, current, expression).map((p) => ({ state: p.state, values: [...values, p.value] })))
      ),
    [{ state, values: [] }]
  )

const nameOf = (ctx: ExecutionContext, state: State, name: PropertyName): Path[] => {
  const { ts } = ctx.program
  if (ts.isComputedPropertyName(name)) return evaluate(ctx, state, name.expression)
  return [{ state, value: name.text }]
}

const evaluateObject = (ctx: ExecutionContext, state: State, node: import("typescript").ObjectLiteralExpression): Path[] => {
  const { ts } = ctx.program
  const receiver: Reference = { kind: "object", id: fresh(ctx, "object") }
  const paths = node.properties.reduce<State[]>(
    (states, property) =>
      capPaths(
        ctx,
        states.flatMap((current) => {
          if (ts.isSpreadAssignment(property)) {
            return evaluate(ctx, current, property.expression).map((p) => {
              if (!isReference(p.value) || p.value.kind !== "object") issue(p.state, "Object spread source cannot be resolved.")
              else for (const [key, value] of p.state.heap.get(p.value.id) ?? []) putProperty(p.state, receiver, key, value)
              return p.state
            })
          }
          if (ts.isShorthandPropertyAssignment(property)) {
            putProperty(current, receiver, property.name.text, identifier(ctx, current, property.name))
            return [current]
          }
          if (ts.isMethodDeclaration(property) && isFunctionNode(ctx.program, property)) {
            return nameOf(ctx, current, property.name).map((p) => {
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
          return nameOf(ctx, current, property.name).flatMap((name) =>
            evaluate(ctx, name.state, property.initializer).map((p) => {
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

const properties = (
  ctx: ExecutionContext,
  state: State,
  node: import("typescript").PropertyAccessExpression | import("typescript").ElementAccessExpression
): { readonly state: State; readonly recv: Value; readonly key: string | undefined }[] => {
  const { ts } = ctx.program
  return evaluate(ctx, state, node.expression).flatMap((p) => {
    const receivers = node.questionDotToken === undefined ? [{ state: p.state, answer: false }] : branch(p.state, nullish(p.value))
    return receivers.flatMap(({ state: current, answer }) => {
      if (answer) return [{ state: current, recv: undefined as Value, key: undefined }]
      if (ts.isPropertyAccessExpression(node)) return [{ state: current, recv: p.value, key: node.name.text }]
      return evaluate(ctx, current, node.argumentExpression).map((key) => ({ state: key.state, recv: p.value, key: keyOf(key.value) }))
    })
  })
}

type Target = { readonly state: State; readonly get: () => Value; readonly put: (state: State, value: Value) => void }

const targets = (ctx: ExecutionContext, state: State, expr: TsExpression): Target[] => {
  const { ts } = ctx.program
  const node = unwrapExpr(ts, expr)
  if (ts.isIdentifier(node)) {
    const key = symbolKey(ctx, node, node.text)
    return [{ state, get: () => identifier(ctx, state, node), put: (s, v) => s.env.set(key, v) }]
  }
  if (ts.isPropertyAccessExpression(node) || ts.isElementAccessExpression(node)) {
    return properties(ctx, state, node).map((p) => {
      const { recv, key } = p
      if (key !== undefined && isReference(recv)) {
        return { state: p.state, get: () => readProperty(ctx, p.state, node, recv, key), put: (s, v) => writeProperty(s, node, recv, key, v) }
      }
      issue(p.state, "Assignment receiver or property key is unresolved.")
      return { state: p.state, get: () => unknown(fresh(ctx, "assignment")), put: () => {} }
    })
  }
  issue(state, `Assignment form ${ts.SyntaxKind[node.kind]} cannot be lowered.`)
  return [{ state, get: () => undefined, put: () => {} }]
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

const binary = (ctx: ExecutionContext, state: State, node: import("typescript").BinaryExpression): Path[] => {
  const k = ctx.program.ts.SyntaxKind
  const op = node.operatorToken.kind
  if (op >= k.FirstAssignment && op <= k.LastAssignment) {
    return targets(ctx, state, node.left).flatMap((target) => {
      const prior = op === k.EqualsToken ? undefined : target.get()
      const logical = op === k.AmpersandAmpersandEqualsToken || op === k.BarBarEqualsToken || op === k.QuestionQuestionEqualsToken
      const assignTest = op === k.QuestionQuestionEqualsToken ? nullish(prior) : op === k.BarBarEqualsToken ? negate(truth(prior)) : truth(prior)
      return (logical ? branch(target.state, assignTest) : [{ state: target.state, answer: true }]).flatMap((p) => {
        if (!p.answer) return [{ state: p.state, value: prior }]
        return evaluate(ctx, p.state, node.right).map((rhs) => {
          const value = logical || op === k.EqualsToken ? rhs.value : primitiveOperation(ctx, op, prior, rhs.value)
          if (rhs.state.completion === "normal") target.put(rhs.state, value)
          return { state: rhs.state, value }
        })
      })
    })
  }
  return evaluate(ctx, state, node.left).flatMap((left) => {
    if (op === k.AmpersandAmpersandToken || op === k.BarBarToken || op === k.QuestionQuestionToken) {
      const test = op === k.QuestionQuestionToken ? nullish(left.value) : op === k.BarBarToken ? negate(truth(left.value)) : truth(left.value)
      return branch(left.state, test).flatMap((p) => (p.answer ? evaluate(ctx, p.state, node.right) : [{ state: p.state, value: left.value }]))
    }
    return evaluate(ctx, left.state, node.right).map((right) => ({ state: right.state, value: primitiveOperation(ctx, op, left.value, right.value) }))
  })
}

export const invoke = (ctx: ExecutionContext, state: State, node: TsNode, fn: Value, args: readonly Value[]): Path[] => {
  if (state.completion !== "normal") return [{ state, value: undefined }]
  if (isKind(fn, "function")) return ctx.execFunction(state, fn, args)
  if (isKind(fn, "builtin")) {
    if (fn.api.startsWith("array.") && ITERATORS.has(fn.api.slice(6))) return ctx.iterateCall(state, node, fn, args)
    return [{ state, value: executeBuiltin(ctx, state, node, fn, args) }]
  }
  issue(state, `Opaque call at line ${node.getSourceFile().getLineAndCharacterOfPosition(node.getStart()).line + 1}.`)
  return [{ state, value: { kind: "data", id: fresh(ctx, "opaque result") } }]
}

const call = (ctx: ExecutionContext, state: State, node: import("typescript").CallExpression | import("typescript").NewExpression): Path[] => {
  const optional = ctx.program.ts.isCallExpression(node) && node.questionDotToken !== undefined
  return evaluate(ctx, state, node.expression).flatMap((callee) => {
    const branches = optional ? branch(callee.state, nullish(callee.value)) : [{ state: callee.state, answer: false }]
    return branches.flatMap((p) => {
      if (p.answer) return [{ state: p.state, value: undefined }]
      if (node.arguments?.some((arg) => ctx.program.ts.isSpreadElement(arg))) issue(p.state, "Spread call arguments cannot be lowered.")
      return evaluateList(ctx, p.state, node.arguments ?? []).flatMap((args) => invoke(ctx, args.state, node, callee.value, args.values))
    })
  })
}

const jsx = (ctx: ExecutionContext, state: State, node: import("typescript").JsxElement | import("typescript").JsxSelfClosingElement): Path[] => {
  const { ts } = ctx.program
  const opening = ts.isJsxElement(node) ? node.openingElement : node
  emit(state, opening, { kind: "jsx", property: "", value: undefined, heap: state.heap })
  const target: Reference | undefined = ts.isIdentifier(opening.tagName) && /^[a-z]/.test(opening.tagName.text) ? { kind: "dom", id: fresh(ctx, opening.tagName.text) } : undefined
  const props = opening.attributes.properties
  const states = props.reduce<State[]>(
    (paths, prop) =>
      paths.flatMap((current) => {
        if (ts.isJsxSpreadAttribute(prop)) {
          return evaluate(ctx, current, prop.expression).map((p) => {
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
              : evaluate(ctx, current, ts.isJsxExpression(init) ? init.expression! : init)
        return evaluated.map((p) => {
          emit(p.state, prop, { kind: "jsx", property: prop.name.getText(), value: p.value, heap: p.state.heap, ...(target ? { target } : {}) })
          return p.state
        })
      }),
    [state]
  )
  return states.flatMap((p) => {
    const children = ts.isJsxElement(node)
      ? node.children.flatMap((child) => (ts.isJsxText(child) ? [] : ts.isJsxExpression(child) ? (child.expression === undefined ? [] : [child.expression]) : [child]))
      : []
    return evaluateList(ctx, p, children).map((value) => ({ state: value.state, value: { kind: "object", id: fresh(ctx, "jsx") } }))
  })
}

export const evaluate = (ctx: ExecutionContext, state: State, raw: TsExpression): Path[] => {
  if (state.completion !== "normal" || expressionCut(ctx, state)) return [{ state, value: undefined }]
  const { ts } = ctx.program
  const node = unwrapExpr(ts, raw)
  const k = ts.SyntaxKind
  const one = (value: Value): Path[] => [{ state, value }]
  if (ts.isIdentifier(node)) return one(identifier(ctx, state, node))
  if (ts.isStringLiteralLike(node)) return one(node.text)
  if (ts.isNumericLiteral(node)) return one(Number(node.text))
  if (node.kind === k.TrueKeyword || node.kind === k.FalseKeyword) return one(node.kind === k.TrueKeyword)
  if (node.kind === k.NullKeyword) return one(null)
  if (isFunctionNode(ctx.program, node)) return one({ ...callRef(node), id: fresh(ctx, "function") })
  if (ts.isPropertyAccessExpression(node) || ts.isElementAccessExpression(node)) {
    return properties(ctx, state, node).map((p) => {
      if (p.key !== undefined) return { state: p.state, value: readProperty(ctx, p.state, node, p.recv, p.key) }
      if (p.recv !== undefined) issue(p.state, "Computed member key cannot be resolved.")
      return { state: p.state, value: undefined }
    })
  }
  if (ts.isCallExpression(node) || ts.isNewExpression(node)) return capPaths(ctx, call(ctx, state, node))
  if (ts.isBinaryExpression(node)) return capPaths(ctx, binary(ctx, state, node))
  if (ts.isConditionalExpression(node)) {
    return capPaths(
      ctx,
      evaluate(ctx, state, node.condition).flatMap((p) => branch(p.state, truth(p.value)).flatMap((b) => evaluate(ctx, b.state, b.answer ? node.whenTrue : node.whenFalse)))
    )
  }
  if (ts.isAwaitExpression(node)) {
    return evaluate(ctx, state, node.expression).map((p) => {
      if (p.state.completion === "normal") emit(p.state, node, { kind: "yield", mayRunTask: !isScalar(p.value), ambient: cloneState(p.state) })
      return p
    })
  }
  if (ts.isVoidExpression(node)) return evaluate(ctx, state, node.expression).map((p) => ({ state: p.state, value: undefined }))
  if (ts.isTypeOfExpression(node)) {
    return evaluate(ctx, state, node.expression).map((p) => ({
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
      return targets(ctx, state, node.operand).map((target) => {
        const old = target.get()
        const numeric = isScalar(old) ? Number(old) : unknown(fresh(ctx, "coercion"), "number", false, true)
        const value = primitiveOperation(ctx, node.operator === k.PlusPlusToken ? k.PlusToken : k.MinusToken, numeric, 1)
        target.put(target.state, value)
        return { state: target.state, value: ts.isPostfixUnaryExpression(node) ? numeric : value }
      })
    }
    return evaluate(ctx, state, node.operand).map((p) => {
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
      node.elements.reduce<ValueList[]>(
        (paths, element) =>
          paths.flatMap((p) => {
            if (ts.isOmittedExpression(element)) return [{ state: p.state, values: [...p.values, undefined] }]
            return evaluate(ctx, p.state, ts.isSpreadElement(element) ? element.expression : element).map((value) => {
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
  if (ts.isObjectLiteralExpression(node)) return evaluateObject(ctx, state, node)
  if (ts.isTemplateExpression(node)) {
    return evaluateList(
      ctx,
      state,
      node.templateSpans.map((span) => span.expression)
    ).map((p) => ({
      state: p.state,
      value: p.values.every(isScalar)
        ? node.templateSpans.reduce((previous, span, i) => previous + String(p.values[i]) + span.literal.text, node.head.text)
        : unknown(fresh(ctx, "template"), "string"),
    }))
  }
  if (ts.isJsxElement(node) || ts.isJsxSelfClosingElement(node)) return jsx(ctx, state, node)
  if (ts.isJsxFragment(node)) {
    const children = node.children.flatMap((child) => (ts.isJsxText(child) ? [] : ts.isJsxExpression(child) ? (child.expression === undefined ? [] : [child.expression]) : [child]))
    return evaluateList(ctx, state, children).map((p) => ({ state: p.state, value: { kind: "object", id: fresh(ctx, "jsx fragment") } }))
  }
  issue(state, `Expression ${ts.SyntaxKind[node.kind]} cannot be lowered.`)
  return one(unknown(fresh(ctx, "expression"), "any", false, true))
}
