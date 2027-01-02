import { flatMapAsync } from "../../lang/ts/async"
import type { AccessExpression, BinaryExpression, CallExpression, Expression, NewExpression, Node, ObjectLiteralExpression, TemplateExpression } from "../../lang/ts"
import { propertyKey, readObjectFields, type Execution } from "./execute"
import { lowerJsx } from "./jsx"
import {
  allocate,
  attachIssue,
  branch,
  cap,
  isError,
  isMissing,
  isOpaque,
  NULL,
  opaque,
  scalar,
  select,
  sourceSite,
  UNDEFINED,
  type Branch,
  type RenderState,
  type Value,
} from "./render-ir"
import { arrayItems, binaryTerm, conditionOf, jsString, materialize, typeofValue } from "./render-values"
import { functionNode, readIdentifier, readTypeofTarget } from "./scope"
import { appendText, literal, not, op, type Term } from "./terms"

interface MemberReference {
  readonly receiver: Value
  readonly key?: string
  readonly short?: boolean
}

const propagate = (value: Value): boolean => isError(value) || isOpaque(value)

const reference = async (ex: Execution, state: RenderState, node: AccessExpression): Promise<Branch<MemberReference>[]> => {
  const { ts } = ex.ctx.program
  return await flatMapAsync(await ex.evaluate(state, node.expression), async ({ state: start, value: receiver }): Promise<Branch<MemberReference>[]> => {
    if (receiver.tag === "optional-short" || (node.questionDotToken && isMissing(receiver))) return [branch(start, { receiver, short: true })]
    if (propagate(receiver)) return [branch(start, { receiver })]
    if (ts.isPropertyAccessExpression(node)) return [branch(start, { receiver, key: node.name.text })]
    return (await ex.evaluate(start, node.argumentExpression)).map((r) => branch(r.state, isError(r.value) ? { receiver: r.value } : { receiver, key: propertyKey(r.value) }))
  })
}

const readAccess = async (ex: Execution, state: RenderState, node: AccessExpression): Promise<Branch<{ readonly value: Value; readonly receiver?: Value }>[]> =>
  await flatMapAsync(await reference(ex, state, node), async (ref) => {
    const { receiver, key, short } = ref.value
    if (short) return [branch(ref.state, { value: { tag: "optional-short" } })]
    if (propagate(receiver)) return [branch(ref.state, { value: receiver })]
    if (key === undefined) return [branch(ref.state, { value: opaque(node, "Computed property requires a modeled key or array index.") })]
    return await flatMapAsync(await ex.member(ref.state, receiver, key, node), async (member) =>
      (await materialize(ex.ctx, member.state, member.value, node)).map((result) => branch(result.state, { value: result.value, receiver }))
    )
  })

const callExpression = async (ex: Execution, state: RenderState, node: CallExpression | NewExpression): Promise<Branch<Value>[]> => {
  const { ts } = ex.ctx.program
  const callee = node.expression
  const targets =
    ts.isPropertyAccessExpression(callee) || ts.isElementAccessExpression(callee)
      ? await readAccess(ex, state, callee)
      : (await ex.evaluate(state, callee)).map((result) => branch(result.state, { value: result.value, receiver: undefined }))
  return await flatMapAsync(targets, async (target) => {
    const fn = target.value.value
    if (fn.tag === "optional-short" || (ts.isCallExpression(node) && node.questionDotToken && isMissing(fn))) {
      return [branch(target.state, { tag: "optional-short" })]
    }
    if (isError(fn)) return [branch(target.state, fn)]
    return await flatMapAsync(await ex.arguments(target.state, node.arguments ?? [], node), async (args) => {
      if (ts.isNewExpression(node)) {
        if (fn.tag !== "builtin") return [branch(args.state, opaque(node, "Cannot lower construction of this runtime object."))]
        return await ex.invoke(args.state, { ...fn, name: `new ${fn.name}` }, args.value, node)
      }
      const receiver = target.value.receiver
      if (fn.tag === "builtin" && fn.receiver && fn.receiver !== receiver) {
        return [branch(args.state, { tag: "error", site: sourceSite(node), message: "Receiver-dependent method called without its object." })]
      }
      return await ex.invoke(args.state, fn, args.value, node, receiver)
    })
  })
}

const differ = (ex: Execution, state: RenderState, at: Node, operator: number, left: Value, right: Value): Branch<Value> => {
  if (propagate(left)) return branch(state, left)
  if (propagate(right)) return branch(state, right)
  const term = binaryTerm(ex.ctx, operator, left, right)
  return branch(state, term ? scalar(term) : opaque(at, "The binary operands need coercion or a JavaScript operator outside the render model."))
}

const assign = async (ex: Execution, state: RenderState, node: BinaryExpression, compound?: number): Promise<Branch<Value>[]> => {
  const { ts } = ex.ctx.program
  const target = node.left
  if (ts.isPropertyAccessExpression(target) || ts.isElementAccessExpression(target)) {
    return await flatMapAsync(await reference(ex, state, target), async (r) => {
      const { key, receiver } = r.value
      if (isError(receiver)) return [branch(r.state, receiver)]
      if (key === undefined) return [branch(attachIssue(r.state, sourceSite(node), "Dynamic member assignment cannot be lowered."), opaque(node, "Unknown write target."))]
      const previous = compound === undefined ? [branch(r.state, UNDEFINED)] : await ex.member(r.state, receiver, key, target)
      return await flatMapAsync(previous, async (old) =>
        (await ex.evaluate(old.state, node.right)).flatMap((right) => {
          const value = compound === undefined ? right.value : differ(ex, right.state, node, compound, old.value, right.value).value
          return [ex.assignMember(right.state, receiver, key, node, value)]
        })
      )
    })
  }
  const previous = compound === undefined ? [branch(state, UNDEFINED)] : await ex.evaluate(state, target)
  return await flatMapAsync(
    previous,
    async (old) =>
      await flatMapAsync(await ex.evaluate(old.state, node.right), async (right) => {
        const value = compound === undefined ? right.value : differ(ex, right.state, node, compound, old.value, right.value).value
        return await ex.assign(right.state, target, value)
      })
  )
}

const binary = async (ex: Execution, state: RenderState, node: BinaryExpression): Promise<Branch<Value>[]> => {
  const { ts } = ex.ctx.program
  const k = ts.SyntaxKind
  const operator = node.operatorToken.kind
  if (operator === k.EqualsToken) return await assign(ex, state, node)
  if (operator === k.PlusEqualsToken) return await assign(ex, state, node, k.PlusToken)
  if (operator === k.MinusEqualsToken) return await assign(ex, state, node, k.MinusToken)
  if (operator === k.AsteriskEqualsToken) return await assign(ex, state, node, k.AsteriskToken)
  if (operator === k.SlashEqualsToken) return await assign(ex, state, node, k.SlashToken)
  if (operator >= k.FirstAssignment && operator <= k.LastAssignment)
    return [branch(attachIssue(state, sourceSite(node), "This compound assignment is outside the render model."), opaque(node, "Unsupported compound assignment."))]
  return await flatMapAsync(await ex.evaluate(state, node.left), async (left) => {
    if (isError(left.value)) return [left]
    if (operator === k.QuestionQuestionToken) {
      if (isOpaque(left.value)) return [left]
      return isMissing(left.value) ? await ex.evaluate(left.state, node.right) : [left]
    }
    if (operator === k.AmpersandAmpersandToken || operator === k.BarBarToken) {
      const condition = conditionOf(left.value)
      if (condition === undefined) return [branch(left.state, opaque(node, "Cannot evaluate short-circuit condition."))]
      const test = operator === k.AmpersandAmpersandToken ? condition : not(condition)
      return await select(
        left.state,
        test,
        async (next) => await ex.evaluate(next, node.right),
        async (next) => [branch(next, left.value)]
      )
    }
    return (await ex.evaluate(left.state, node.right)).map((right) => (operator === k.CommaToken ? right : differ(ex, right.state, node, operator, left.value, right.value)))
  })
}

const object = async (ex: Execution, state: RenderState, node: ObjectLiteralExpression): Promise<Branch<Value>[]> => {
  const { ts, checker } = ex.ctx.program
  let fields: Branch<ReadonlyMap<string, Value>>[] = [branch(state, new Map())]
  for (const property of node.properties) {
    fields = cap(
      ex.ctx,
      node,
      await flatMapAsync(fields, async (prior) => {
        if ([...prior.value.values()].some(isError)) return [prior]
        if (ts.isSpreadAssignment(property)) {
          return (await ex.evaluate(prior.state, property.expression)).map((spread) => {
            if (isError(spread.value)) return branch(spread.state, new Map(prior.value).set("error", spread.value))
            const values = readObjectFields(spread.state, spread.value)
            return values
              ? branch(spread.state, new Map([...prior.value, ...values]))
              : branch(attachIssue(spread.state, sourceSite(property), "Cannot lower dynamic object spread."), prior.value)
          })
        }
        const name = property.name
        const keys = ts.isComputedPropertyName(name)
          ? (await ex.evaluate(prior.state, name.expression)).map((r) => branch(r.state, propertyKey(r.value)))
          : [branch(prior.state, ts.isIdentifier(name) || ts.isStringLiteral(name) || ts.isNumericLiteral(name) ? name.text : undefined)]
        return await flatMapAsync(keys, async (key) => {
          if (key.value === undefined || key.value === "__proto__")
            return [branch(attachIssue(key.state, sourceSite(name), "Object property can change the prototype or has an unknown key."), prior.value)]
          if (ts.isPropertyAssignment(property)) {
            return (await ex.evaluate(key.state, property.initializer)).map((value) => branch(value.state, new Map(prior.value).set(key.value!, value.value)))
          }
          if (ts.isShorthandPropertyAssignment(property)) {
            const declaration =
              (await checker.getShorthandAssignmentValueSymbol(property))?.valueDeclaration ?? (await checker.getShorthandAssignmentValueSymbol(property))?.declarations?.[0]
            const identifier =
              declaration && "name" in declaration && declaration.name && ts.isIdentifier(declaration.name as Node)
                ? (declaration.name as import("../../lang/ts").Identifier)
                : property.name
            return (await readIdentifier(ex, key.state, identifier)).map((value) => branch(value.state, new Map(prior.value).set(key.value!, value.value)))
          }
          if (ts.isMethodDeclaration(property)) {
            const fn = ex.function(key.state, property)
            return [branch(fn.state, new Map(prior.value).set(key.value, fn.value))]
          }
          return [branch(key.state, new Map(prior.value).set(key.value, opaque(property, "Reading an accessor can execute unmodeled code.")))]
        })
      })
    )
  }
  return fields.map((record) => {
    const error = [...record.value.values()].find(isError)
    if (error) return branch(record.state, error)
    const identity = allocate(ex.ctx, record.state, node)
    return branch(identity.state, { tag: "object", ref: identity.value, fields: record.value })
  })
}

const template = async (ex: Execution, state: RenderState, node: TemplateExpression): Promise<Branch<Value>[]> => {
  let pieces: Branch<readonly Term[] | Value>[] = [branch(state, [literal(node.head.text)])]
  for (const span of node.templateSpans) {
    pieces = cap(
      ex.ctx,
      node,
      await flatMapAsync(pieces, async (prior) => {
        if (!Array.isArray(prior.value)) return [prior]
        return (await ex.evaluate(prior.state, span.expression)).map(({ state: next, value }) => {
          if (propagate(value)) return branch(next, value)
          const term = jsString(value)
          return branch(next, term ? [...(prior.value as Term[]), term, literal(span.literal.text)] : opaque(span, "Unknown template substitution coercion."))
        })
      })
    )
  }
  return pieces.map((piece) => branch(piece.state, Array.isArray(piece.value) ? scalar(appendText(...piece.value)) : (piece.value as Value)))
}

export const evaluateExpression = async (ex: Execution, state: RenderState, node: Expression): Promise<Branch<Value>[]> => {
  const { ts } = ex.ctx.program
  const k = ts.SyntaxKind
  if (ts.isJsxElement(node) || ts.isJsxSelfClosingElement(node) || ts.isJsxFragment(node)) return await lowerJsx(ex, state, node)
  if (ts.isIdentifier(node)) return await readIdentifier(ex, state, node)
  if (ts.isStringLiteral(node) || ts.isNoSubstitutionTemplateLiteral(node)) return [branch(state, scalar(literal(node.text)))]
  if (ts.isNumericLiteral(node)) return [branch(state, scalar(literal(Number(node.text))))]
  if (node.kind === k.TrueKeyword || node.kind === k.FalseKeyword) return [branch(state, scalar(literal(node.kind === k.TrueKeyword)))]
  if (node.kind === k.NullKeyword) return [branch(state, NULL)]
  if (node.kind === k.ThisKeyword) return [ex.resolveThis(state, node)]
  if (functionNode(ex.ctx, node)) return [ex.function(state, node)]
  if (ts.isBinaryExpression(node)) return await binary(ex, state, node)
  if (ts.isCallExpression(node) || ts.isNewExpression(node)) return await callExpression(ex, state, node)
  if (ts.isPropertyAccessExpression(node) || ts.isElementAccessExpression(node))
    return (await readAccess(ex, state, node)).map(({ state: next, value }) => branch(next, value.value))
  if (ts.isObjectLiteralExpression(node)) return await object(ex, state, node)
  if (ts.isArrayLiteralExpression(node)) {
    let items: Branch<readonly (Value | undefined)[]>[] = [branch(state, [])]
    for (const item of node.elements) {
      items = cap(
        ex.ctx,
        node,
        await flatMapAsync(items, async (prior) => {
          if (prior.value.some((i) => i && isError(i))) return [prior]
          if (ts.isOmittedExpression(item)) return [branch(prior.state, [...prior.value, undefined])]
          if (!ts.isSpreadElement(item)) return (await ex.evaluate(prior.state, item)).map((r) => branch(r.state, [...prior.value, r.value]))
          return (await ex.evaluate(prior.state, item.expression)).map((r) =>
            branch(r.state, [
              ...prior.value,
              ...(r.value.tag === "array" ? arrayItems(r.state, r.value).map((entry) => entry ?? UNDEFINED) : [opaque(item, "Cannot lower a dynamic array spread.")]),
            ])
          )
        })
      )
    }
    return items.map((item) => {
      const error = item.value.find((value) => value && isError(value))
      if (error) return branch(item.state, error)
      const identity = allocate(ex.ctx, item.state, node)
      return branch(identity.state, { tag: "array", ref: identity.value, items: item.value })
    })
  }
  if (ts.isTypeOfExpression(node))
    return (await readTypeofTarget(ex, state, node.expression)).map((result) => {
      if (isError(result.value)) return result
      const type = typeofValue(result.value)
      return branch(result.state, type ? scalar(type) : opaque(node, "typeof on an unsupported value."))
    })
  if (ts.isPrefixUnaryExpression(node) || ts.isPostfixUnaryExpression(node)) {
    return await flatMapAsync(await ex.evaluate(state, node.operand), async (arg) => {
      if (propagate(arg.value)) return [arg]
      if (node.operator === k.ExclamationToken) {
        const test = conditionOf(arg.value)
        return [branch(arg.state, test ? scalar(not(test)) : opaque(node, "Unknown truthiness."))]
      }
      if (arg.value.tag === "scalar" && arg.value.term.sort === "Float64") {
        const delta = node.operator === k.PlusPlusToken ? 1 : node.operator === k.MinusMinusToken ? -1 : undefined
        if (delta !== undefined) {
          const after = scalar(op("Float64", "fp.add", (a, b) => (a as number) + (b as number), arg.value.term, literal(delta)))
          return (await ex.assign(arg.state, node.operand, after)).map((write) => branch(write.state, ts.isPostfixUnaryExpression(node) ? arg.value : write.value))
        }
        if (node.operator === k.PlusToken) return [arg]
        if (node.operator === k.MinusToken) return [branch(arg.state, scalar(op("Float64", "fp.neg", (a) => -(a as number), arg.value.term)))]
      }
      return [branch(arg.state, opaque(node, "Unsupported unary operand or operator."))]
    })
  }
  if (ts.isConditionalExpression(node)) {
    return await flatMapAsync(await ex.evaluate(state, node.condition), async (test) => {
      if (isError(test.value)) return [test]
      const condition = conditionOf(test.value)
      if (condition === undefined) return [branch(test.state, opaque(node, "Conditional expression guard has no runtime model."))]
      return await select(
        test.state,
        condition,
        async (yes) => await ex.evaluate(yes, node.whenTrue),
        async (no) => await ex.evaluate(no, node.whenFalse)
      )
    })
  }
  if (ts.isTemplateExpression(node)) return await template(ex, state, node)
  if (ts.isVoidExpression(node)) return (await ex.evaluate(state, node.expression)).map((result) => (isError(result.value) ? result : branch(result.state, UNDEFINED)))
  return [branch(attachIssue(state, sourceSite(node), `Unmodeled render expression: ${k[node.kind]}.`), opaque(node, "Render expression has no runtime model."))]
}
