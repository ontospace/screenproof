import { flatMapAsync, mapAsync } from "../lang/ts/async"
import type * as ts from "../lang/ts"
import { unwrapExpr } from "../verify/ast-utils"
import { readIdentifier } from "./i18n-binding"
import { constructValue, invokeValue } from "./i18n-calls"
import { evaluateJsx } from "./i18n-jsx"
import { applyContinuation } from "./i18n-async"
import {
  arrayOf,
  asStringParts,
  assume,
  budget,
  cap,
  combine,
  concrete,
  fork,
  hasKind,
  listOf,
  markOpen,
  opaque,
  scalar,
  type Context,
  type State,
  type Step,
  type StringPart,
  type Value,
} from "./i18n-model"
import { assignmentPattern, objectLiteral, propertyTarget, targetOf, write } from "./i18n-objects"
import { binary, compoundOperator, typeOf, unary } from "./i18n-values"

export const step = (state: State, value: Value): Step[] => [{ state, value }]

export const flat = async (ctx: Context, node: ts.Node, values: readonly Step[], run: (step: Step) => Step[] | Promise<Step[]>): Promise<Step[]> =>
  cap(ctx, node, await flatMapAsync(values, async (current) => (current.thrown ? [current] : await run(current))))

interface Collected {
  readonly state: State
  readonly values: readonly Value[]
  readonly thrown?: true
  readonly exception?: Value
}

export const argumentsOf = async (ctx: Context, state: State, owner: ts.Node, nodes: readonly ts.Expression[]): Promise<Collected[]> => {
  const { ts: api } = ctx.execution.program
  let variants: Collected[] = [{ state, values: [] }]
  for (const node of nodes) {
    variants = cap(
      ctx,
      owner,
      await flatMapAsync(variants, async (row): Promise<Collected[]> => {
        if (row.thrown) return [row]
        const expression = api.isSpreadElement(node) ? node.expression : node
        return (await evaluate(ctx, row.state, expression)).map((item) => {
          if (item.thrown) return { state: item.state, values: row.values, thrown: true, exception: item.value }
          const spread = api.isSpreadElement(node) ? listOf(item.state, item.value) : undefined
          if (api.isSpreadElement(node) && spread === undefined) {
            markOpen(ctx, node, "A spread has no finite iterable length in the translation model.")
            item.state.provisional = true
          }
          const values = api.isSpreadElement(node) ? (spread ?? [opaque("unbounded spread argument", hasKind(item.value, "adapter"))]) : [item.value]
          return { state: item.state, values: [...row.values, ...values] }
        })
      })
    )
  }
  return variants
}

const logical = async (ctx: Context, state: State, node: ts.BinaryExpression): Promise<Step[]> => {
  const { SyntaxKind: k } = ctx.execution.program.ts
  const op = node.operatorToken.kind
  return await flat(ctx, node, await evaluate(ctx, state, node.left), async (left) => {
    if (op === k.QuestionQuestionToken) {
      if (left.value === null || left.value === undefined) return await evaluate(ctx, left.state, node.right)
      if (!hasKind(left.value, "opaque")) return [left]
      const assumed = fork(left.state)
      assumed.provisional = true
      return [...step(assumed, left.value), ...(await evaluate(ctx, fork(assumed), node.right))]
    }
    const truth = op === k.AmpersandAmpersandToken
    return [
      ...(await flatMapAsync(assume(ctx, left.state, left.value, truth, node.left), async (branch) => await evaluate(ctx, branch, node.right))),
      ...assume(ctx, left.state, left.value, !truth, node.left).map((branch) => ({ state: branch, value: left.value })),
    ]
  })
}

const evalBinary = async (ctx: Context, state: State, node: ts.BinaryExpression): Promise<Step[]> => {
  const { ts: api } = ctx.execution.program
  const k = api.SyntaxKind
  const op = node.operatorToken.kind
  if (op === k.AmpersandAmpersandToken || op === k.BarBarToken || op === k.QuestionQuestionToken) return await logical(ctx, state, node)
  if (op === k.CommaToken) return await flat(ctx, node, await evaluate(ctx, state, node.left), async (left) => await evaluate(ctx, left.state, node.right))
  if (op === k.EqualsToken || compoundOperator(ctx, op) !== undefined) {
    const lhs = unwrapExpr(api, node.left)
    if (api.isObjectLiteralExpression(lhs) || api.isArrayLiteralExpression(lhs)) {
      return await flat(ctx, node, await evaluate(ctx, state, node.right), async (right) => await assignmentPattern(ctx, right.state, lhs, right.value))
    }
    return cap(
      ctx,
      node,
      await flatMapAsync(await targetOf(ctx, state, lhs), async (target): Promise<Step[]> => {
        if (target.thrown) return [target]
        return await flat(ctx, node, await evaluate(ctx, target.state, node.right), async (right) => {
          const value = op === k.EqualsToken ? right.value : binary(ctx, right.state, compoundOperator(ctx, op)!, target.value, right.value)
          return write(ctx, { ...target, state: right.state }, node, value)
            ? step(right.state, value)
            : [{ state: right.state, value: opaque("assignment to frozen object throws"), thrown: true }]
        })
      })
    )
  }
  if (op >= k.FirstAssignment && op <= k.LastAssignment) {
    markOpen(ctx, node, "Logical assignment requires an unmodeled conditional write.")
    return step(state, opaque("unsupported assignment"))
  }
  return await flat(
    ctx,
    node,
    await evaluate(ctx, state, node.left),
    async (left) => await flat(ctx, node, await evaluate(ctx, left.state, node.right), async (right) => step(right.state, binary(ctx, right.state, op, left.value, right.value)))
  )
}

const evalTemplate = async (ctx: Context, state: State, node: ts.TemplateExpression): Promise<Step[]> => {
  let rows = step(state, node.head.text)
  for (const span of node.templateSpans) {
    rows = await flat(
      ctx,
      span,
      rows,
      async (row) =>
        await flat(ctx, span, await evaluate(ctx, row.state, span.expression), async (substitution) => {
          const left = asStringParts(substitution.state, row.value)
          const right = asStringParts(substitution.state, substitution.value)
          const parts: StringPart[] | undefined = left && right ? [...left, ...right, span.literal.text] : undefined
          return step(substitution.state, parts ? combine(parts) : opaque(hasKind(substitution.value, "opaque") ? substitution.value.reason : "unmodeled template string coercion"))
        })
    )
  }
  return rows
}

const evalCall = async (ctx: Context, state: State, node: ts.CallExpression): Promise<Step[]> =>
  cap(
    ctx,
    node,
    await flatMapAsync(await targetOf(ctx, state, node.expression), async (callee): Promise<Step[]> => {
      if (callee.thrown) return [callee]
      if ((callee.short && ctx.execution.program.ts.isOptionalChain(node)) || (node.questionDotToken && (callee.value === undefined || callee.value === null)))
        return [{ state: callee.state, value: undefined, short: true }]
      return await flatMapAsync(await argumentsOf(ctx, callee.state, node, node.arguments), async (entry) =>
        entry.thrown
          ? [{ state: entry.state, value: entry.exception, thrown: true }]
          : await invokeValue(ctx, entry.state, node, callee.value, entry.values, node.expression.getText(), callee.receiver)
      )
    })
  )

export const evaluate = async (ctx: Context, state: State, raw: ts.Expression): Promise<Step[]> => {
  const { ts: api } = ctx.execution.program
  if (api.isParenthesizedExpression(raw)) return (await evaluate(ctx, state, raw.expression)).map(({ short: _short, ...row }) => row)
  const node = unwrapExpr(api, raw)
  if (!budget(ctx, node)) return []
  if (api.isTypeAssertionExpression(node)) return await evaluate(ctx, state, node.expression)
  if (api.isIdentifier(node)) return step(state, await readIdentifier(ctx, state, node))
  if (api.isStringLiteralLike(node)) return step(state, node.text)
  if (api.isNumericLiteral(node)) return step(state, Number(node.text))
  if (api.isBigIntLiteral(node)) return step(state, BigInt(node.text.slice(0, -1).replaceAll("_", "")))
  if (node.kind === api.SyntaxKind.TrueKeyword) return step(state, true)
  if (node.kind === api.SyntaxKind.FalseKeyword) return step(state, false)
  if (node.kind === api.SyntaxKind.NullKeyword) return step(state, null)
  if (node.kind === api.SyntaxKind.ThisKeyword) return step(state, ctx.thisValue)
  if (node.kind === api.SyntaxKind.ImportKeyword) return step(state, { kind: "adapter", packageName: "standard", name: "import" })
  if (api.isArrowFunction(node) || api.isFunctionExpression(node)) return step(state, { kind: "closure", declaration: node, env: ctx.env, thisValue: ctx.thisValue })
  if (api.isPropertyAccessExpression(node) || api.isElementAccessExpression(node)) return await propertyTarget(ctx, state, node)
  if (api.isCallExpression(node)) return await evalCall(ctx, state, node)
  if (api.isObjectLiteralExpression(node)) return await objectLiteral(ctx, state, node)
  if (api.isArrayLiteralExpression(node))
    return (await argumentsOf(ctx, state, node, node.elements)).map((row) =>
      row.thrown ? { state: row.state, value: row.exception, thrown: true } : { state: row.state, value: arrayOf(ctx, row.state, row.values) }
    )
  if (api.isOmittedExpression(node)) return step(state, { kind: "hole" })
  if (api.isBinaryExpression(node)) return await evalBinary(ctx, state, node)
  if (api.isTemplateExpression(node)) return await evalTemplate(ctx, state, node)
  if (api.isConditionalExpression(node)) {
    return await flat(ctx, node, await evaluate(ctx, state, node.condition), async (condition) => [
      ...(await flatMapAsync(assume(ctx, condition.state, condition.value, true, node.condition), async (branch) => await evaluate(ctx, branch, node.whenTrue))),
      ...(await flatMapAsync(assume(ctx, condition.state, condition.value, false, node.condition), async (branch) => await evaluate(ctx, branch, node.whenFalse))),
    ])
  }
  if (api.isAwaitExpression(node)) {
    return await flat(ctx, node, await evaluate(ctx, state, node.expression), async (row) => {
      if (ctx.asyncFrame !== undefined && !row.state.firstAwaits.has(ctx.asyncFrame)) {
        row.state.firstAwaits.set(ctx.asyncFrame, fork(row.state))
      }
      if (!hasKind(row.value, "promise")) return step(row.state, row.value)
      const promise = row.value
      const applied = applyContinuation(ctx, node, row.state, promise.continuation)
      if (applied === "unreachable") return []
      const value = applied === "applied" ? promise.value : opaque("async continuation conflicts with an intervening state update")
      return promise.rejected ? [{ state: row.state, value, thrown: true }] : step(row.state, value)
    })
  }
  if (api.isTypeOfExpression(node) || api.isVoidExpression(node)) {
    return await flat(ctx, node, await evaluate(ctx, state, node.expression), async (row) =>
      step(row.state, api.isTypeOfExpression(node) ? typeOf(row.state, row.value) : undefined)
    )
  }
  if (api.isPrefixUnaryExpression(node) || api.isPostfixUnaryExpression(node)) {
    const op = node.operator
    if (op === api.SyntaxKind.PlusPlusToken || op === api.SyntaxKind.MinusMinusToken) {
      return (await targetOf(ctx, state, node.operand)).map((target) => {
        if (target.thrown) return target
        const old = concrete(target.state, target.value)
        const n = typeof old === "bigint" ? old : scalar(old) ? Number(old) : undefined
        const change = op === api.SyntaxKind.PlusPlusToken ? 1 : -1
        const next = typeof n === "bigint" ? n + BigInt(change) : n === undefined ? opaque("unmodeled numeric mutation") : n + change
        if (!write(ctx, target, node, next)) return { state: target.state, value: opaque("assignment to frozen object throws"), thrown: true }
        return { state: target.state, value: api.isPostfixUnaryExpression(node) ? (n ?? next) : next }
      })
    }
    return await flat(ctx, node, await evaluate(ctx, state, node.operand), async (row) => step(row.state, unary(ctx, row.state, op, row.value)))
  }
  if (api.isNewExpression(node)) {
    return await flat(
      ctx,
      node,
      await evaluate(ctx, state, node.expression),
      async (callee) =>
        await mapAsync(await argumentsOf(ctx, callee.state, node, node.arguments ?? []), async (row) => {
          if (row.thrown) return { state: row.state, value: row.exception, thrown: true }
          return { state: row.state, value: await constructValue(ctx, row.state, node, callee.value, row.values) }
        })
    )
  }
  if (api.isJsxElement(node) || api.isJsxSelfClosingElement(node) || api.isJsxFragment(node)) return await evaluateJsx(ctx, state, node)
  if (api.isDeleteExpression(node)) {
    return (await targetOf(ctx, state, node.expression)).map((row) => {
      if (row.thrown) return row
      if (hasKind(row.receiver, "ref") && row.key !== undefined) {
        const data = row.state.heap.get(row.receiver.id)!
        if (data.frozen) return { state: row.state, value: opaque("delete from a frozen object throws"), thrown: true }
        const fields = new Map(data.fields)
        fields.delete(row.key)
        row.state.heap.set(row.receiver.id, { ...data, fields })
      } else markOpen(ctx, node, "Delete requires an unresolved object property.")
      return { state: row.state, value: true }
    })
  }
  markOpen(ctx, node, `Expression ${api.SyntaxKind[node.kind]} is outside translation lowering.`)
  return step(state, opaque(`unsupported expression ${api.SyntaxKind[node.kind]}`))
}
