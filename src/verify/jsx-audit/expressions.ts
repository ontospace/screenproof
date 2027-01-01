import type { BinaryExpression, CallExpression, ElementAccessExpression, Expression, PropertyAccessExpression } from "typescript"
import { unwrapExpr } from "../ast-utils"
import { appendText, literal } from "../hydration/terms"
import { functionValue, readName } from "./bindings"
import { jsxElement, sequence } from "./elements"
import type { Execution } from "./execution-types"
import {
  ARRAY_HOLE,
  bounded,
  done,
  heap,
  modelGap,
  NIL,
  nullish,
  opaque,
  OPTIONAL_SHORT,
  path,
  scalar,
  select,
  UNDEFINED,
  type Frame,
  type Path,
  type State,
  type Value,
} from "./model"
import { binary, jsString, knownInState, truth, typeofValue, unary } from "./operators"
import { objectLiteral, readArray, readMember, recordFromArray, writeMember, writeName } from "./properties"

type Member = PropertyAccessExpression | ElementAccessExpression
interface Access {
  readonly receiver: Value
  readonly name?: string
  readonly short?: true
}

const accessMember = (ex: Execution, state: State, node: Member): Path<Access>[] => {
  const { ts } = ex.model.program
  return ex.evaluate(state, node.expression).flatMap((receiver): Path<Access>[] => {
    if (receiver.value.kind === "throw") return done(receiver.state, { receiver: receiver.value })
    const short = (next: State): Path<Access>[] => done(next, { receiver: receiver.value, short: true })
    const access = (next: State): Path<Access>[] => {
      if (ts.isPropertyAccessExpression(node)) return done(next, { receiver: receiver.value, name: node.name.text })
      return ex.evaluate(next, node.argumentExpression).map(({ state: after, value }) => {
        if (value.kind === "throw") return path(after, { receiver: value })
        const name = knownInState(after, value)
        return path(after, { receiver: receiver.value, ...(name === undefined ? {} : { name: String(name) }) })
      })
    }
    if (receiver.value.kind === "optional-short" || (node.questionDotToken && nullish(receiver.value))) return short(receiver.state)
    return node.questionDotToken && receiver.value.kind === "opaque" ? select(receiver.state, undefined, short, access) : access(receiver.state)
  })
}

const memberValue = (ex: Execution, status: Path<Access>, node: Member): Path[] => {
  const { state, value } = status
  if (value.short) return done(state, OPTIONAL_SHORT)
  if (value.receiver.kind === "throw") return done(state, value.receiver)
  return value.name === undefined ? done(state, opaque("A dynamic property key is unresolved.")) : readMember(ex, state, value.receiver, value.name, node)
}

const elementsList = (ex: Execution, state: State, nodes: readonly Expression[], at: Expression): Path<Value[]>[] => {
  const { ts } = ex.model.program
  return sequence(ex, done<Value[]>(state, []), nodes, at, (prior, node) => {
    if (prior.value.some((value) => value.kind === "throw")) return [prior]
    if (ts.isOmittedExpression(node)) return done(prior.state, [...prior.value, ARRAY_HOLE])
    const spread = ts.isSpreadElement(node)
    return ex.evaluate(prior.state, spread ? node.expression : node).map((entry) => {
      if (!spread || entry.value.kind === "throw") return path(entry.state, [...prior.value, entry.value])
      const exact = readArray(entry.state, entry.value)
      if (exact) return path(entry.state, [...prior.value, ...exact])
      const known = knownInState(entry.state, entry.value)
      if (typeof known === "string") return path(entry.state, [...prior.value, ...Array.from(known, (ch) => scalar(literal(ch)))])
      const reason = "An argument or array spread has an unresolved iterator."
      modelGap(ex.model, node, reason, entry.state)
      return path({ ...entry.state, uncertain: entry.state.uncertain ?? reason }, [...prior.value, opaque(reason)])
    })
  })
}

const call = (ex: Execution, state: State, node: CallExpression): Path[] => {
  const { ts } = ex.model.program
  if (node.expression.kind === ts.SyntaxKind.ImportKeyword) {
    return elementsList(ex, state, node.arguments, node).map((args) => {
      const failed = args.value.find((value) => value.kind === "throw")
      if (failed) return path(args.state, failed)
      const first = args.value[0] ?? UNDEFINED
      const converted = jsString(first)
      ex.model.observed.imports.push({ node, state: args.state, source: converted ? scalar(converted) : first })
      return path(args.state, opaque("The dynamic import's asynchronous namespace has no local execution model."))
    })
  }
  const run = (next: State, callee: Value, receiver?: Value): Path[] => {
    if (callee.kind === "throw") return done(next, callee)
    if (callee.kind === "optional-short" || (node.questionDotToken && nullish(callee))) return done(next, OPTIONAL_SHORT)
    const execute = (active: State) => elementsList(ex, active, node.arguments, node).flatMap(({ state: ready, value }) => ex.invoke(ready, callee, value, node, receiver))
    return node.questionDotToken && callee.kind === "opaque" ? select(next, undefined, (short) => done(short, OPTIONAL_SHORT), execute) : execute(next)
  }
  const target = unwrapExpr(ts, node.expression)
  if (ts.isPropertyAccessExpression(target) || ts.isElementAccessExpression(target)) {
    return accessMember(ex, state, target).flatMap((access) => {
      if (access.value.short) return run(access.state, target === node.expression && ts.isOptionalChain(node) ? OPTIONAL_SHORT : UNDEFINED)
      return memberValue(ex, access, target).flatMap((callee) => run(callee.state, callee.value, access.value.receiver))
    })
  }
  return ex.evaluate(state, target).flatMap((callee) => run(callee.state, callee.value))
}

const binaryToken = (ts: Execution["model"]["program"]["ts"], k: number): number | undefined => {
  switch (k) {
    case ts.SyntaxKind.PlusEqualsToken:
      return ts.SyntaxKind.PlusToken
    case ts.SyntaxKind.MinusEqualsToken:
      return ts.SyntaxKind.MinusToken
    case ts.SyntaxKind.AsteriskEqualsToken:
      return ts.SyntaxKind.AsteriskToken
    case ts.SyntaxKind.SlashEqualsToken:
      return ts.SyntaxKind.SlashToken
    case ts.SyntaxKind.PercentEqualsToken:
      return ts.SyntaxKind.PercentToken
    case ts.SyntaxKind.AsteriskAsteriskEqualsToken:
      return ts.SyntaxKind.AsteriskAsteriskToken
    case ts.SyntaxKind.AmpersandEqualsToken:
      return ts.SyntaxKind.AmpersandToken
    case ts.SyntaxKind.BarEqualsToken:
      return ts.SyntaxKind.BarToken
    case ts.SyntaxKind.CaretEqualsToken:
      return ts.SyntaxKind.CaretToken
    default:
      return undefined
  }
}

type Writer = (state: State, value: Value) => Path

const lvalue = (ex: Execution, state: State, target: Expression, read: boolean, run: (state: State, prior: Value, write: Writer) => Path[]): Path[] => {
  const { ts } = ex.model.program
  const node = unwrapExpr(ts, target)
  if (ts.isPropertyAccessExpression(node) || ts.isElementAccessExpression(node)) {
    return accessMember(ex, state, node).flatMap((access) => {
      const values = read ? memberValue(ex, access, node) : done(access.state, UNDEFINED)
      return values.flatMap((initial) => run(initial.state, initial.value, (next, value) => writeMember(next, access.value.receiver, access.value.name, value, node)))
    })
  }
  if (ts.isIdentifier(node)) {
    const values = read ? readName(ex.model, state, node) : done(state, UNDEFINED)
    return values.flatMap((initial) => run(initial.state, initial.value, (next, value) => writeName(ex, next, node, value)))
  }
  modelGap(ex.model, node, "Destructuring assignment targets require an explicit binding transition.", state)
  return done({ ...state, uncertain: state.uncertain ?? "Destructuring assignment could alter bindings." }, opaque("Unresolved assignment target."))
}

const assignment = (ex: Execution, state: State, node: BinaryExpression): Path[] => {
  const { ts } = ex.model.program
  const k = ts.SyntaxKind
  const token = node.operatorToken.kind
  return lvalue(ex, state, node.left, token !== k.EqualsToken, (ready, old, write) => {
    if (old.kind === "throw") return done(ready, old)
    const evaluateRight = (next: State, op?: number): Path[] =>
      ex.evaluate(next, node.right).map((right) => {
        const value = right.value.kind === "throw" || op === undefined ? right.value : binary(ts, old, op, right.value)
        return write(right.state, value)
      })
    if (token === k.EqualsToken) return evaluateRight(ready)
    if (token === k.QuestionQuestionEqualsToken) {
      return old.kind === "opaque"
        ? select(
            ready,
            undefined,
            (next) => evaluateRight(next),
            (next) => done(next, old)
          )
        : nullish(old)
          ? evaluateRight(ready)
          : done(ready, old)
    }
    if (token === k.BarBarEqualsToken || token === k.AmpersandAmpersandEqualsToken) {
      const positive = token === k.AmpersandAmpersandEqualsToken
      return select(
        ready,
        truth(old),
        (yes) => (positive ? evaluateRight(yes) : done(yes, old)),
        (no) => (positive ? done(no, old) : evaluateRight(no))
      )
    }
    const op = binaryToken(ts, token)
    if (op !== undefined) return evaluateRight(ready, op)
    return ex.evaluate(ready, node.right).map((right) => write(right.state, opaque("The compound assignment operator is unsupported.")))
  })
}

const binaryExpression = (ex: Execution, state: State, node: BinaryExpression): Path[] => {
  const { ts } = ex.model.program
  const k = ts.SyntaxKind
  const token = node.operatorToken.kind
  if (token >= k.FirstAssignment && token <= k.LastAssignment) return assignment(ex, state, node)
  return ex.evaluate(state, node.left).flatMap(({ state: ready, value: left }) => {
    if (left.kind === "throw") return done(ready, left)
    if (token === k.CommaToken) return ex.evaluate(ready, node.right)
    if (token === k.QuestionQuestionToken) {
      return left.kind === "opaque"
        ? select(
            ready,
            undefined,
            (next) => done(next, left),
            (next) => ex.evaluate(next, node.right)
          )
        : nullish(left)
          ? ex.evaluate(ready, node.right)
          : done(ready, left)
    }
    if (token === k.AmpersandAmpersandToken || token === k.BarBarToken) {
      const and = token === k.AmpersandAmpersandToken
      return select(
        ready,
        truth(left),
        (yes) => (and ? ex.evaluate(yes, node.right) : done(yes, left)),
        (no) => (and ? done(no, left) : ex.evaluate(no, node.right))
      )
    }
    return ex.evaluate(ready, node.right).map((right) => path(right.state, right.value.kind === "throw" ? right.value : binary(ts, left, token, right.value)))
  })
}

const increment = (ex: Execution, state: State, operand: Expression, up: boolean, prefix: boolean): Path[] => {
  const { ts } = ex.model.program
  return lvalue(ex, state, operand, true, (ready, prior, write) => {
    if (prior.kind === "throw") return done(ready, prior)
    const numeric = unary(ts, ts.SyntaxKind.PlusToken, prior)
    const next = binary(ts, numeric, up ? ts.SyntaxKind.PlusToken : ts.SyntaxKind.MinusToken, scalar(literal(1)))
    const changed = write(ready, next)
    return [prefix || changed.value.kind === "throw" ? changed : path(changed.state, numeric)]
  })
}

export const evaluateExpression = (ex: Execution, state: State, expression: Expression): Path[] => {
  const { ts } = ex.model.program
  const node = unwrapExpr(ts, expression)
  const k = ts.SyntaxKind
  if (ts.isStringLiteralLike(node)) return done(state, scalar(literal(node.text)))
  if (ts.isNumericLiteral(node)) return done(state, scalar(literal(Number(node.text))))
  if (ts.isBigIntLiteral(node)) return done(state, scalar(literal(BigInt(node.text.slice(0, -1).replaceAll("_", "")))))
  if (node.kind === k.TrueKeyword || node.kind === k.FalseKeyword) return done(state, scalar(literal(node.kind === k.TrueKeyword)))
  if (node.kind === k.NullKeyword) return done(state, NIL)
  if (node.kind === k.ThisKeyword) {
    for (let frame: Frame | undefined = state.frame; frame; frame = frame.closure) {
      const selected = state.slots.get(`this:${frame.id}`)
      if (selected) return done(state, selected)
      if (frame.fn && !ts.isArrowFunction(frame.fn)) return done(state, UNDEFINED)
    }
    return done(state, UNDEFINED)
  }
  if (ts.isIdentifier(node)) return readName(ex.model, state, node)
  if (ts.isArrowFunction(node) || ts.isFunctionExpression(node)) return [functionValue(state, node, state.frame)]
  if (ts.isJsxElement(node) || ts.isJsxSelfClosingElement(node) || ts.isJsxFragment(node)) return jsxElement(ex, state, node)
  if (ts.isObjectLiteralExpression(node)) return objectLiteral(ex, state, node)
  if (ts.isArrayLiteralExpression(node))
    return elementsList(ex, state, node.elements, node).map(({ state: next, value }) => {
      const failed = value.find((entry) => entry.kind === "throw")
      return failed ? path(next, failed) : recordFromArray(next, value, node)
    })
  if (ts.isPropertyAccessExpression(node) || ts.isElementAccessExpression(node)) return accessMember(ex, state, node).flatMap((access) => memberValue(ex, access, node))
  if (ts.isConditionalExpression(node))
    return ex.evaluate(state, node.condition).flatMap((p) =>
      p.value.kind === "throw"
        ? [p]
        : select(
            p.state,
            truth(p.value),
            (yes) => ex.evaluate(yes, node.whenTrue),
            (no) => ex.evaluate(no, node.whenFalse)
          )
    )
  if (ts.isBinaryExpression(node)) return binaryExpression(ex, state, node)
  if (ts.isCallExpression(node)) return call(ex, state, node)
  if (ts.isTemplateExpression(node)) {
    let paths = done(state, scalar(literal(node.head.text)))
    for (const span of node.templateSpans) {
      paths = bounded(
        ex.model,
        span,
        paths.flatMap((prior) =>
          prior.value.kind === "throw"
            ? [prior]
            : ex.evaluate(prior.state, span.expression).map((entry) => {
                if (entry.value.kind === "throw") return entry
                const left = jsString(prior.value)
                const right = jsString(entry.value)
                return path(
                  entry.state,
                  left && right ? scalar(appendText(left, right, literal(span.literal.text))) : opaque("A template interpolation has unresolved string coercion.")
                )
              })
        )
      )
    }
    return paths
  }
  if (ts.isTypeOfExpression(node))
    return ex.evaluate(state, node.expression).map((entry) => path(entry.state, entry.value.kind === "throw" ? entry.value : typeofValue(entry.value)))
  if (ts.isVoidExpression(node)) return ex.evaluate(state, node.expression).map((entry) => path(entry.state, entry.value.kind === "throw" ? entry.value : UNDEFINED))
  if (ts.isPostfixUnaryExpression(node)) return increment(ex, state, node.operand, node.operator === k.PlusPlusToken, false)
  if (ts.isPrefixUnaryExpression(node)) {
    if (node.operator === k.PlusPlusToken || node.operator === k.MinusMinusToken) return increment(ex, state, node.operand, node.operator === k.PlusPlusToken, true)
    return ex.evaluate(state, node.operand).map((entry) => path(entry.state, entry.value.kind === "throw" ? entry.value : unary(ts, node.operator, entry.value)))
  }
  if (ts.isDeleteExpression(node)) {
    const target = unwrapExpr(ts, node.expression)
    if (ts.isPropertyAccessExpression(target) || ts.isElementAccessExpression(target)) {
      return accessMember(ex, state, target).map((item) => {
        const { receiver, name, short } = item.value
        if (short) return path(item.state, scalar(literal(true)))
        if (receiver.kind === "throw") return path(item.state, receiver)
        if (receiver.kind === "record" && name !== undefined) {
          const props = item.state.heap.get(receiver.id)
          if (props) {
            const fields = new Map(props.fields)
            fields.delete(name)
            return path(heap(item.state, receiver.id, { ...props, fields, absent: new Set(props.absent).add(name) }), scalar(literal(true)))
          }
        }
        return writeMember(item.state, receiver, undefined, opaque("Deletion target is unresolved."), node)
      })
    }
  }
  if (ts.isAwaitExpression(node)) {
    return ex.evaluate(state, node.expression).map((evaluated) => {
      if (evaluated.value.kind === "throw") return evaluated
      const reason = "Async suspension can change shared values before this execution resumes."
      modelGap(ex.model, node, reason, evaluated.state)
      return path({ ...evaluated.state, uncertain: evaluated.state.uncertain ?? reason }, opaque(reason))
    })
  }
  const reason = `Expression ${k[node.kind]} has no execution model.`
  modelGap(ex.model, node, reason, state)
  return done({ ...state, uncertain: state.uncertain ?? reason }, opaque(reason))
}
