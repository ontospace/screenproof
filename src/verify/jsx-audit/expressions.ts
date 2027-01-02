import { flatMapAsync, mapAsync } from "../../lang/ts/async"
import type { BinaryExpression, CallExpression, ElementAccessExpression, Expression, NewExpression, Node, PropertyAccessExpression } from "../../lang/ts"
import { unwrapExpr } from "../ast-utils"
import { appendText, literal } from "../hydration/terms"
import { functionValue, readName } from "./bindings"
import { jsxElement, sequence } from "./elements"
import type { Execution } from "./execution-types"
import {
  ARRAY_HOLE,
  bounded,
  builtin,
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
  setField,
  thrown,
  UNDEFINED,
  EMPTY_PROPS,
  type Frame,
  type Path,
  type Props,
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

const accessMember = async (ex: Execution, state: State, node: Member): Promise<Path<Access>[]> => {
  const { ts } = ex.model.program
  return await flatMapAsync(await ex.evaluate(state, node.expression), async (receiver): Promise<Path<Access>[]> => {
    if (receiver.value.kind === "throw") return done(receiver.state, { receiver: receiver.value })
    const short = async (next: State): Promise<Path<Access>[]> => done(next, { receiver: receiver.value, short: true })
    const access = async (next: State): Promise<Path<Access>[]> => {
      if (ts.isPropertyAccessExpression(node)) return done(next, { receiver: receiver.value, name: node.name.text })
      return (await ex.evaluate(next, node.argumentExpression)).map(({ state: after, value }) => {
        if (value.kind === "throw") return path(after, { receiver: value })
        const name = knownInState(after, value)
        return path(after, { receiver: receiver.value, ...(name === undefined ? {} : { name: String(name) }) })
      })
    }
    if (receiver.value.kind === "optional-short" || (node.questionDotToken && nullish(receiver.value))) return await short(receiver.state)
    return node.questionDotToken && receiver.value.kind === "opaque" ? await select(receiver.state, undefined, short, access) : await access(receiver.state)
  })
}

const memberValue = async (ex: Execution, status: Path<Access>, node: Member): Promise<Path[]> => {
  const { state, value } = status
  if (value.short) return done(state, OPTIONAL_SHORT)
  if (value.receiver.kind === "throw") return done(state, value.receiver)
  return value.name === undefined ? done(state, opaque("A dynamic property key is unresolved.")) : await readMember(ex, state, value.receiver, value.name, node)
}

const elementsList = async (ex: Execution, state: State, nodes: readonly Expression[], at: Expression): Promise<Path<Value[]>[]> => {
  const { ts } = ex.model.program
  return await sequence(ex, done<Value[]>(state, []), nodes, at, async (prior, node) => {
    if (prior.value.some((value) => value.kind === "throw")) return [prior]
    if (ts.isOmittedExpression(node)) return done(prior.state, [...prior.value, ARRAY_HOLE])
    const spread = ts.isSpreadElement(node)
    return (await ex.evaluate(prior.state, spread ? node.expression : node)).map((entry) => {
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

const urlFields = (parsed: URL, at: Node): Props => {
  let props = EMPTY_PROPS
  const entries: readonly (readonly [string, string])[] = [
    ["href", parsed.href],
    ["origin", parsed.origin],
    ["protocol", parsed.protocol],
    ["host", parsed.host],
    ["hostname", parsed.hostname],
    ["port", parsed.port],
    ["pathname", parsed.pathname],
    ["search", parsed.search],
    ["hash", parsed.hash],
  ]
  for (const [k, v] of entries) props = setField(props, k, scalar(literal(v)), at)
  return props
}

const opaqueUrlFields = (at: Node): Props => {
  let props = EMPTY_PROPS
  for (const k of ["href", "origin", "protocol", "host", "hostname", "port", "pathname", "search", "hash"]) {
    props = setField(props, k, opaque("URL component depends on a dynamic input string."), at)
  }
  return props
}

const runNew = async (ex: Execution, state: State, node: NewExpression): Promise<Path[] | undefined> => {
  const { ts } = ex.model.program
  const target = unwrapExpr(ts, node.expression)
  if (!ts.isIdentifier(target)) return undefined
  const name = target.text
  if (name === "URL") {
    const argPaths = await elementsList(ex, state, node.arguments ?? [], node)
    return argPaths.map((args) => {
      const failed = args.value.find((v) => v.kind === "throw")
      if (failed) return path(args.state, failed)
      const first = args.value[0]
      const second = args.value[1]
      const raw = first !== undefined ? knownInState(args.state, first) : undefined
      const base = second !== undefined ? knownInState(args.state, second) : undefined
      if (typeof raw === "string" && (second === undefined || typeof base === "string")) {
        try {
          const parsed = typeof base === "string" ? new URL(raw, base) : new URL(raw)
          const id = args.state.nextId
          return path(heap({ ...args.state, nextId: id + 1 }, id, urlFields(parsed, node)), { kind: "record", id })
        } catch {
          return path(args.state, thrown("Invalid URL"))
        }
      }
      const id = args.state.nextId
      return path(heap({ ...args.state, nextId: id + 1 }, id, opaqueUrlFields(node)), { kind: "record", id })
    })
  }
  if (name === "Set") {
    const argPaths = await elementsList(ex, state, node.arguments ?? [], node)
    return argPaths.map((args) => {
      const failed = args.value.find((v) => v.kind === "throw")
      if (failed) return path(args.state, failed)
      const first = args.value[0]
      const items = first ? readArray(args.state, first) : []
      const hasFn = builtin("set.has", first)
      const props = setField(EMPTY_PROPS, "has", hasFn, node)
      const known = items !== undefined
      const nextProps = known ? props : { ...props, open: { value: opaque("Set contents are unresolved."), node } }
      const id = args.state.nextId
      return path(heap({ ...args.state, nextId: id + 1 }, id, nextProps), { kind: "record", id })
    })
  }
  if (name === "Map") {
    const id = state.nextId
    return [path(heap({ ...state, nextId: id + 1 }, id, EMPTY_PROPS), { kind: "record", id })]
  }
  return undefined
}

const call = async (ex: Execution, state: State, node: CallExpression): Promise<Path[]> => {
  const { ts } = ex.model.program
  if (node.expression.kind === ts.SyntaxKind.ImportKeyword) {
    return (await elementsList(ex, state, node.arguments, node)).map((args) => {
      const failed = args.value.find((value) => value.kind === "throw")
      if (failed) return path(args.state, failed)
      const first = args.value[0] ?? UNDEFINED
      const converted = jsString(first)
      ex.model.observed.imports.push({ node, state: args.state, source: converted ? scalar(converted) : first })
      return path(args.state, opaque("The dynamic import's asynchronous namespace has no local execution model."))
    })
  }
  const run = async (next: State, callee: Value, receiver?: Value): Promise<Path[]> => {
    if (callee.kind === "throw") return done(next, callee)
    if (callee.kind === "optional-short" || (node.questionDotToken && nullish(callee))) return done(next, OPTIONAL_SHORT)
    const execute = async (active: State) =>
      await flatMapAsync(await elementsList(ex, active, node.arguments, node), async ({ state: ready, value }) => await ex.invoke(ready, callee, value, node, receiver))
    return node.questionDotToken && callee.kind === "opaque" ? await select(next, undefined, async (short) => done(short, OPTIONAL_SHORT), execute) : await execute(next)
  }
  const target = unwrapExpr(ts, node.expression)
  if (ts.isPropertyAccessExpression(target) || ts.isElementAccessExpression(target)) {
    return await flatMapAsync(await accessMember(ex, state, target), async (access) => {
      if (access.value.short) return await run(access.state, target === node.expression && ts.isOptionalChain(node) ? OPTIONAL_SHORT : UNDEFINED)
      return await flatMapAsync(await memberValue(ex, access, target), async (callee) => await run(callee.state, callee.value, access.value.receiver))
    })
  }
  return await flatMapAsync(await ex.evaluate(state, target), async (callee) => await run(callee.state, callee.value))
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

type Writer = (state: State, value: Value) => Promise<Path>

const lvalue = async (
  ex: Execution,
  state: State,
  target: Expression,
  read: boolean,
  run: (state: State, prior: Value, write: Writer) => Path[] | Promise<Path[]>
): Promise<Path[]> => {
  const { ts } = ex.model.program
  const node = unwrapExpr(ts, target)
  if (ts.isPropertyAccessExpression(node) || ts.isElementAccessExpression(node)) {
    return await flatMapAsync(await accessMember(ex, state, node), async (access) => {
      const values = read ? await memberValue(ex, access, node) : done(access.state, UNDEFINED)
      return await flatMapAsync(
        values,
        async (initial) => await run(initial.state, initial.value, async (next, value) => writeMember(next, access.value.receiver, access.value.name, value, node))
      )
    })
  }
  if (ts.isIdentifier(node)) {
    const values = read ? await readName(ex.model, state, node) : done(state, UNDEFINED)
    return await flatMapAsync(values, async (initial) => await run(initial.state, initial.value, async (next, value) => await writeName(ex, next, node, value)))
  }
  modelGap(ex.model, node, "Destructuring assignment targets require an explicit binding transition.", state)
  return done({ ...state, uncertain: state.uncertain ?? "Destructuring assignment could alter bindings." }, opaque("Unresolved assignment target."))
}

const assignment = async (ex: Execution, state: State, node: BinaryExpression): Promise<Path[]> => {
  const { ts } = ex.model.program
  const k = ts.SyntaxKind
  const token = node.operatorToken.kind
  return await lvalue(ex, state, node.left, token !== k.EqualsToken, async (ready, old, write) => {
    if (old.kind === "throw") return done(ready, old)
    const evaluateRight = async (next: State, op?: number): Promise<Path[]> =>
      await mapAsync(await ex.evaluate(next, node.right), async (right) => {
        const value = right.value.kind === "throw" || op === undefined ? right.value : binary(ts, old, op, right.value)
        return await write(right.state, value)
      })
    if (token === k.EqualsToken) return await evaluateRight(ready)
    if (token === k.QuestionQuestionEqualsToken) {
      return old.kind === "opaque"
        ? await select(
            ready,
            undefined,
            async (next) => await evaluateRight(next),
            async (next) => done(next, old)
          )
        : nullish(old)
          ? await evaluateRight(ready)
          : done(ready, old)
    }
    if (token === k.BarBarEqualsToken || token === k.AmpersandAmpersandEqualsToken) {
      const positive = token === k.AmpersandAmpersandEqualsToken
      return await select(
        ready,
        truth(old),
        async (yes) => (positive ? await evaluateRight(yes) : done(yes, old)),
        async (no) => (positive ? done(no, old) : await evaluateRight(no))
      )
    }
    const op = binaryToken(ts, token)
    if (op !== undefined) return await evaluateRight(ready, op)
    return await mapAsync(await ex.evaluate(ready, node.right), async (right) => await write(right.state, opaque("The compound assignment operator is unsupported.")))
  })
}

const binaryExpression = async (ex: Execution, state: State, node: BinaryExpression): Promise<Path[]> => {
  const { ts } = ex.model.program
  const k = ts.SyntaxKind
  const token = node.operatorToken.kind
  if (token >= k.FirstAssignment && token <= k.LastAssignment) return await assignment(ex, state, node)
  return await flatMapAsync(await ex.evaluate(state, node.left), async ({ state: ready, value: left }) => {
    if (left.kind === "throw") return done(ready, left)
    if (token === k.CommaToken) return await ex.evaluate(ready, node.right)
    if (token === k.QuestionQuestionToken) {
      return left.kind === "opaque"
        ? await select(
            ready,
            undefined,
            async (next) => done(next, left),
            async (next) => await ex.evaluate(next, node.right)
          )
        : nullish(left)
          ? await ex.evaluate(ready, node.right)
          : done(ready, left)
    }
    if (token === k.AmpersandAmpersandToken || token === k.BarBarToken) {
      const and = token === k.AmpersandAmpersandToken
      return await select(
        ready,
        truth(left),
        async (yes) => (and ? await ex.evaluate(yes, node.right) : done(yes, left)),
        async (no) => (and ? done(no, left) : await ex.evaluate(no, node.right))
      )
    }
    return (await ex.evaluate(ready, node.right)).map((right) => path(right.state, right.value.kind === "throw" ? right.value : binary(ts, left, token, right.value)))
  })
}

const increment = async (ex: Execution, state: State, operand: Expression, up: boolean, prefix: boolean): Promise<Path[]> => {
  const { ts } = ex.model.program
  return await lvalue(ex, state, operand, true, async (ready, prior, write) => {
    if (prior.kind === "throw") return done(ready, prior)
    const numeric = unary(ts, ts.SyntaxKind.PlusToken, prior)
    const next = binary(ts, numeric, up ? ts.SyntaxKind.PlusToken : ts.SyntaxKind.MinusToken, scalar(literal(1)))
    const changed = await write(ready, next)
    return [prefix || changed.value.kind === "throw" ? changed : path(changed.state, numeric)]
  })
}

export const evaluateExpression = async (ex: Execution, state: State, expression: Expression): Promise<Path[]> => {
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
  if (ts.isIdentifier(node)) return await readName(ex.model, state, node)
  if (ts.isArrowFunction(node) || ts.isFunctionExpression(node)) return [functionValue(state, node, state.frame)]
  if (ts.isJsxElement(node) || ts.isJsxSelfClosingElement(node) || ts.isJsxFragment(node)) return await jsxElement(ex, state, node)
  if (ts.isObjectLiteralExpression(node)) return await objectLiteral(ex, state, node)
  if (ts.isArrayLiteralExpression(node))
    return (await elementsList(ex, state, node.elements, node)).map(({ state: next, value }) => {
      const failed = value.find((entry) => entry.kind === "throw")
      return failed ? path(next, failed) : recordFromArray(next, value, node)
    })
  if (ts.isPropertyAccessExpression(node) || ts.isElementAccessExpression(node))
    return await flatMapAsync(await accessMember(ex, state, node), async (access) => await memberValue(ex, access, node))
  if (ts.isConditionalExpression(node))
    return await flatMapAsync(await ex.evaluate(state, node.condition), async (p) =>
      p.value.kind === "throw"
        ? [p]
        : await select(
            p.state,
            truth(p.value),
            async (yes) => await ex.evaluate(yes, node.whenTrue),
            async (no) => await ex.evaluate(no, node.whenFalse)
          )
    )
  if (ts.isBinaryExpression(node)) return await binaryExpression(ex, state, node)
  if (ts.isCallExpression(node)) return await call(ex, state, node)
  if (ts.isNewExpression(node)) {
    const created = await runNew(ex, state, node)
    if (created) return created
  }
  if (ts.isTemplateExpression(node)) {
    let paths = done(state, scalar(literal(node.head.text)))
    for (const span of node.templateSpans) {
      paths = bounded(
        ex.model,
        span,
        await flatMapAsync(paths, async (prior) =>
          prior.value.kind === "throw"
            ? [prior]
            : (await ex.evaluate(prior.state, span.expression)).map((entry) => {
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
    return (await ex.evaluate(state, node.expression)).map((entry) => path(entry.state, entry.value.kind === "throw" ? entry.value : typeofValue(entry.value)))
  if (ts.isVoidExpression(node)) return (await ex.evaluate(state, node.expression)).map((entry) => path(entry.state, entry.value.kind === "throw" ? entry.value : UNDEFINED))
  if (ts.isPostfixUnaryExpression(node)) return await increment(ex, state, node.operand, node.operator === k.PlusPlusToken, false)
  if (ts.isPrefixUnaryExpression(node)) {
    if (node.operator === k.PlusPlusToken || node.operator === k.MinusMinusToken) return await increment(ex, state, node.operand, node.operator === k.PlusPlusToken, true)
    return (await ex.evaluate(state, node.operand)).map((entry) => path(entry.state, entry.value.kind === "throw" ? entry.value : unary(ts, node.operator, entry.value)))
  }
  if (ts.isDeleteExpression(node)) {
    const target = unwrapExpr(ts, node.expression)
    if (ts.isPropertyAccessExpression(target) || ts.isElementAccessExpression(target)) {
      return (await accessMember(ex, state, target)).map((item) => {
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
    return (await ex.evaluate(state, node.expression)).map((evaluated) => {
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
