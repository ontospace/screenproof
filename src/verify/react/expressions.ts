import { equalityUse, testPresence } from "./ref-presence"
import {
  observe,
  atom,
  chain,
  done,
  fresh,
  gap,
  literal,
  loc,
  opaque,
  sequence,
  UNDEFINED,
  type Binary,
  type Frame,
  type Outcome,
  type RunState,
  type Runtime,
  type Value,
} from "./model"
import type * as TypeScript from "../../lang/ts"
import { unwrapExpr, type TsExpression } from "../ast-utils"
import { arrayValue, functionValue, knownArray, memberKey, nameCanAssign, readCalleeMember, readMember, readName, writeMember, writeName, heapAlloc } from "./bindings"
import { constructValue, invoke } from "./calls"
import { awaitValue } from "./execute"
import { evaluateJsx } from "./jsx"
import { importReactModule } from "./imports"
import { calc, choose, concrete, literalString, truth } from "./values"

const BINARY = new Map<string, Binary>([
  ["PlusToken", "+"],
  ["MinusToken", "-"],
  ["AsteriskToken", "*"],
  ["SlashToken", "/"],
  ["PercentToken", "%"],
  ["AsteriskAsteriskToken", "**"],
  ["LessThanToken", "<"],
  ["LessThanEqualsToken", "<="],
  ["GreaterThanToken", ">"],
  ["GreaterThanEqualsToken", ">="],
  ["EqualsEqualsEqualsToken", "==="],
  ["ExclamationEqualsEqualsToken", "!=="],
  ["EqualsEqualsToken", "=="],
  ["ExclamationEqualsToken", "!="],
  ["BarToken", "|"],
  ["AmpersandToken", "&"],
  ["CaretToken", "^"],
  ["PlusEqualsToken", "+"],
  ["MinusEqualsToken", "-"],
  ["AsteriskEqualsToken", "*"],
  ["SlashEqualsToken", "/"],
  ["PercentEqualsToken", "%"],
  ["AsteriskAsteriskEqualsToken", "**"],
  ["BarEqualsToken", "|"],
  ["AmpersandEqualsToken", "&"],
  ["CaretEqualsToken", "^"],
])

const propertyEntries = (s: RunState, src: Value): readonly (readonly [string, Value])[] | undefined => {
  const v = concrete(src)
  if (v.kind === "literal" && (v.value === null || v.value === undefined)) return []
  if (v.kind !== "heap") return undefined
  return [...s.heap].flatMap(([addr, item]) => {
    const [id, prop] = JSON.parse(addr) as [string, string]
    return id === v.id && !(v.type === "array" && prop === "length") ? [[prop, item] as const] : []
  })
}
export { propertyEntries }

const evaluateArray = async (rt: Runtime, s: RunState, f: Frame, n: TypeScript.ArrayLiteralExpression) =>
  await chain(
    await sequence(s, [...n.elements], async (state, el, cell) => {
      const { ts } = rt.program
      if (ts.isOmittedExpression(el)) {
        gap(state, el, "sparse array literal")
        return done(state, [UNDEFINED])
      }
      if (!ts.isSpreadElement(el))
        return await chain(await evaluate(rt, state, f, el), async (a, value) => {
          // Track a primitive through array transformations. Distinct slots of the same
          // array can independently switch between equal-valued placeholders.
          if (value.kind !== "literal" || value.value == null || value.slot) return done(a, [value])
          return done<Value[]>(a, [{ ...value, slot: { array: loc(n), cell } }])
        })
      return await chain(await evaluate(rt, state, f, el.expression), async (a, spread) => {
        const elements = knownArray(a, spread)
        if (elements === undefined) gap(a, el, "spread from unresolved iterator")
        return done(a, elements ?? [opaque(a, el)])
      })
    }),
    async (a, elements) => done(a, arrayValue(a, elements.flat()))
  )

const evaluateObject = async (rt: Runtime, s: RunState, f: Frame, n: TypeScript.ObjectLiteralExpression) => {
  const { ts } = rt.program
  return await chain(
    await sequence(s, [...n.properties], async (state, el): Promise<readonly Outcome<readonly (readonly [string, Value])[]>[]> => {
      if (ts.isSpreadAssignment(el))
        return await chain(await evaluate(rt, state, f, el.expression), async (a, rest) => {
          const entries = propertyEntries(a, rest)
          if (entries === undefined) gap(a, el, "object spread has unresolved keys")
          return done(a, entries ?? [])
        })
      const key = memberKey(rt, el.name)
      if (key === undefined || ts.isGetAccessorDeclaration(el) || ts.isSetAccessorDeclaration(el)) {
        gap(state, el, "computed or accessor object property")
        return done(state, [])
      }
      if (ts.isPropertyAssignment(el)) return await chain(await evaluate(rt, state, f, el.initializer), async (a, value) => done(a, [[key, value]]))
      if (ts.isShorthandPropertyAssignment(el)) return done(state, [[key, await readName(rt, state, f, el.name)]])
      if (ts.isMethodDeclaration(el)) return done(state, [[key, functionValue(state, el, f)]])
      gap(state, el, "unsupported object member")
      return done(state, [])
    }),
    async (a, props) => done(a, heapAlloc(a, "object", props.flat()))
  )
}

type MemberExpression = TypeScript.PropertyAccessExpression | TypeScript.ElementAccessExpression
const member = async (rt: Runtime, s: RunState, f: Frame, n: MemberExpression): Promise<readonly Outcome<{ readonly value: Value; readonly key: string | undefined }>[]> =>
  await chain(await evaluate(rt, s, f, n.expression), async (a, value) => {
    if (rt.program.ts.isPropertyAccessExpression(n)) return done(a, { value, key: n.name.text })
    return await chain(await evaluate(rt, a, f, n.argumentExpression), async (b, k) => done(b, { value, key: literalString(k) }))
  })

// Optional-chain arguments and property index expressions are evaluated only on the live receiver branch.
const evaluateMember = async (rt: Runtime, s: RunState, f: Frame, n: MemberExpression, callee: boolean): Promise<readonly Outcome<Value>[]> =>
  await chain(await evaluate(rt, s, f, n.expression), async (a, value) => {
    const { ts } = rt.program
    return await chain(n.questionDotToken === undefined ? done(a, false) : choose(a, value, "nullish"), async (b, skip) => {
      if (skip) return done(b, OPTIONAL_SKIP)
      if (value === OPTIONAL_SKIP && (n.flags & ts.NodeFlags.OptionalChain) !== 0) return done(b, OPTIONAL_SKIP)
      return await chain(ts.isPropertyAccessExpression(n) ? done(b, literal(n.name.text)) : await evaluate(rt, b, f, n.argumentExpression), async (c, prop) => {
        const key = literalString(prop)
        if (key === undefined) {
          gap(c, n, "computed property has an unresolved key")
          return done(c, opaque(c, n))
        }
        const recv = concrete(value)
        if (recv.kind === "literal" && (recv.value === null || recv.value === undefined)) {
          if (value.kind === "context-read") c.contextFaults.add(value.context)
          return [{ kind: "throw", state: c, value: literal(`Cannot read ${key}`) }]
        }
        const result = callee ? await readCalleeMember(rt, c, recv, key, n) : await readMember(rt, c, recv, key, n)
        return done(c, value.kind === "state-read" && !callee ? { kind: "state-read", slot: value.slot, current: result, path: [...(value.path ?? []), key] } : result)
      })
    })
  })

export const OPTIONAL_SKIP = literal(undefined)

interface LValue {
  readonly value: Value
  readonly writable?: boolean
  readonly write: (s: RunState, v: Value) => void | Promise<void>
}

const lvalue = async (rt: Runtime, s: RunState, f: Frame, raw: TsExpression, read = true): Promise<readonly Outcome<LValue>[]> => {
  const { ts } = rt.program
  const n = unwrapExpr(ts, raw)
  if (ts.isIdentifier(n)) return done(s, { value: await readName(rt, s, f, n), writable: await nameCanAssign(rt, n), write: async (a, v) => await writeName(rt, a, f, n, v) })
  if (ts.isPropertyAccessExpression(n) || ts.isElementAccessExpression(n))
    return await chain(await member(rt, s, f, n), async (a, { value, key }) =>
      key === undefined
        ? done(a, { value: opaque(a, n), write: (b) => gap(b, n, "computed assignment key is unresolved") })
        : done(a, { value: read ? await readMember(rt, a, value, key, n) : UNDEFINED, write: (b, v) => writeMember(b, value, key, v, n) })
    )
  gap(s, n, "destructuring assignment is not modeled")
  return done(s, { value: opaque(s, n), write: () => undefined })
}

const evaluateBinary = async (rt: Runtime, s: RunState, f: Frame, n: TypeScript.BinaryExpression): Promise<readonly Outcome<Value>[]> => {
  const { ts } = rt.program
  const op = n.operatorToken.kind
  const symbol = BINARY.get(ts.SyntaxKind[op]) ?? BINARY.get(symbolName(ts, op))
  const logical =
    op === ts.SyntaxKind.AmpersandAmpersandToken || op === ts.SyntaxKind.AmpersandAmpersandEqualsToken
      ? "and"
      : op === ts.SyntaxKind.BarBarToken || op === ts.SyntaxKind.BarBarEqualsToken
        ? "or"
        : op === ts.SyntaxKind.QuestionQuestionToken || op === ts.SyntaxKind.QuestionQuestionEqualsToken
          ? "nullish"
          : undefined
  if (op >= ts.SyntaxKind.FirstAssignment && op <= ts.SyntaxKind.LastAssignment)
    return await chain(await lvalue(rt, s, f, n.left, op !== ts.SyntaxKind.EqualsToken), async (a, cell) => {
      const select = logical === undefined ? done(a, true) : choose(a, cell.value, logical === "nullish" ? "nullish" : "truth")
      return await chain(select, async (b, selected) => {
        if ((logical === "or" ? !selected : selected) === false) return done(b, cell.value)
        return await chain(await evaluate(rt, b, f, n.right), async (c, rhs) => {
          if (cell.writable === false) return [{ kind: "throw", state: c, value: literal("Assignment to a const binding") }]
          const v = symbol === undefined ? rhs : calc(symbol, cell.value, rhs)
          if (symbol === undefined && logical === undefined && op !== ts.SyntaxKind.EqualsToken) gap(c, n, "compound assignment operator is not modeled")
          await cell.write(c, v)
          return done(c, v)
        })
      })
    })
  return await chain(await evaluate(rt, s, f, n.left), async (a, left) => {
    if (logical !== undefined)
      return await chain(choose(a, left, logical === "nullish" ? "nullish" : "truth"), async (b, selected) => {
        if (logical === "nullish") testPresence(b, left)
        observe(b, n, "control", [logical === "nullish" ? calc("nullish", left) : truth(left)])
        return (logical === "or" ? !selected : selected) ? await evaluate(rt, b, f, n.right) : done(b, left === OPTIONAL_SKIP ? UNDEFINED : left)
      })
    return await chain(await evaluate(rt, a, f, n.right), async (b, right) => {
      if (symbol !== undefined) {
        equalityUse(b, symbol, left, right)
        return done(b, calc(symbol, left, right))
      }
      if (op === ts.SyntaxKind.CommaToken) return done(b, right)
      gap(b, n, `binary operator ${n.operatorToken.getText()} has no React model`)
      return done(b, opaque(b, n))
    })
  })
}

const symbolName = (ts: Runtime["program"]["ts"], op: TypeScript.SyntaxKind) => {
  if (op === ts.SyntaxKind.LessThanToken) return "LessThanToken"
  if (op === ts.SyntaxKind.EqualsToken) return "EqualsToken"
  if (op === ts.SyntaxKind.PlusEqualsToken) return "PlusEqualsToken"
  return ts.SyntaxKind[op]
}

const evaluateUnary = async (rt: Runtime, s: RunState, f: Frame, n: TypeScript.PrefixUnaryExpression | TypeScript.PostfixUnaryExpression): Promise<readonly Outcome<Value>[]> => {
  const { ts } = rt.program
  if (n.operator === ts.SyntaxKind.PlusPlusToken || n.operator === ts.SyntaxKind.MinusMinusToken)
    return await chain(await lvalue(rt, s, f, n.operand), async (a, cell) => {
      if (cell.writable === false) return [{ kind: "throw", state: a, value: literal("Assignment to a const binding") }]
      const value = calc(n.operator === ts.SyntaxKind.PlusPlusToken ? "+" : "-", calc("+", cell.value), literal(1))
      await cell.write(a, value)
      return done(a, ts.isPrefixUnaryExpression(n) ? value : cell.value)
    })
  return await chain(await evaluate(rt, s, f, n.operand), async (a, value) => {
    if (n.operator === ts.SyntaxKind.ExclamationToken) return done(a, calc("!", value))
    if (n.operator === ts.SyntaxKind.PlusToken) return done(a, calc("+", value))
    if (n.operator === ts.SyntaxKind.MinusToken) return done(a, calc("-", value))
    gap(a, n, "unary operator has no React model")
    return done(a, opaque(a, n))
  })
}

const argumentsOf = async (rt: Runtime, s: RunState, f: Frame, args: readonly TsExpression[], dev = false): Promise<readonly Outcome<readonly Value[]>[]> =>
  await chain(
    await sequence(s, args, async (a, arg, index) => {
      // JSX development metadata includes a self reference. The runtime never
      // reads it for the returned element. Keep executing all argument effects.
      if (dev && index === 5 && arg.kind === rt.program.ts.SyntaxKind.ThisKeyword) return done(a, [atom("jsxDEV:this", "this", "opaque") as Value])
      if (!rt.program.ts.isSpreadElement(arg)) return await chain(await evaluate(rt, a, f, arg), async (b, value) => done(b, [value]))
      return await chain(await evaluate(rt, a, f, arg.expression), async (b, spread) => {
        const values = knownArray(b, spread)
        if (values === undefined) gap(b, arg, "call spread uses an unresolved iterator")
        return done(b, values ?? [opaque(b, arg)])
      })
    }),
    async (a, argsResolved) => done(a, argsResolved.flat())
  )

const evaluateCall = async (rt: Runtime, s: RunState, f: Frame, n: TypeScript.CallExpression): Promise<readonly Outcome<Value>[]> => {
  const { ts } = rt.program
  const fn = unwrapExpr(ts, n.expression)
  if (fn.kind === ts.SyntaxKind.ImportKeyword) return await chain(await argumentsOf(rt, s, f, n.arguments), async (a, args) => await importReactModule(rt, a, n, args[0]))
  return await chain(
    ts.isPropertyAccessExpression(fn) || ts.isElementAccessExpression(fn) ? await evaluateMember(rt, s, f, fn, true) : await evaluate(rt, s, f, fn),
    async (a, value) =>
      await chain(
        value === OPTIONAL_SKIP && (n.flags & ts.NodeFlags.OptionalChain) !== 0 ? done(a, true) : n.questionDotToken === undefined ? done(a, false) : choose(a, value, "nullish"),
        async (b, skip) => {
          if (skip) return done(b, OPTIONAL_SKIP)
          return await chain(
            await argumentsOf(rt, b, f, n.arguments, value.kind === "api" && value.name === "jsx:jsxDEV"),
            async (c, args) => await invoke(rt, c, f, n, value, args)
          )
        }
      )
  )
}

export const evaluate = async (rt: Runtime, s: RunState, f: Frame, raw: TsExpression): Promise<readonly Outcome<Value>[]> => {
  const { ts } = rt.program
  const n = unwrapExpr(ts, raw)
  if (s.fuel-- <= 0) {
    gap(s, n, "execution step limit exceeded")
    return done(s, opaque(s, n))
  }
  if (ts.isIdentifier(n)) return done(s, await readName(rt, s, f, n))
  if (ts.isNumericLiteral(n)) return done(s, literal(Number(n.text)))
  if (ts.isRegularExpressionLiteral(n)) return done<Value>(s, { ...heapAlloc(s, "object"), intrinsic: "RegExp" })
  if (ts.isBigIntLiteral(n)) return done(s, literal(BigInt(n.text.slice(0, -1))))
  if (ts.isStringLiteralLike(n)) return done(s, literal(n.text))
  if (n.kind === ts.SyntaxKind.TrueKeyword || n.kind === ts.SyntaxKind.FalseKeyword) return done(s, literal(n.kind === ts.SyntaxKind.TrueKeyword))
  if (n.kind === ts.SyntaxKind.NullKeyword) return done(s, literal(null))
  if (ts.isArrowFunction(n) || ts.isFunctionExpression(n)) return done(s, functionValue(s, n, f))
  if (ts.isArrayLiteralExpression(n)) return await evaluateArray(rt, s, f, n)
  if (ts.isObjectLiteralExpression(n)) return await evaluateObject(rt, s, f, n)
  if (ts.isPropertyAccessExpression(n) || ts.isElementAccessExpression(n)) return await evaluateMember(rt, s, f, n, false)
  if (ts.isBinaryExpression(n)) return await evaluateBinary(rt, s, f, n)
  if (ts.isPrefixUnaryExpression(n) || ts.isPostfixUnaryExpression(n)) return await evaluateUnary(rt, s, f, n)
  if (ts.isConditionalExpression(n))
    return await chain(
      await evaluate(rt, s, f, n.condition),
      async (a, test) =>
        await chain(choose(a, test), async (b, selected) => {
          observe(b, n, "control", [truth(test)])
          return await evaluate(rt, b, f, selected ? n.whenTrue : n.whenFalse)
        })
    )
  if (ts.isCallExpression(n)) return await evaluateCall(rt, s, f, n)
  if (ts.isNewExpression(n))
    return await chain(
      await evaluate(rt, s, f, n.expression),
      async (a, ctor) => await chain(await argumentsOf(rt, a, f, n.arguments ?? []), async (b, args) => await constructValue(rt, b, n, ctor, args))
    )
  if (ts.isAwaitExpression(n)) return await chain(await evaluate(rt, s, f, n.expression), async (a, v) => awaitValue(a, n, v))
  if (ts.isVoidExpression(n)) return await chain(await evaluate(rt, s, f, n.expression), async (a) => done(a, UNDEFINED))
  if (ts.isTypeOfExpression(n)) return await chain(await evaluate(rt, s, f, n.expression), async (a, v) => done(a, calc("typeof", v)))
  if (ts.isTemplateExpression(n))
    return await chain(
      await sequence(
        s,
        [...n.templateSpans],
        async (a, span) => await chain(await evaluate(rt, a, f, span.expression), async (b, v) => done(b, [calc("string", v), literal(span.literal.text)]))
      ),
      async (a, spans) =>
        done(
          a,
          spans.flat().reduce((v, part) => calc("+", v, part), literal(n.head.text))
        )
    )
  if (ts.isJsxElement(n) || ts.isJsxSelfClosingElement(n) || ts.isJsxFragment(n)) return await evaluateJsx(rt, s, f, n)
  if (ts.isRegularExpressionLiteral(n)) return done(s, atom(fresh(s, "regex"), n.getText(), "opaque"))
  gap(s, n, `expression ${ts.SyntaxKind[n.kind]} has no React model`)
  return done(s, opaque(s, n))
}
