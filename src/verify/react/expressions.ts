import { equalityUse, testPresence } from "./ref-presence"
import { observe } from "./model"
import type * as TypeScript from "typescript"
import { unwrapExpr, type TsExpression } from "../ast-utils"
import { arrayValue, functionValue, knownArray, memberKey, nameCanAssign, readCalleeMember, readMember, readName, writeMember, writeName, heapAlloc } from "./bindings"
import { constructValue, invoke } from "./calls"
import { awaitValue } from "./execute"
import { evaluateJsx } from "./jsx"
import { importReactModule } from "./imports"
import { atom, chain, done, fresh, gap, literal, loc, opaque, sequence, UNDEFINED, type Binary, type Frame, type Outcome, type RunState, type Runtime, type Value } from "./model"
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

const evaluateArray = (rt: Runtime, s: RunState, f: Frame, n: TypeScript.ArrayLiteralExpression) =>
  chain(
    sequence(s, [...n.elements], (state, el, cell) => {
      const { ts } = rt.program
      if (ts.isOmittedExpression(el)) {
        gap(state, el, "sparse array literal")
        return done(state, [UNDEFINED])
      }
      if (!ts.isSpreadElement(el))
        return chain(evaluate(rt, state, f, el), (a, value) => {
          // Track a primitive through array transformations. Distinct slots of the same
          // array can independently switch between equal-valued placeholders.
          if (value.kind !== "literal" || value.value == null || value.slot) return done(a, [value])
          return done<Value[]>(a, [{ ...value, slot: { array: loc(n), cell } }])
        })
      return chain(evaluate(rt, state, f, el.expression), (a, spread) => {
        const elements = knownArray(a, spread)
        if (elements === undefined) gap(a, el, "spread from unresolved iterator")
        return done(a, elements ?? [opaque(a, el)])
      })
    }),
    (a, elements) => done(a, arrayValue(a, elements.flat()))
  )

const evaluateObject = (rt: Runtime, s: RunState, f: Frame, n: TypeScript.ObjectLiteralExpression) => {
  const { ts } = rt.program
  return chain(
    sequence(s, [...n.properties], (state, el): readonly Outcome<readonly (readonly [string, Value])[]>[] => {
      if (ts.isSpreadAssignment(el))
        return chain(evaluate(rt, state, f, el.expression), (a, rest) => {
          const entries = propertyEntries(a, rest)
          if (entries === undefined) gap(a, el, "object spread has unresolved keys")
          return done(a, entries ?? [])
        })
      const key = memberKey(rt, el.name)
      if (key === undefined || ts.isGetAccessorDeclaration(el) || ts.isSetAccessorDeclaration(el)) {
        gap(state, el, "computed or accessor object property")
        return done(state, [])
      }
      if (ts.isPropertyAssignment(el)) return chain(evaluate(rt, state, f, el.initializer), (a, value) => done(a, [[key, value]]))
      if (ts.isShorthandPropertyAssignment(el)) return done(state, [[key, readName(rt, state, f, el.name)]])
      if (ts.isMethodDeclaration(el)) return done(state, [[key, functionValue(state, el, f)]])
      gap(state, el, "unsupported object member")
      return done(state, [])
    }),
    (a, props) => done(a, heapAlloc(a, "object", props.flat()))
  )
}

type MemberExpression = TypeScript.PropertyAccessExpression | TypeScript.ElementAccessExpression
const member = (rt: Runtime, s: RunState, f: Frame, n: MemberExpression): readonly Outcome<{ readonly value: Value; readonly key: string | undefined }>[] =>
  chain(evaluate(rt, s, f, n.expression), (a, value) => {
    if (rt.program.ts.isPropertyAccessExpression(n)) return done(a, { value, key: n.name.text })
    return chain(evaluate(rt, a, f, n.argumentExpression), (b, k) => done(b, { value, key: literalString(k) }))
  })

// Optional-chain arguments and property index expressions are evaluated only on the live receiver branch.
const evaluateMember = (rt: Runtime, s: RunState, f: Frame, n: MemberExpression, callee: boolean): readonly Outcome<Value>[] =>
  chain(evaluate(rt, s, f, n.expression), (a, value) => {
    const { ts } = rt.program
    return chain(n.questionDotToken === undefined ? done(a, false) : choose(a, value, "nullish"), (b, skip) => {
      if (skip) return done(b, OPTIONAL_SKIP)
      if (value === OPTIONAL_SKIP && (n.flags & ts.NodeFlags.OptionalChain) !== 0) return done(b, OPTIONAL_SKIP)
      return chain(ts.isPropertyAccessExpression(n) ? done(b, literal(n.name.text)) : evaluate(rt, b, f, n.argumentExpression), (c, prop) => {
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
        const result = callee ? readCalleeMember(rt, c, recv, key, n) : readMember(rt, c, recv, key, n)
        return done(c, value.kind === "state-read" && !callee ? { kind: "state-read", slot: value.slot, current: result, path: [...(value.path ?? []), key] } : result)
      })
    })
  })

export const OPTIONAL_SKIP = literal(undefined)

interface LValue {
  readonly value: Value
  readonly writable?: boolean
  readonly write: (s: RunState, v: Value) => void
}

const lvalue = (rt: Runtime, s: RunState, f: Frame, raw: TsExpression, read = true): readonly Outcome<LValue>[] => {
  const { ts } = rt.program
  const n = unwrapExpr(ts, raw)
  if (ts.isIdentifier(n)) return done(s, { value: readName(rt, s, f, n), writable: nameCanAssign(rt, n), write: (a, v) => writeName(rt, a, f, n, v) })
  if (ts.isPropertyAccessExpression(n) || ts.isElementAccessExpression(n))
    return chain(member(rt, s, f, n), (a, { value, key }) =>
      key === undefined
        ? done(a, { value: opaque(a, n), write: (b) => gap(b, n, "computed assignment key is unresolved") })
        : done(a, { value: read ? readMember(rt, a, value, key, n) : UNDEFINED, write: (b, v) => writeMember(b, value, key, v, n) })
    )
  gap(s, n, "destructuring assignment is not modeled")
  return done(s, { value: opaque(s, n), write: () => undefined })
}

const evaluateBinary = (rt: Runtime, s: RunState, f: Frame, n: TypeScript.BinaryExpression): readonly Outcome<Value>[] => {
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
    return chain(lvalue(rt, s, f, n.left, op !== ts.SyntaxKind.EqualsToken), (a, cell) => {
      const select = logical === undefined ? done(a, true) : choose(a, cell.value, logical === "nullish" ? "nullish" : "truth")
      return chain(select, (b, selected) => {
        if ((logical === "or" ? !selected : selected) === false) return done(b, cell.value)
        return chain(evaluate(rt, b, f, n.right), (c, rhs) => {
          if (cell.writable === false) return [{ kind: "throw", state: c, value: literal("Assignment to a const binding") }]
          const v = symbol === undefined ? rhs : calc(symbol, cell.value, rhs)
          if (symbol === undefined && logical === undefined && op !== ts.SyntaxKind.EqualsToken) gap(c, n, "compound assignment operator is not modeled")
          cell.write(c, v)
          return done(c, v)
        })
      })
    })
  return chain(evaluate(rt, s, f, n.left), (a, left) => {
    if (logical !== undefined)
      return chain(choose(a, left, logical === "nullish" ? "nullish" : "truth"), (b, selected) => {
        if (logical === "nullish") testPresence(b, left)
        observe(b, n, "control", [logical === "nullish" ? calc("nullish", left) : truth(left)])
        return (logical === "or" ? !selected : selected) ? evaluate(rt, b, f, n.right) : done(b, left === OPTIONAL_SKIP ? UNDEFINED : left)
      })
    return chain(evaluate(rt, a, f, n.right), (b, right) => {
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

const evaluateUnary = (rt: Runtime, s: RunState, f: Frame, n: TypeScript.PrefixUnaryExpression | TypeScript.PostfixUnaryExpression): readonly Outcome<Value>[] => {
  const { ts } = rt.program
  if (n.operator === ts.SyntaxKind.PlusPlusToken || n.operator === ts.SyntaxKind.MinusMinusToken)
    return chain(lvalue(rt, s, f, n.operand), (a, cell) => {
      if (cell.writable === false) return [{ kind: "throw", state: a, value: literal("Assignment to a const binding") }]
      const value = calc(n.operator === ts.SyntaxKind.PlusPlusToken ? "+" : "-", calc("+", cell.value), literal(1))
      cell.write(a, value)
      return done(a, ts.isPrefixUnaryExpression(n) ? value : cell.value)
    })
  return chain(evaluate(rt, s, f, n.operand), (a, value) => {
    if (n.operator === ts.SyntaxKind.ExclamationToken) return done(a, calc("!", value))
    if (n.operator === ts.SyntaxKind.PlusToken) return done(a, calc("+", value))
    if (n.operator === ts.SyntaxKind.MinusToken) return done(a, calc("-", value))
    gap(a, n, "unary operator has no React model")
    return done(a, opaque(a, n))
  })
}

const argumentsOf = (rt: Runtime, s: RunState, f: Frame, args: readonly TsExpression[], dev = false): readonly Outcome<readonly Value[]>[] =>
  chain(
    sequence(s, args, (a, arg, index) => {
      // JSX development metadata includes a self reference. The runtime never
      // reads it for the returned element. Keep executing all argument effects.
      if (dev && index === 5 && arg.kind === rt.program.ts.SyntaxKind.ThisKeyword) return done(a, [atom("jsxDEV:this", "this", "opaque") as Value])
      if (!rt.program.ts.isSpreadElement(arg)) return chain(evaluate(rt, a, f, arg), (b, value) => done(b, [value]))
      return chain(evaluate(rt, a, f, arg.expression), (b, spread) => {
        const values = knownArray(b, spread)
        if (values === undefined) gap(b, arg, "call spread uses an unresolved iterator")
        return done(b, values ?? [opaque(b, arg)])
      })
    }),
    (a, argsResolved) => done(a, argsResolved.flat())
  )

const evaluateCall = (rt: Runtime, s: RunState, f: Frame, n: TypeScript.CallExpression): readonly Outcome<Value>[] => {
  const { ts } = rt.program
  const fn = unwrapExpr(ts, n.expression)
  if (fn.kind === ts.SyntaxKind.ImportKeyword) return chain(argumentsOf(rt, s, f, n.arguments), (a, args) => importReactModule(rt, a, n, args[0]))
  return chain(ts.isPropertyAccessExpression(fn) || ts.isElementAccessExpression(fn) ? evaluateMember(rt, s, f, fn, true) : evaluate(rt, s, f, fn), (a, value) =>
    chain(
      value === OPTIONAL_SKIP && (n.flags & ts.NodeFlags.OptionalChain) !== 0 ? done(a, true) : n.questionDotToken === undefined ? done(a, false) : choose(a, value, "nullish"),
      (b, skip) => {
        if (skip) return done(b, OPTIONAL_SKIP)
        return chain(argumentsOf(rt, b, f, n.arguments, value.kind === "api" && value.name === "jsx:jsxDEV"), (c, args) => invoke(rt, c, f, n, value, args))
      }
    )
  )
}

export const evaluate = (rt: Runtime, s: RunState, f: Frame, raw: TsExpression): readonly Outcome<Value>[] => {
  const { ts } = rt.program
  const n = unwrapExpr(ts, raw)
  if (s.fuel-- <= 0) {
    gap(s, n, "execution step limit exceeded")
    return done(s, opaque(s, n))
  }
  if (ts.isIdentifier(n)) return done(s, readName(rt, s, f, n))
  if (ts.isNumericLiteral(n)) return done(s, literal(Number(n.text)))
  if (ts.isRegularExpressionLiteral(n)) return done<Value>(s, { ...heapAlloc(s, "object"), intrinsic: "RegExp" })
  if (ts.isBigIntLiteral(n)) return done(s, literal(BigInt(n.text.slice(0, -1))))
  if (ts.isStringLiteralLike(n)) return done(s, literal(n.text))
  if (n.kind === ts.SyntaxKind.TrueKeyword || n.kind === ts.SyntaxKind.FalseKeyword) return done(s, literal(n.kind === ts.SyntaxKind.TrueKeyword))
  if (n.kind === ts.SyntaxKind.NullKeyword) return done(s, literal(null))
  if (ts.isArrowFunction(n) || ts.isFunctionExpression(n)) return done(s, functionValue(s, n, f))
  if (ts.isArrayLiteralExpression(n)) return evaluateArray(rt, s, f, n)
  if (ts.isObjectLiteralExpression(n)) return evaluateObject(rt, s, f, n)
  if (ts.isPropertyAccessExpression(n) || ts.isElementAccessExpression(n)) return evaluateMember(rt, s, f, n, false)
  if (ts.isBinaryExpression(n)) return evaluateBinary(rt, s, f, n)
  if (ts.isPrefixUnaryExpression(n) || ts.isPostfixUnaryExpression(n)) return evaluateUnary(rt, s, f, n)
  if (ts.isConditionalExpression(n))
    return chain(evaluate(rt, s, f, n.condition), (a, test) =>
      chain(choose(a, test), (b, selected) => {
        observe(b, n, "control", [truth(test)])
        return evaluate(rt, b, f, selected ? n.whenTrue : n.whenFalse)
      })
    )
  if (ts.isCallExpression(n)) return evaluateCall(rt, s, f, n)
  if (ts.isNewExpression(n))
    return chain(evaluate(rt, s, f, n.expression), (a, ctor) => chain(argumentsOf(rt, a, f, n.arguments ?? []), (b, args) => constructValue(rt, b, n, ctor, args)))
  if (ts.isAwaitExpression(n)) return chain(evaluate(rt, s, f, n.expression), (a, v) => awaitValue(a, n, v))
  if (ts.isVoidExpression(n)) return chain(evaluate(rt, s, f, n.expression), (a) => done(a, UNDEFINED))
  if (ts.isTypeOfExpression(n)) return chain(evaluate(rt, s, f, n.expression), (a, v) => done(a, calc("typeof", v)))
  if (ts.isTemplateExpression(n))
    return chain(
      sequence(s, [...n.templateSpans], (a, span) => chain(evaluate(rt, a, f, span.expression), (b, v) => done(b, [calc("string", v), literal(span.literal.text)]))),
      (a, spans) =>
        done(
          a,
          spans.flat().reduce((v, part) => calc("+", v, part), literal(n.head.text))
        )
    )
  if (ts.isJsxElement(n) || ts.isJsxSelfClosingElement(n) || ts.isJsxFragment(n)) return evaluateJsx(rt, s, f, n)
  if (ts.isRegularExpressionLiteral(n)) return done(s, atom(fresh(s, "regex"), n.getText(), "opaque"))
  gap(s, n, `expression ${ts.SyntaxKind[n.kind]} has no React model`)
  return done(s, opaque(s, n))
}
