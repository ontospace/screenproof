import { rawTemplate } from "./float-templates"
import { withSpread, type Applied } from "./float-arguments"
import { typedWidths } from "./float-types"
import { readBinding } from "./float-ambient"
import { awaitNamespace, suspend } from "./float-promises"
import { demand, observe } from "./float-demand"
import { runtimeType } from "./float-values"
import { membership } from "./float-membership"
import { reference } from "./float-reference"
import { bindObjectLiteral, fieldHistory, literalKey } from "./float-records"
import { declaredAccessor, readProjection } from "./float-class-projection"
import { joinPaths } from "./float-join"
import { compress } from "./float-summary"
import { slotCases } from "./float-slots"
// Expression evaluation is ordered. Each branch carries its store and short-circuit guard.
import type { TsExpression } from "../ast-utils"
import { spreadLiteral } from "./float-spread"
import { readObjectField } from "./float-alias"
import { assertNonNull, readElement, readIndexed } from "./float-collections"
import { lowerCall } from "./float-invoke"
import { lowerNew } from "./float-new"
import { classAt, classRead, defineClass, privateAccessValid, propertyKey } from "./float-classes"
import { isSymbolGlobal, nonNullSymbol, rejectsSymbolOperands, symbolConstructor, symbolReceiver, type JsPropertyKey } from "./float-symbols"
import { missingStartupBinding } from "./float-startup"
import { classInstanceof } from "./float-class-instanceof"
import { symbolicClassMethod } from "./float-class-keys"
import { primitiveKey } from "./float-property-key"
import { initializedNamespace, linkedClassValue, moduleNamespace } from "./float-class-exports"
import { capturedValue, type ClassLexical, type ClassScope } from "./float-class-scope"
import {
  bool,
  cloneFlow,
  concreteValue,
  fork,
  NULL,
  nullish,
  num,
  OBJECT,
  symbolCell,
  textValue,
  toNumber,
  truthOf,
  UNDEF,
  value,
  type CallNode,
  type ExprFlow,
  type FloatModel,
  type FlowState,
  type Fn,
  type Frame,
  type Value,
} from "./float-model"
import { applyBinary, bindKnownGlobals, liveBuiltin, numberProperty } from "./float-primitives"
import { constOf, knownGuard, FALSE, literal, not, ONE, term, type Term } from "./float-terms"

export interface ExprHost {
  readonly model: FloatModel
  readonly lexical?: ClassLexical
  readonly staticBlock?: (node: import("typescript").ClassStaticBlockDeclaration, state: FlowState, lexical: ClassLexical, frame?: Frame) => readonly ExprFlow[]
  readonly invoke: (
    callee: Fn,
    call: import("./float-model").CallNode,
    args: readonly Value[],
    state: FlowState,
    frame?: Frame,
    receiver?: Value,
    packed?: boolean,
    scope?: ClassScope
  ) => readonly ExprFlow[]
}

export const one = (state: FlowState, v: Value): ExprFlow[] => [{ state, value: v }]
export const step = (flows: readonly ExprFlow[], continuation: (state: FlowState, v: Value) => readonly ExprFlow[]): ExprFlow[] =>
  flows.flatMap((r) => (r.thrown ? [r] : continuation(r.state, r.value)))

export const choosePath = (s: FlowState, test: Term, whenTrue: (st: FlowState) => readonly ExprFlow[], whenFalse: (st: FlowState) => readonly ExprFlow[]): ExprFlow[] => {
  const flag = knownGuard(s.facts, test)
  if (flag === true) return [...whenTrue(s)]
  if (flag === false) return [...whenFalse(s)]
  return [...whenTrue(fork(s, test)), ...whenFalse(fork(s, not(test)))]
}

export type ArgumentsFlow = Applied
export const argumentsOf = (host: ExprHost, args: readonly TsExpression[], s: FlowState, frame?: Frame): ArgumentsFlow[] => {
  let paths: ArgumentsFlow[] = [{ state: s, values: [] }]
  for (const [index, arg] of args.entries()) {
    if (host.model.ts.isSpreadElement(arg)) return paths.flatMap((p) => withSpread(host, args.slice(index), p, frame))
    paths = paths.flatMap((path) => {
      if (path.thrown) return [path]
      return joinPaths(evaluate(host, arg, path.state, frame)).map((p) => ({
        state: p.state,
        values: [...path.values, p.value],
        ...(p.thrown ? { thrown: true as const } : {}),
      }))
    })
  }
  return paths
}

const isCast = (ts: FloatModel["ts"], n: TsExpression): boolean => ts.isAsExpression(n) || ts.isTypeAssertionExpression(n) || ts.isSatisfiesExpression(n)

export const getProperty = (m: FloatModel, s: FlowState, v: Value, name: JsPropertyKey): Value => {
  if (v.kind === "string" && name === "length") return num(v.length)
  if (v.kind === "string" && name === Symbol.iterator) return value({ kind: "known-object", callable: true })
  if (v.kind === "ref") {
    const o = s.heap.get(v.id)
    if (o !== undefined) {
      if (name === "BYTES_PER_ELEMENT" && o.typedArrayKind) return num(typedWidths[o.typedArrayKind]!)
      if (name === "length" && o.length !== undefined) return num(o.length)
      if (o.kind === "array" && typeof name === "string" && /^(?:0|[1-9]\d*)$/.test(name)) return readIndexed(m, s, v, literal(Number(name)))
      return m.getField(s, v.id, name)
    }
  }
  return m.unknown(`property .${String(name)}`)
}

export const readProperty = (host: ExprHost, s: FlowState, receiver: Value, name: JsPropertyKey, node: CallNode, frame?: Frame, privateName = false): ExprFlow[] => {
  if (receiver.kind === "opaque" && typeof name === "string") {
    const result = readProjection(host.model, s, receiver, name)
    if (result) return one(s, result)
  }
  const special = classRead(host, s, receiver, name, node, frame, privateName)
  if (special !== undefined) return special
  const record = receiver.kind === "ref" ? s.heap.get(receiver.id) : undefined
  if (receiver.kind === "ref" && record?.kind === "record") {
    if (record.dateValue !== undefined && record.epoch === 0 && !record.written && !record.computed && name === "getTime")
      return one(s, value({ kind: "known-object", callable: true, dateTime: true }))
    const member = declaredAccessor(host.model, s, receiver, name)
    if (member?.unknown) return one(s, host.model.unknown("unresolved getter"))
    if (member) return member.get ? [...host.invoke(member.get, node, [], s, frame, receiver)] : one(s, UNDEF)
    const getter = record.getters?.get(name)
    return getter ? [...host.invoke(getter, node, [], s, frame, receiver)] : readObjectField(host.model, s, receiver.id, name)
  }
  return one(s, getProperty(host.model, s, receiver, name))
}

const bindArrayLiteral = (host: ExprHost, expr: import("typescript").ArrayLiteralExpression, s: FlowState, frame?: Frame): ExprFlow[] => {
  const { model: m } = host
  const { ts } = m
  if (expr.elements.some(ts.isSpreadElement)) return spreadLiteral(host, s, expr, frame)
  return argumentsOf(host, expr.elements, s, frame).map((p) => {
    if (p.thrown) return { state: p.state, value: p.values.at(-1) ?? UNDEF, thrown: true }
    const fields = new Map(p.values.map((v, i) => [String(i), v]))
    const holes = expr.elements.flatMap((item, i) => (ts.isOmittedExpression(item) ? [i] : []))
    const dense = !holes.length
    return { state: p.state, value: m.allocate(p.state, "array", expr.getText(), { length: literal(expr.elements.length), fields, holes, dense: literal(dense) }) }
  })
}

const castOrNonNull = (host: ExprHost, node: TsExpression, s: FlowState, frame?: Frame): ExprFlow[] | undefined => {
  const { model: m } = host
  const { ts } = m
  if (ts.isParenthesizedExpression(node) || ts.isAsExpression(node) || ts.isTypeAssertionExpression(node) || ts.isSatisfiesExpression(node)) {
    return evaluate(host, node.expression, s, frame)
  }
  if (ts.isNonNullExpression(node)) {
    return step(evaluate(host, node.expression, s, frame), (st, v) => {
      assertNonNull(m, st, node, demand(st, v), frame)
      return one(st, v)
    })
  }
  if (isCast(ts, node)) return one(s, m.unknown("type assertion"))
  return undefined
}

const applyUpdate = (host: ExprHost, node: import("typescript").PrefixUnaryExpression | import("typescript").PostfixUnaryExpression, s: FlowState, frame?: Frame): ExprFlow[] => {
  const { model: m } = host
  const { ts } = m
  const delta = node.operator === ts.SyntaxKind.PlusPlusToken ? "plus" : "minus"
  return reference(host, s, node.operand, frame).flatMap((r) => {
    if (r.thrown) return [{ state: r.state, value: r.target, thrown: true as const }]
    if (nonNullSymbol(r.target)) return [{ state: r.state, value: OBJECT, thrown: true as const }]
    const old = toNumber(r.target)
    const next = old === undefined ? m.unknown("increment operand") : num(term(delta, old, ONE))
    const result = ts.isPostfixUnaryExpression(node) && old !== undefined ? num(old) : next
    return step(r.put(r.state, next), (at) => one(at, result))
  })
}

// At the right edge of a logical expression the left value is dead.
// Split there first, then join the stores that reach the right operand.
// A short-circuit exit still carries the original value, including its
// identity, nullability and sign of zero. Exceptions bypass both edges.
const logical = (host: ExprHost, node: import("typescript").BinaryExpression, op: string, state: FlowState, frame?: Frame): ExprFlow[] => {
  const paths = evaluate(host, node.left, state, frame)
  const stop: ExprFlow[] = []
  const next: ExprFlow[] = []
  for (const path of paths) {
    if (path.thrown) {
      stop.push(path)
      continue
    }
    const { state: s, value: left } = path
    observe(left)
    const guard = op === "??" ? nullish(left) : op === "||" ? not(truthOf(left)) : truthOf(left)
    const take = knownGuard(s.facts, guard)
    if (take !== false) next.push({ state: take === true ? s : fork(s, guard), value: UNDEF })
    if (take !== true) stop.push({ state: take === false ? s : fork(s, not(guard)), value: left })
  }
  const m = host.model
  const live = next.length > 3 ? joinPaths(next) : next
  const inputs =
    m.compactPaths && live.length > m.pathLimit
      ? compress(
          m,
          live.map((p) => ({ state: p.state, completion: "next" as const }))
        )
      : live
  const right = inputs.flatMap((p) => evaluate(host, node.right, p.state, frame))
  return [...right, ...stop]
}

const evalBinary = (host: ExprHost, node: import("typescript").BinaryExpression, s: FlowState, frame?: Frame): ExprFlow[] => {
  const m = host.model
  const { ts } = m
  const op = node.operatorToken.getText()
  const conversionError = (at: FlowState, left: Value, right: Value): ExprFlow[] => {
    const conversions = [left, right].filter((item) => !primitiveKey(item))
    if (conversions.length) {
      at.gaps.add("operand conversion before symbol TypeError is unmodelled")
      m.opaqueEffects(at, "operand conversion", conversions, false)
    }
    return [{ state: at, value: OBJECT, thrown: true }]
  }
  if (op === "instanceof") return classInstanceof(host, node, s, frame)
  if (op === "in" && ts.isPrivateIdentifier(node.left)) {
    const key = propertyKey(m, node.left, host.lexical?.scope ?? frame?.scope)
    return step(evaluate(host, node.right, s, frame), (at, recv) => {
      if (recv.kind !== "ref" && recv.kind !== "opaque") return [{ state: at, value: OBJECT, thrown: true }]
      const valid = privateAccessValid(at, recv, key)
      if (valid !== undefined) return one(at, bool(valid))
      at.gaps.add("unresolved private class brand")
      return one(at, m.unknown("class brand test"))
    })
  }
  if (node.operatorToken.kind >= ts.SyntaxKind.FirstAssignment && node.operatorToken.kind <= ts.SyntaxKind.LastAssignment) {
    return reference(host, s, node.left, frame, op !== "=").flatMap((r) => {
      if (r.thrown) return [{ state: r.state, value: r.target, thrown: true as const }]
      const logical = op === "&&=" || op === "||=" || op === "??="
      const write = (prior: FlowState) =>
        step(evaluate(host, node.right, prior, frame), (out, rhs) => {
          if (rejectsSymbolOperands(op.slice(0, -1), r.target, rhs)) return conversionError(out, r.target, rhs)
          const next = op === "=" || logical ? rhs : applyBinary(m, out, node, op.slice(0, -1), r.target, rhs, frame)
          return r.put(out, next)
        })
      const when = op === "&&=" ? truthOf(r.target) : op === "||=" ? not(truthOf(r.target)) : op === "??=" ? nullish(r.target) : undefined
      return when === undefined ? write(r.state) : choosePath(r.state, when, write, (st) => one(st, r.target))
    })
  }
  if (op === "&&" || op === "||" || op === "??") return logical(host, node, op, s, frame)
  return step(evaluate(host, node.left, s, frame), (st, l) => {
    if (op === ",") return evaluate(host, node.right, st, frame)
    return step(evaluate(host, node.right, st, frame), (end, r) =>
      op === "in" ? membership(m, end, l, r) : rejectsSymbolOperands(op, l, r) ? conversionError(end, l, r) : one(end, applyBinary(m, end, node, op, l, r, frame))
    )
  })
}

export const evaluate = (host: ExprHost, node: TsExpression, s: FlowState, frame?: Frame): ExprFlow[] => {
  const m = host.model
  const { ts } = m
  if (!m.canStep(s)) return one(s, m.unknown("expression budget"))
  const cast = castOrNonNull(host, node, s, frame)
  if (cast !== undefined) return cast
  if (ts.isMetaProperty(node)) {
    if (node.keywordToken === ts.SyntaxKind.ImportKeyword) return one(s, OBJECT)
    if (host.lexical) return one(s, UNDEF)
    if (frame && ts.isConstructorDeclaration(frame.fn) && frame.receiver) {
      const cls = classAt(s, frame.receiver)
      if (frame.receiver.kind === "ref" && s.heap.get(frame.receiver.id)?.classOpenDispatch) return one(s, m.unknown("subclass new.target"))
      if (cls) return one(s, value({ kind: "ref", id: cls.definition.id }))
    }
    return one(s, frame && !ts.isArrowFunction(frame.fn) ? UNDEF : m.unknown("new.target"))
  }
  if (ts.isTaggedTemplateExpression(node)) {
    const tagged = rawTemplate(host, node, s, frame)
    if (tagged) return tagged
  }
  if (ts.isTemplateExpression(node)) {
    let paths = one(s, textValue(node.head.text))
    for (const part of node.templateSpans) {
      paths = step(paths, (st, prefix) =>
        step(evaluate(host, part.expression, st, frame), (next, v) => {
          if (nonNullSymbol(v)) return [{ state: next, value: OBJECT, thrown: true }]
          const x = concreteValue(v)
          if (prefix.kind === "string" && prefix.text !== undefined && (x !== undefined || constOf(v.undef) === true))
            return one(next, textValue(prefix.text + String(x) + part.literal.text))
          const str = m.fromType(next, m.prog.checker.getStringType(), "template string", false)
          if (str.kind === "string" && prefix.kind === "string") {
            const size = v.kind === "string" && constOf(nullish(v)) === false ? term("plus", prefix.length, v.length) : undefined
            if (size) return one(next, value({ ...str, length: term("plus", size, literal(part.literal.text.length)) }))
          }
          return one(next, str)
        })
      )
    }
    return paths
  }
  if (ts.isNumericLiteral(node)) return one(s, num(Number(node.text)))
  if (ts.isStringLiteral(node) || ts.isNoSubstitutionTemplateLiteral(node)) return one(s, textValue(node.text))
  if (node.kind === ts.SyntaxKind.TrueKeyword || node.kind === ts.SyntaxKind.FalseKeyword) return one(s, bool(node.kind === ts.SyntaxKind.TrueKeyword))
  if (node.kind === ts.SyntaxKind.NullKeyword) return one(s, NULL)
  if (node.kind === ts.SyntaxKind.ThisKeyword) return one(s, host.lexical?.receiver ?? frame?.receiver ?? (frame ? UNDEF : m.unknown("unbound this")))
  if (ts.isOmittedExpression(node)) return one(s, UNDEF)
  if (ts.isRegularExpressionLiteral(node)) {
    const close = node.text.lastIndexOf("/")
    return one(s, value({ kind: "regex", source: node.text.slice(1, close), flags: node.text.slice(close + 1) }))
  }
  if (ts.isArrowFunction(node) || ts.isFunctionExpression(node))
    return one(
      s,
      value({
        kind: "fn",
        fn: node,
        allocation: {},
        scope: host.lexical?.scope ?? frame?.scope,
        ...(ts.isArrowFunction(node) ? { binding: { receiver: host.lexical?.receiver ?? frame?.receiver ?? UNDEF, head: [] } } : {}),
      })
    )
  if (ts.isIdentifier(node)) {
    const key = symbolCell(m, node)
    const old =
      key !== undefined
        ? (capturedValue(m, s, host.lexical?.scope ?? frame?.scope, key) ?? s.cells.get(key) ?? (s.startupProjection ? undefined : m.moduleCells.get(key)))
        : undefined
    const imported = old ?? linkedClassValue(m, s, node) ?? moduleNamespace(m, s, node)
    if (imported !== undefined) return readBinding(m, s, node, imported)
    if (key !== undefined && s.startupProjection?.has(key)) return one(s, missingStartupBinding(m, s, node.text))
    if (node.text === "undefined" && liveBuiltin(m, node, "undefined")) return one(s, UNDEF)
    if (isSymbolGlobal(m, node)) return one(s, s.startupProjection ? missingStartupBinding(m, s, node.text) : symbolConstructor(m, s))
    const global = bindKnownGlobals(m, node)
    if (global !== undefined) return one(s, global)
    if (s.startupProjection) return one(s, missingStartupBinding(m, s, node.text))
    return one(s, m.unknown(`unresolved value ${node.text}`))
  }
  if (ts.isArrayLiteralExpression(node)) return bindArrayLiteral(host, node, s, frame)
  if (ts.isObjectLiteralExpression(node)) return bindObjectLiteral(host, node, s, frame)
  if (ts.isClassExpression(node)) return defineClass(host, node, s, frame)
  if (ts.isBinaryExpression(node)) return evalBinary(host, node, s, frame)
  if (ts.isConditionalExpression(node)) {
    return step(evaluate(host, node.condition, s, frame), (st, c) =>
      choosePath(
        st,
        truthOf(observe(c)),
        (t) => evaluate(host, node.whenTrue, t, frame),
        (f) => evaluate(host, node.whenFalse, f, frame)
      )
    )
  }
  if (ts.isPrefixUnaryExpression(node) || ts.isPostfixUnaryExpression(node)) {
    if (node.operator === ts.SyntaxKind.PlusPlusToken || node.operator === ts.SyntaxKind.MinusMinusToken) return applyUpdate(host, node, s, frame)
    return step(evaluate(host, node.operand, s, frame), (st, v) => {
      if (node.operator === ts.SyntaxKind.ExclamationToken) return one(st, bool(not(truthOf(observe(v)))))
      if (nonNullSymbol(v)) return [{ state: st, value: OBJECT, thrown: true }]
      const n = toNumber(demand(st, v))
      if (n !== undefined && (node.operator === ts.SyntaxKind.PlusToken || node.operator === ts.SyntaxKind.MinusToken)) {
        return one(st, num(node.operator === ts.SyntaxKind.MinusToken ? term("neg", n) : n))
      }
      return one(st, m.unknown(`unary operator ${node.getText()}`))
    })
  }
  if (ts.isTypeOfExpression(node))
    return step(evaluate(host, node.expression, s, frame), (st, v) =>
      one(st, v.kind === "ref" && (classAt(st, v)?.role === "constructor" || symbolReceiver(st, v.id)) && constOf(nullish(v)) === false ? textValue("function") : runtimeType(m, v))
    )
  if (ts.isVoidExpression(node)) return step(evaluate(host, node.expression, s, frame), (st) => one(st, UNDEF))
  if (ts.isPropertyAccessExpression(node) || ts.isElementAccessExpression(node)) {
    // A const enum selection is an inlined literal. Normal enum members
    // remain mutable and must be looked up in the current object store.
    if (ts.isPropertyAccessExpression(node) && ts.isIdentifier(node.expression)) {
      const declaration = m.prog.symbolOf(node.expression)?.valueDeclaration
      if (declaration && ts.isEnumDeclaration(declaration) && ts.getCombinedModifierFlags(declaration) & ts.ModifierFlags.Const) {
        const result = m.prog.checker.getConstantValue(node)
        if (result !== undefined) return one(s, typeof result === "number" ? num(literal(result)) : textValue(result))
      }
    }
    if (ts.isPropertyAccessExpression(node) && node.name.text === "BYTES_PER_ELEMENT" && ts.isIdentifier(node.expression)) {
      const id = node.expression.text
      if (Object.hasOwn(typedWidths, id) && liveBuiltin(m, node.expression, id)) return one(s, num(typedWidths[id]!))
    }
    if (ts.isPropertyAccessExpression(node) && liveBuiltin(m, node.expression, "Number")) {
      const c = numberProperty(node.name.text)
      if (c !== undefined) return one(s, num(c))
    }
    return step(evaluate(host, node.expression, s, frame), (st, recv) =>
      choosePath(
        st,
        nullish(node.questionDotToken !== undefined ? observe(recv) : demand(st, recv)),
        (err) => (node.questionDotToken !== undefined ? one(err, UNDEF) : [{ state: err, value: OBJECT, thrown: true }]),
        (ok) => {
          const record = recv.kind === "ref" && ok.heap.get(recv.id)?.kind === "record" ? recv.id : undefined
          const readField = (at: FlowState, name: JsPropertyKey, privateName?: boolean) => readProperty(host, at, recv, name, node, frame, privateName)
          if (ts.isPropertyAccessExpression(node)) return readField(ok, propertyKey(m, node.name, host.lexical?.scope ?? frame?.scope), ts.isPrivateIdentifier(node.name))
          return step(evaluate(host, node.argumentExpression, ok, frame), (end, ix) => {
            const key = literalKey(ix)
            if (record !== undefined) {
              if (key !== undefined) return readField(end, key)
              if (classAt(end, recv)) {
                const method = symbolicClassMethod(end, recv, ix)
                if (method) return one(end, value(method))
                end.gaps.add("class property lookup has an unresolved key")
                return one(end, m.unknown("computed class property"))
              }
              if (ix.kind === "string") return one(end, fieldHistory(m, end.heap.get(record)!, ix))
            } else if (key === "length" || typeof key === "symbol") return readField(end, key)
            if (nonNullSymbol(ix)) return one(end, m.unknown("property with unresolved symbol identity"))
            return slotCases(m, end, () => readElement(m, end, node, recv, ix, frame))
          })
        }
      )
    )
  }
  if (ts.isCallExpression(node)) return lowerCall(host, node, s, frame)
  if (ts.isNewExpression(node)) return lowerNew(host, node, s, frame)
  if (ts.isAwaitExpression(node) || ts.isYieldExpression(node)) {
    if (
      m.replayStarted &&
      ts.isAwaitExpression(node) &&
      ts.isCallExpression(node.expression) &&
      node.expression.expression.kind === ts.SyntaxKind.ImportKeyword &&
      node.expression.arguments.length === 1
    ) {
      return step(evaluate(host, node.expression.arguments[0]!, s, frame), (st, v) => {
        const ns = v.kind === "string" && v.text !== undefined && constOf(nullish(v)) === false ? initializedNamespace(m, st, node.getSourceFile(), v.text) : undefined
        if (ns) return awaitNamespace(host, st, ns, node, frame)
        m.opaqueEffects(st, "dynamic import requires an initialized non-thenable module", [v], false)
        return one(st, m.unknown("dynamic module namespace"))
      })
    }
    const arg = node.expression !== undefined ? evaluate(host, node.expression, s, frame) : one(s, UNDEF)
    return step(arg, (st, v) => {
      if (ts.isAwaitExpression(node)) return suspend(host, st, v, node, frame)
      m.opaqueEffects(st, "yield", [], true)
      return one(st, v.kind === "opaque" ? m.unknown("suspension value") : v)
    })
  }
  if (ts.isSpreadElement(node)) return evaluate(host, node.expression, s, frame)
  s.gaps.add(`expression ${ts.SyntaxKind[node.kind]} is unmodelled`)
  return one(s, m.unknown(`expression ${node.getText()}`))
}

export const forkNullish = (v: Value): Value => value(v, FALSE, FALSE)
export const safeContinuation = (s: FlowState, p: Term): FlowState => (constOf(p) === true ? s : fork(s, p))
export const detachedCopy = (s: FlowState): FlowState => cloneFlow(s)
