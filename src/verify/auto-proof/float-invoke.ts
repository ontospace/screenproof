import { retainClassResult } from "./float-class-projection"
import { fromCharCodes, repeatText, stringCall } from "./float-string-code"
import { initializeError } from "./float-error"
import { fromIteration } from "./float-cardinality"
import { bindFunction, applyFunction } from "./float-functions"
import { capturedValue } from "./float-class-scope"
import { classAt, propertyKey } from "./float-classes"
import { symbolicClassMethod } from "./float-class-keys"
import { literalKey } from "./float-records"
import { parameterValues, insertSequence } from "./float-arguments"
import { promiseCall, callSettler } from "./float-promises"
import { demand, observe } from "./float-demand"
// Lower calls after evaluating receivers and arguments in JavaScript order.
import { unwrapExpr, type TsNode } from "../ast-utils"
import { enumerateOwn, enumerateObject, collectionIterator } from "./float-enumeration"
import { arraySearch } from "./float-array"
import { iterates, runIteration } from "./float-iteration"
import { collectionCall, mutationCanContinue } from "./float-collections"
import { argumentsOf, choosePath, evaluate, readProperty, one, step, type ExprHost } from "./float-expr"
import { value, cloneFlow, lengthsOf, nullish, num, OBJECT, truthOf, UNDEF, type ExprFlow, type FlowState, type Frame, type Value } from "./float-model"
import { regexMethod } from "./float-regexp"
import { allocateArray, callPrimitive, isAllocationName, liveBuiltin } from "./float-primitives"
import { callSymbol, nonNullSymbol, type JsPropertyKey } from "./float-symbols"
import { not } from "./float-terms"

const resolvedLocal = (host: ExprHost, node: import("typescript").CallExpression, v: Value) => {
  if (v.kind === "fn") return v.fn
  // Resolve hoisted declarations and direct imports. A variable or property read may
  // have been reassigned and must use the actual value in the store.
  const { prog, ts } = host.model
  const expr = unwrapExpr(ts, node.expression)
  if (!ts.isIdentifier(expr)) return undefined
  const decl = prog.symbolOf(expr)?.valueDeclaration
  if (decl && ts.isExportAssignment(decl)) {
    const body = unwrapExpr(ts, decl.expression)
    if (ts.isArrowFunction(body) || ts.isFunctionExpression(body)) return body
  }
  const fn = prog.resolveCalleeDecl(node)
  return fn !== undefined && ts.isFunctionDeclaration(fn) && fn.body !== undefined ? fn : undefined
}

export const readOnlyCallback = (host: ExprHost, arg: Value): boolean => {
  if (arg.kind !== "fn" || arg.fn.body === undefined) return false
  const { ts } = host.model
  let pure = true
  const walk = (n: TsNode): void => {
    if (!pure || ts.isFunctionLike(n)) return
    if (
      ts.isCallExpression(n) ||
      ts.isNewExpression(n) ||
      ts.isAwaitExpression(n) ||
      ts.isYieldExpression(n) ||
      ts.isDeleteExpression(n) ||
      (ts.isBinaryExpression(n) && n.operatorToken.kind >= ts.SyntaxKind.FirstAssignment && n.operatorToken.kind <= ts.SyntaxKind.LastAssignment) ||
      ((ts.isPrefixUnaryExpression(n) || ts.isPostfixUnaryExpression(n)) && (n.operator === ts.SyntaxKind.PlusPlusToken || n.operator === ts.SyntaxKind.MinusMinusToken))
    ) {
      pure = false
      return
    }
    ts.forEachChild(n, walk)
  }
  walk(arg.fn.body)
  return pure
}

export const lowerCall = (host: ExprHost, node: import("typescript").CallExpression, state: FlowState, frame?: Frame): ExprFlow[] => {
  const { model: m } = host
  const { ts } = m
  const expr = unwrapExpr(ts, node.expression)
  if (expr.kind === ts.SyntaxKind.SuperKeyword) {
    const initialized = initializeError(host, node, state, frame)
    if (initialized) return initialized
  }
  const member = ts.isPropertyAccessExpression(expr) || ts.isElementAccessExpression(expr) ? expr : undefined
  const receiver = member?.expression
  const scope = host.lexical?.scope ?? frame?.scope

  const perform = (s: FlowState, target: Value, recv?: Value, method?: string): ExprFlow[] =>
    argumentsOf(host, node.arguments, s, frame).flatMap((r): ExprFlow[] => {
      const st = r.state
      if (r.thrown) return [{ state: st, value: r.values.at(-1) ?? UNDEF, thrown: true }]
      if (r.tail) {
        const fn = resolvedLocal(host, node, target)
        if (fn) {
          const binding = target.kind === "fn" ? target.binding : undefined
          const args = parameterValues(m, st, fn, binding ? [...binding.head, ...r.values] : r.values, r.tail)
          if (args) return [...host.invoke(fn, node, args, st, frame, binding?.receiver ?? recv, true, target.kind === "fn" ? target.scope : undefined)]
        }
        if (recv && method) {
          const edit = insertSequence(m, st, recv, method, r.values, r.tail)
          if (edit) return edit
        }
        st.gaps.add("external call with variadic arguments")
        m.opaqueEffects(st, "variadic call", [...r.values, r.tail], false)
        return one(st, m.unknown("variadic result"))
      }
      if (ts.isIdentifier(expr) && isAllocationName(expr.text) && liveBuiltin(m, expr, expr.text)) {
        const allocated = allocateArray(m, st, node, expr.text, r.values, frame)
        return choosePath(
          st,
          allocated.valid,
          (ok) => one(ok, allocated.result),
          (err) => [{ state: err, value: OBJECT, thrown: true }]
        )
      }
      if (node.questionDotToken !== undefined) observe(target)
      else demand(st, target)
      const symbolic = callSymbol(m, st, target, r.values[0])
      if (symbolic) return symbolic
      if (
        r.values[0] &&
        nonNullSymbol(r.values[0]) &&
        (liveBuiltin(m, expr, "Number") ||
          liveBuiltin(m, expr, "parseFloat") ||
          liveBuiltin(m, expr, "parseInt") ||
          liveBuiltin(m, expr, "isNaN") ||
          liveBuiltin(m, expr, "isFinite"))
      )
        return [{ state: st, value: OBJECT, thrown: true }]
      const primitive = callPrimitive(m, st, node, r.values, frame)
      if (primitive !== undefined) return one(st, primitive)

      const first = r.values[0]
      if (classAt(st, target)?.role === "constructor" || (recv && classAt(st, recv) && target.kind === "nil")) return [{ state: st, value: OBJECT, thrown: true }]
      if (target.kind === "settler") {
        callSettler(m, st, node, target, first ?? UNDEF)
        return one(st, UNDEF)
      }
      if (target.kind === "fn") return [...applyFunction(host, target, node, r.values, st, frame, recv)]
      if (recv?.kind === "fn") {
        const self = m.ts.isArrowFunction(recv.fn) ? (recv.binding?.receiver ?? UNDEF) : (first ?? UNDEF)
        if (method === "bind") return one(st, value(bindFunction(recv, self, r.values.slice(1))))
        if (method === "call") return [...applyFunction(host, recv, node, r.values.slice(1), st, frame, self)]
        if (method === "apply") {
          const tail = r.values[1] ?? UNDEF
          return choosePath(
            st,
            nullish(tail),
            (empty) => applyFunction(host, recv, node, [], empty, frame, self),
            (full) => {
              if (tail.kind !== "ref" || full.heap.get(tail.id)?.kind !== "array") {
                full.gaps.add("apply with unresolved array-like argument")
                m.opaqueEffects(full, "apply", [recv, tail], false)
                return one(full, m.unknown("apply result"))
              }
              const args = parameterValues(m, full, recv.fn, recv.binding?.head ?? [], tail)
              if (!args) {
                full.gaps.add("unresolved apply length")
                return one(full, m.unknown("apply result"))
              }
              return host.invoke(recv.fn, node, args, full, frame, recv.binding?.receiver ?? self, true, recv.scope)
            }
          )
        }
      }
      const local = resolvedLocal(host, node, target)
      if (local !== undefined) return [...host.invoke(local, node, r.values, st, frame, recv)]

      if (receiver && liveBuiltin(m, receiver, "String") && method === "fromCharCode") return one(st, fromCharCodes(m, st, r.values))
      const consoleMethod = receiver !== undefined && liveBuiltin(m, receiver, "console")
      const assertion = (ts.isIdentifier(expr) && (expr.text === "assert" || expr.text === "invariant")) || (consoleMethod && method === "assert")
      if (assertion && first !== undefined) {
        const condition = truthOf(first)
        m.offer(
          st,
          {
            node,
            code: "ts/unreachable-or-assertion-fail",
            bad: not(condition),
            assertion: true,
            property: `assertion ${node.arguments[0]?.getText()} holds on every path`,
            message: `Assertion \`${node.arguments[0]?.getText()}\` can fail.`,
            remediation: "Fix the assertion or establish its condition before the call.",
          },
          frame
        )
        if (consoleMethod) return one(st, UNDEF)
        return choosePath(
          st,
          condition,
          (ok) => one(ok, UNDEF),
          (err) => [{ state: err, value: OBJECT, thrown: true }]
        )
      }
      if (consoleMethod && method !== undefined && ["log", "warn", "error", "debug", "info", "trace"].includes(method)) return one(st, UNDEF)
      if (
        receiver &&
        method &&
        ((liveBuiltin(m, receiver, "Reflect") && method === "ownKeys") ||
          (liveBuiltin(m, receiver, "Object") && (method === "getOwnPropertyNames" || method === "getOwnPropertySymbols")))
      ) {
        const source = first ?? UNDEF
        if (method === "ownKeys" && ["number", "string", "bool", "symbol"].includes(source.kind)) return [{ state: st, thrown: true, value: OBJECT }]
        return choosePath(
          st,
          nullish(source),
          (err) => [{ state: err, value: OBJECT, thrown: true }],
          (ok) => one(ok, enumerateOwn(m, ok, source, method, node.getText()))
        )
      }
      if (receiver && liveBuiltin(m, receiver, "Object") && (method === "keys" || method === "values" || method === "entries")) {
        const source = first ?? UNDEF
        return choosePath(
          st,
          nullish(source),
          (err) => [{ state: err, value: OBJECT, thrown: true }],
          (ok) => one(ok, enumerateObject(m, ok, source, method, node.getText()))
        )
      }
      if (receiver !== undefined && liveBuiltin(m, receiver, "Map") && method === "groupBy") {
        const callback = r.values[1]
        if (first?.kind === "ref" && callback?.kind === "fn" && readOnlyCallback(host, callback)) {
          const source = st.heap.get(first.id)
          if (source?.kind === "array") {
            const groups = m.allocate(st, "map", node.getText(), { grouping: { source: first.id, epoch: source.epoch, callback } })
            if (groups.kind === "ref" && source.length) fromIteration(m, st, st.heap.edit(groups.id), source.length)
            return one(st, groups)
          }
        }
        return one(st, m.unknown("Map.groupBy input or key projection"))
      }
      if (receiver && method && (recv?.kind === "promise" || liveBuiltin(m, receiver, "Promise"))) {
        const p = promiseCall(m, st, node, method, recv, r.values)
        if (p) return one(st, p)
      }
      if (liveBuiltin(m, expr, "queueMicrotask")) return one(st, promiseCall(m, st, node, "queueMicrotask", undefined, r.values)!)

      if (recv !== undefined && method !== undefined) {
        if (recv.kind === "ref" && target.kind === "known-object" && target.dateTime) {
          const date = st.heap.get(recv.id)
          if (date?.dateValue !== undefined && date.epoch === 0) return one(st, num(date.dateValue))
        }
        if (recv.kind === "ref" && ["indexOf", "lastIndexOf", "includes"].includes(method)) {
          const object = st.heap.get(recv.id)
          if (object?.kind === "array" && object.length) {
            const found = arraySearch(m, st, recv, method, object.length, r.values, node.getText())
            if (found) return found
          }
        }
        const iter = collectionIterator(m, st, recv, method)
        const length = iter && lengthsOf(iter, st)
        if (iter && length) return one(st, value({ kind: "iterator", snapshot: iter, length, sample: m.unknown("iteration value") }))
        const regular = regexMethod(m, st, recv, method, r.values, node.getText())
        if (regular !== undefined) return one(st, regular)
        const validMutation = mutationCanContinue(st, recv, method, r.values)
        if (validMutation !== undefined) {
          return choosePath(
            st,
            validMutation,
            (ok) => one(ok, collectionCall(m, ok, node, recv, method, r.values, frame) ?? UNDEF),
            (err) => [{ state: err, value: OBJECT, thrown: true }]
          )
        }
        if (first && iterates.has(method) && recv.kind === "ref" && st.heap.get(recv.id)?.kind === "array" && lengthsOf(recv, st)) {
          if (first.kind === "fn") return runIteration(host, node, recv, method, first, r.values, st, readOnlyCallback(host, first), frame)
          m.opaqueEffects(st, method + " callback", [recv, first], false)
        } else if (method === "sort" && first && !readOnlyCallback(host, first)) {
          m.opaqueEffects(st, "sort comparator", [recv, first], false)
        }
        if (recv.kind === "string" && method === "repeat") {
          const result = repeatText(st, recv, first)
          if (result !== undefined) return result
        }
        const result = collectionCall(m, st, node, recv, method, r.values, frame)
        if (result !== undefined) return one(st, result)
        if (
          recv.kind === "string" &&
          ["toLowerCase", "toUpperCase", "trim", "trimStart", "trimEnd", "startsWith", "endsWith", "includes", "charCodeAt", "codePointAt", "charAt"].includes(method)
        ) {
          return one(st, stringCall(m, st, recv, method, r.values) ?? m.unknown(`string.${method}`))
        }
      }
      for (const item of r.values) demand(st, item)
      const callback = target.kind === "known-object" && receiver === undefined && ts.isIdentifier(expr)
      m.opaqueEffects(st, node.getText(), recv === undefined ? r.values : [recv, ...r.values], callback)
      const out = m.unknown(`return of ${node.expression.getText()}`)
      if (method) retainClassResult(m, st, node, recv, out)
      const result = one(st, out)
      return st.catchDepth > 0 ? [...result, { state: cloneFlow(st), value: OBJECT, thrown: true }] : result
    })

  const invokeTarget = (s: FlowState, target: Value, recv?: Value, method?: string) =>
    node.questionDotToken === undefined
      ? perform(s, target, recv, method)
      : choosePath(
          s,
          nullish(observe(target)),
          (short) => one(short, UNDEF),
          (at) => perform(at, target, recv, method)
        )
  if (receiver !== undefined && member !== undefined) {
    return step(evaluate(host, receiver, state, frame), (s, recv) => {
      const callable = (st: FlowState) => {
        const get = (at: FlowState, method: JsPropertyKey, privateName = false) => {
          const base = recv.kind === "ref" ? at.heap.get(recv.id) : undefined
          // Prototype lookup must not insert a method into the element map.
          const found =
            !privateName && base && (base.kind === "array" || base.kind === "map")
              ? one(at, base.fields.get(method) ?? OBJECT)
              : readProperty(host, at, recv, method, member, frame, privateName)
          return step(found, (ready, fn) => invokeTarget(ready, fn, recv, typeof method === "string" ? method : undefined))
        }
        if (ts.isPropertyAccessExpression(member)) return get(st, propertyKey(m, member.name, scope), ts.isPrivateIdentifier(member.name))
        return step(evaluate(host, member.argumentExpression, st, frame), (at, key) => {
          const name = literalKey(observe(key))
          if (name !== undefined) return get(at, name)
          const symbolic = symbolicClassMethod(at, recv, key)
          if (symbolic) return invokeTarget(at, value(symbolic), recv)
          if (classAt(at, recv)) at.gaps.add("class call has an unresolved method key")
          return invokeTarget(at, m.unknown("computed call target"), recv)
        })
      }
      return choosePath(
        s,
        nullish(member.questionDotToken !== undefined ? observe(recv) : demand(s, recv)),
        (short) => (member.questionDotToken !== undefined ? one(short, UNDEF) : [{ state: short, value: OBJECT, thrown: true }]),
        callable
      )
    })
  }

  if (ts.isIdentifier(expr) && node.questionDotToken === undefined) {
    const id = m.prog.symbolId(expr)
    const bound = id !== undefined ? (capturedValue(m, state, scope, id) ?? state.cells.get(id) ?? m.moduleCells.get(id)) : undefined
    // Built-ins and declared/local functions are resolved in perform; no evaluation
    // of an unresolved symbol is needed before argument evaluation in this fragment.
    return perform(state, bound ?? m.unknown(`callee ${expr.text}`))
  }
  return step(evaluate(host, node.expression, state, frame), (s, target) => invokeTarget(s, target))
}
