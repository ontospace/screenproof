import { libraryResult } from "./float-input-library"
import { callOwn } from "./float-object-intrinsics"
import { noteImport, resolveReactHook } from "./float-imports"
import { flatMapAsync } from "../../lang/ts/async"
import { retainClassResult } from "./float-class-projection"
import { fromCharCodes, repeatText, stringCall } from "./float-string-code"
import { initializeError } from "./float-error"
import { fromIteration } from "./float-cardinality"
import { bindFunction, applyFunction } from "./float-functions"
import { capturedValue } from "./float-class-scope"
import { commonJsBinding, importedCommonJs, requireCall } from "./float-commonjs"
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

const nonCallable = (v: Value | undefined) => !v || v.kind === "nil" || v.kind === "string" || v.kind === "bool" || v.kind === "number" || v.kind === "symbol"

const resolvedLocal = async (host: ExprHost, node: import("../../lang/ts").CallExpression, v: Value) => {
  if (v.kind === "fn") return v.fn
  // Resolve hoisted declarations and direct imports. A variable or property read may
  // have been reassigned and must use the actual value in the store.
  const { prog, ts } = host.model
  const expr = unwrapExpr(ts, node.expression)
  if (!ts.isIdentifier(expr) || (await prog.isRequireBinding(expr))) return undefined
  const decl = (await prog.symbolOf(expr))?.valueDeclaration
  if (decl && ts.isExportAssignment(decl)) {
    const body = unwrapExpr(ts, decl.expression)
    if (ts.isArrowFunction(body) || ts.isFunctionExpression(body)) return body
  }
  const fn = await prog.resolveCalleeDecl(node)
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

export const lowerCall = async (host: ExprHost, node: import("../../lang/ts").CallExpression, state: FlowState, frame?: Frame): Promise<ExprFlow[]> => {
  const { model: m } = host
  const { ts } = m
  const expr = unwrapExpr(ts, node.expression)
  if (expr.kind === ts.SyntaxKind.SuperKeyword) {
    const initialized = await initializeError(host, node, state, frame)
    if (initialized) return initialized
  }
  const loaded = await requireCall(host, node, state, frame)
  if (loaded) return loaded
  const member = ts.isPropertyAccessExpression(expr) || ts.isElementAccessExpression(expr) ? expr : undefined
  const receiver = member?.expression
  const scope = host.lexical?.scope ?? frame?.scope
  // Select the intrinsic when reading the receiver. An argument can replace
  // the method before the call, and an own property can hide the intrinsic.
  const arrayIteration = value({ kind: "known-object", callable: true })

  const perform = async (s: FlowState, target: Value, recv?: Value, method?: string): Promise<ExprFlow[]> =>
    await flatMapAsync(await argumentsOf(host, node.arguments, s, frame), async (r): Promise<ExprFlow[]> => {
      const st = r.state
      if (r.thrown) return [{ state: st, value: r.values.at(-1) ?? UNDEF, thrown: true }]
      if (r.tail) {
        const fn = await resolvedLocal(host, node, target)
        if (fn) {
          const binding = target.kind === "fn" ? target.binding : undefined
          const args = await parameterValues(m, st, fn, binding ? [...binding.head, ...r.values] : r.values, r.tail)
          if (args) return [...(await host.invoke(fn, node, args, st, frame, binding?.receiver ?? recv, true, target.kind === "fn" ? target.scope : undefined))]
        }
        if (recv && method) {
          const edit = await insertSequence(m, st, recv, method, r.values, r.tail)
          if (edit) return edit
        }
        st.gaps.add("external call with variadic arguments")
        await m.opaqueEffects(st, "variadic call", [...r.values, r.tail], false)
        return await one(st, m.unknown("variadic result"))
      }
      if (ts.isIdentifier(expr) && isAllocationName(expr.text) && (await liveBuiltin(m, expr, expr.text))) {
        const allocated = allocateArray(m, st, node, expr.text, r.values, frame)
        return await choosePath(
          st,
          allocated.valid,
          async (ok) => await one(ok, allocated.result),
          async (err) => [{ state: err, value: OBJECT, thrown: true }]
        )
      }
      if (node.questionDotToken !== undefined) observe(target)
      else demand(st, target)
      if (target.kind === "known-object" && target.library) return await one(st, libraryResult(m, st, target, r.values))
      if (target.kind === "known-object" && target.intrinsic) {
        const result = await callOwn(host, node, st, target, recv, r.values, frame)
        if (result) return result
      }
      const symbolic = await callSymbol(m, st, target, r.values[0])
      if (symbolic) return symbolic
      if (
        r.values[0] &&
        nonNullSymbol(r.values[0]) &&
        ((await liveBuiltin(m, expr, "Number")) ||
          (await liveBuiltin(m, expr, "parseFloat")) ||
          (await liveBuiltin(m, expr, "parseInt")) ||
          (await liveBuiltin(m, expr, "isNaN")) ||
          (await liveBuiltin(m, expr, "isFinite")))
      )
        return [{ state: st, value: OBJECT, thrown: true }]
      const primitive = await callPrimitive(m, st, node, r.values, frame)
      if (primitive !== undefined) return await one(st, primitive)

      const first = r.values[0]
      if (classAt(st, target)?.role === "constructor" || (recv && classAt(st, recv) && target.kind === "nil")) return [{ state: st, value: OBJECT, thrown: true }]
      if (target.kind === "settler") {
        await callSettler(m, st, node, target, first ?? UNDEF)
        return await one(st, UNDEF)
      }
      if (target.kind === "fn") return [...(await applyFunction(host, target, node, r.values, st, frame, recv))]
      if (recv?.kind === "fn") {
        const self = m.ts.isArrowFunction(recv.fn) ? (recv.binding?.receiver ?? UNDEF) : (first ?? UNDEF)
        if (method === "bind") return await one(st, value(bindFunction(recv, self, r.values.slice(1))))
        if (method === "call") return [...(await applyFunction(host, recv, node, r.values.slice(1), st, frame, self))]
        if (method === "apply") {
          const tail = r.values[1] ?? UNDEF
          return await choosePath(
            st,
            nullish(tail),
            async (empty) => await applyFunction(host, recv, node, [], empty, frame, self),
            async (full) => {
              if (tail.kind !== "ref" || full.heap.get(tail.id)?.kind !== "array") {
                full.gaps.add("apply with unresolved array-like argument")
                await m.opaqueEffects(full, "apply", [recv, tail], false)
                return await one(full, m.unknown("apply result"))
              }
              const args = await parameterValues(m, full, recv.fn, recv.binding?.head ?? [], tail)
              if (!args) {
                full.gaps.add("unresolved apply length")
                return await one(full, m.unknown("apply result"))
              }
              return await host.invoke(recv.fn, node, args, full, frame, recv.binding?.receiver ?? self, true, recv.scope)
            }
          )
        }
      }
      const local = await resolvedLocal(host, node, target)
      if (local !== undefined) return [...(await host.invoke(local, node, r.values, st, frame, recv))]

      if (receiver && (await liveBuiltin(m, receiver, "String")) && method === "fromCharCode") return await one(st, fromCharCodes(m, st, r.values))
      const consoleMethod = receiver !== undefined && (await liveBuiltin(m, receiver, "console"))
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
        if (consoleMethod) return await one(st, UNDEF)
        return await choosePath(
          st,
          condition,
          async (ok) => await one(ok, UNDEF),
          async (err) => [{ state: err, value: OBJECT, thrown: true }]
        )
      }
      if (consoleMethod && method !== undefined && ["log", "warn", "error", "debug", "info", "trace"].includes(method)) return await one(st, UNDEF)
      if (
        receiver &&
        method &&
        (((await liveBuiltin(m, receiver, "Reflect")) && method === "ownKeys") ||
          ((await liveBuiltin(m, receiver, "Object")) && (method === "getOwnPropertyNames" || method === "getOwnPropertySymbols")))
      ) {
        const source = first ?? UNDEF
        if (method === "ownKeys" && ["number", "string", "bool", "symbol"].includes(source.kind)) return [{ state: st, thrown: true, value: OBJECT }]
        return await choosePath(
          st,
          nullish(source),
          async (err) => [{ state: err, value: OBJECT, thrown: true }],
          async (ok) => await one(ok, enumerateOwn(m, ok, source, method, node.getText()))
        )
      }
      if (receiver && (await liveBuiltin(m, receiver, "Object")) && (method === "keys" || method === "values" || method === "entries")) {
        const source = first ?? UNDEF
        return await choosePath(
          st,
          nullish(source),
          async (err) => [{ state: err, value: OBJECT, thrown: true }],
          async (ok) => await one(ok, enumerateObject(m, ok, source, method, node.getText()))
        )
      }
      if (receiver !== undefined && (await liveBuiltin(m, receiver, "Map")) && method === "groupBy") {
        const callback = r.values[1]
        if (first?.kind === "ref" && callback?.kind === "fn" && readOnlyCallback(host, callback)) {
          const source = st.heap.get(first.id)
          if (source?.kind === "array") {
            const groups = m.allocate(st, "map", node.getText(), { grouping: { source: first.id, epoch: source.epoch, callback } })
            if (groups.kind === "ref" && source.length) fromIteration(m, st, st.heap.edit(groups.id), source.length)
            return await one(st, groups)
          }
        }
        return await one(st, m.unknown("Map.groupBy input or key projection"))
      }
      if (receiver && method && (recv?.kind === "promise" || (await liveBuiltin(m, receiver, "Promise")))) {
        const p = await promiseCall(m, st, node, method, recv, r.values)
        if (p) return await one(st, p)
      }
      if (await liveBuiltin(m, expr, "queueMicrotask")) return await one(st, (await promiseCall(m, st, node, "queueMicrotask", undefined, r.values))!)

      if (recv !== undefined && method !== undefined) {
        if (recv.kind === "ref" && target.kind === "known-object" && target.dateTime) {
          const date = st.heap.get(recv.id)
          if (date?.dateValue !== undefined && date.epoch === 0) return await one(st, num(date.dateValue))
        }
        if (recv.kind === "ref" && ["indexOf", "lastIndexOf", "includes"].includes(method)) {
          const object = st.heap.get(recv.id)
          if (object?.kind === "array" && object.length) {
            const found = await arraySearch(m, st, recv, method, object.length, r.values, node.getText())
            if (found) return found
          }
        }
        const iter = collectionIterator(m, st, recv, method)
        const length = iter && lengthsOf(iter, st)
        if (iter && length) return await one(st, value({ kind: "iterator", snapshot: iter, length, sample: m.unknown("iteration value") }))
        const regular = regexMethod(m, st, recv, method, r.values, node.getText())
        if (regular !== undefined) return await one(st, regular)
        const validMutation = mutationCanContinue(st, recv, method, r.values)
        if (validMutation !== undefined) {
          return await choosePath(
            st,
            validMutation,
            async (ok) => await one(ok, (await collectionCall(m, ok, node, recv, method, r.values, frame)) ?? UNDEF),
            async (err) => [{ state: err, value: OBJECT, thrown: true }]
          )
        }
        if (iterates.has(method) && recv.kind === "ref" && st.heap.get(recv.id)?.kind === "array" && lengthsOf(recv, st)) {
          if (nonCallable(target) || (target === arrayIteration && nonCallable(first))) return [{ state: st, value: OBJECT, thrown: true }]
          const species = ["map", "filter", "flatMap"].includes(method) && st.heap.get(recv.id)?.fields.has("constructor")
          if (target === arrayIteration && first?.kind === "fn" && !species)
            return await runIteration(host, node, recv, method, first, r.values, st, readOnlyCallback(host, first), frame)
          const reason = species ? "custom array species" : method + " callback or method"
          st.gaps.add(reason + " is unmodelled")
          await m.opaqueEffects(st, reason, [recv, target, ...r.values], false)
          return await one(st, m.unknown(reason))
        } else if (method === "sort" && first && !readOnlyCallback(host, first)) {
          await m.opaqueEffects(st, "sort comparator", [recv, first], false)
        }
        if (recv.kind === "string" && method === "repeat") {
          const result = repeatText(st, recv, first)
          if (result !== undefined) return result
        }
        const result = await collectionCall(m, st, node, recv, method, r.values, frame)
        if (result !== undefined) return await one(st, result)
        if (
          recv.kind === "string" &&
          ["toLowerCase", "toUpperCase", "trim", "trimStart", "trimEnd", "startsWith", "endsWith", "includes", "charCodeAt", "codePointAt", "charAt"].includes(method)
        ) {
          return await one(st, stringCall(m, st, recv, method, r.values) ?? m.unknown(`string.${method}`))
        }
      }
      if (target.kind === "opaque" && (recv === undefined || recv.kind === "opaque") && first?.kind === "fn") {
        const hook = await resolveReactHook(m, expr, receiver, method)
        if (hook === "useMemo") return [...(await applyFunction(host, first, node, [], st, frame, undefined))]
        if (hook === "useCallback") return await one(st, first)
      }
      for (const item of r.values) demand(st, item)
      const callback = target.kind === "known-object" && receiver === undefined && ts.isIdentifier(expr)
      await m.opaqueEffects(st, node.getText(), recv === undefined ? r.values : [recv, ...r.values], callback)
      const out = m.unknown(`return of ${node.expression.getText()}`)
      if (method) await retainClassResult(m, st, node, recv, out)
      const result = await one(st, out)
      return st.catchDepth > 0 ? [...result, { state: cloneFlow(st), value: OBJECT, thrown: true }] : result
    })

  const invokeTarget = async (s: FlowState, target: Value, recv?: Value, method?: string) =>
    node.questionDotToken === undefined
      ? await perform(s, target, recv, method)
      : await choosePath(
          s,
          nullish(observe(target)),
          async (short) => await one(short, UNDEF),
          async (at) => await perform(at, target, recv, method)
        )
  if (receiver !== undefined && member !== undefined) {
    if (ts.isPropertyAccessExpression(member) && member.questionDotToken === undefined && node.questionDotToken === undefined) {
      const hook = await resolveReactHook(m, expr, receiver, member.name.text)
      if (hook !== undefined) return await perform(state, m.unknown(`react.${hook}`), m.unknown("react"), hook)
    }
    return await step(await evaluate(host, receiver, state, frame), async (s, recv) => {
      const callable = async (st: FlowState) => {
        const get = async (at: FlowState, method: JsPropertyKey, privateName = false) => {
          const base = recv.kind === "ref" ? at.heap.get(recv.id) : undefined
          // Prototype lookup must not insert a method into the element map.
          const found =
            !privateName && base && (base.kind === "array" || base.kind === "map")
              ? await one(at, base.fields.get(method) ?? (base.kind === "array" && typeof method === "string" && iterates.has(method) ? arrayIteration : OBJECT))
              : await readProperty(host, at, recv, method, member, frame, privateName)
          return await step(found, async (ready, fn) => await invokeTarget(ready, fn, recv, typeof method === "string" ? method : undefined))
        }
        if (ts.isPropertyAccessExpression(member)) return await get(st, await propertyKey(m, member.name, scope), ts.isPrivateIdentifier(member.name))
        return await step(await evaluate(host, member.argumentExpression, st, frame), async (at, key) => {
          const name = literalKey(observe(key))
          if (name !== undefined) return await get(at, name)
          const symbolic = symbolicClassMethod(at, recv, key)
          if (symbolic) return await invokeTarget(at, value(symbolic), recv)
          if (classAt(at, recv)) at.gaps.add("class call has an unresolved method key")
          return await invokeTarget(at, m.unknown("computed call target"), recv)
        })
      }
      return await choosePath(
        s,
        nullish(member.questionDotToken !== undefined ? observe(recv) : demand(s, recv)),
        async (short) => (member.questionDotToken !== undefined ? await one(short, UNDEF) : [{ state: short, value: OBJECT, thrown: true }]),
        callable
      )
    })
  }

  if (ts.isIdentifier(expr) && node.questionDotToken === undefined) {
    const id = await m.prog.symbolId(expr)
    const bound =
      (await importedCommonJs(m, state, expr)) ??
      (id !== undefined ? (capturedValue(m, state, scope, id) ?? state.cells.get(id) ?? m.moduleCells.get(id)) : undefined) ??
      (await commonJsBinding(m, state, expr))
    if (!bound && !(await resolveReactHook(m, expr))) await noteImport(m, state, expr)
    // Built-ins and declared/local functions are resolved in perform; no evaluation
    // of an unresolved symbol is needed before argument evaluation in this fragment.
    return await perform(state, bound ?? m.unknown(`callee ${expr.text}`))
  }
  return await step(await evaluate(host, node.expression, state, frame), async (s, target) => await invokeTarget(s, target))
}
