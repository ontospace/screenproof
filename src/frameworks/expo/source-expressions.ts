// Expression semantics for Expo/Exact extraction. Branches carry independent heaps
// so a property write through an alias changes subsequent reads on that path only.
import type TS from "typescript"
import { negate } from "../../check/routing/condition"
import { unwrapExpr } from "../../verify/ast-utils"
import { declarationValue, importBinding, staticProperty } from "./source-bindings"
import { canChangeBetweenInvocations } from "./source-mutability"
import {
  asCondition,
  bindSlot,
  choose,
  closure,
  compare,
  describe,
  empty,
  fields,
  functionNode,
  isNullish,
  literal,
  one,
  opaque,
  referencedObjects,
  truth,
  type Datum,
  type FlowRuntime,
  type FlowState,
  type JsxNode,
  type Outcome,
} from "./source-values"

export const readValue = (rt: FlowRuntime, s: FlowState, base: Datum, key: string, node: TS.Node): Datum => {
  const custom = rt.hooks.read?.(base, key, s, node)
  if (custom !== undefined) return custom
  if (base.kind === "api") return { ...base, names: [...base.names, key] }
  if (base.kind === "list") return rt.input(node, key)
  if (base.kind === "object") return s.heap.get(base.id)?.fields.get(key) ?? empty
  if (base.kind === "symbolic") {
    const root = base.base ?? base.key
    const path = [...(base.path ?? []), key]
    const input = { ...rt.input(node, `${base.label}.${key}`, JSON.stringify([root, path])), base: root, path }
    rt.inputs.set(input.key, input)
    return input
  }
  if (base.kind === "literal" && typeof base.value === "string") {
    if (key === "length") return literal(base.value.length)
    if (String(Number(key)) === key) return literal(base.value[Number(key)])
  }
  s.issues.push({ node, reason: `Property access on ${describe(base)}` })
  return rt.input(node, key)
}

const scopedConst = (ts: typeof TS, n: TS.Declaration): n is TS.VariableDeclaration =>
  ts.isVariableDeclaration(n) &&
  ts.isVariableDeclarationList(n.parent) &&
  (n.parent.flags & ts.NodeFlags.Const) !== 0 &&
  ts.isVariableStatement(n.parent.parent) &&
  ts.isSourceFile(n.parent.parent.parent)

const identifier = (rt: FlowRuntime, s: FlowState, u: TS.Identifier): readonly Outcome[] => {
  const { ts, checker, symbolOf } = rt.program
  const id = bindSlot(rt, s, u)
  let stored = id === undefined ? undefined : s.locals.get(id)
  if (stored === undefined && ts.isShorthandPropertyAssignment(u.parent) && u.parent.name === u) {
    const sym = checker.getShorthandAssignmentValueSymbol(u.parent)
    const decl = sym?.valueDeclaration
    const named = decl !== undefined && (ts.isVariableDeclaration(decl) || ts.isBindingElement(decl) || ts.isParameter(decl)) ? decl.name : undefined
    if (named !== undefined && ts.isIdentifier(named) && named !== u) return identifier(rt, s, named)
  }
  if (s.depth > 0 && canChangeBetweenInvocations(rt.program, u)) {
    return opaque(rt, s, u, `Module binding "${u.text}" can change between invocations`)
  }
  if (stored !== undefined) return one(s, stored)
  const api = importBinding(rt.program, u)
  if (api !== undefined) return one(s, api)
  const symbol = symbolOf(u)
  const decl = symbol?.valueDeclaration ?? symbol?.declarations?.[0]
  if ((decl === undefined || decl.getSourceFile().isDeclarationFile) && ["Boolean", "String", "JSON", "crypto", "Date", "fetch", "Headers", "Number", "Math"].includes(u.text)) {
    return one(s, { kind: "api", module: "host", names: [u.text] })
  }
  if (decl !== undefined && functionNode(ts, decl)) {
    const fn = closure(rt, s, decl)
    if (id !== undefined) s.locals.set(id, fn)
    return one(s, fn)
  }
  if (decl !== undefined && scopedConst(ts, decl) && decl.initializer !== undefined && id !== undefined) {
    s.locals.set(id, rt.input(decl, u.text))
    return rt.evaluate(s, decl.initializer).map((outcome) => {
      outcome.state.locals.set(id, outcome.value)
      for (const object of referencedObjects(outcome.state, outcome.value)) outcome.state.globalObjects.add(object)
      return outcome
    })
  }
  const value = declarationValue(rt.program, decl)
  if (value !== undefined && functionNode(ts, value)) return one(s, closure(rt, s, value))
  if (symbol === undefined && u.text === "undefined") return one(s, empty)
  stored = rt.input(decl ?? u, u.text, id)
  return one(s, stored)
}

const opt = (rt: FlowRuntime, state: FlowState, base: Datum, optional: boolean, present: (next: FlowState) => readonly Outcome[]): readonly Outcome[] => {
  if (!optional) return present(state)
  const cond = isNullish(rt, base)
  const nil = choose(state, cond)
  const some = choose(state, negate(cond))
  return [...(nil === undefined ? [] : one(nil, empty)), ...(some === undefined ? [] : present(some))]
}

const primitiveMath = (op: string, a: Datum, b: Datum): Datum | undefined => {
  if (a.kind !== "literal" || b.kind !== "literal") return undefined
  const x = a.value,
    y = b.value
  if (op === "+" && (typeof x === "string" || typeof y === "string")) return literal(String(x) + String(y))
  if (typeof x !== "number" || typeof y !== "number") return undefined
  switch (op) {
    case "+":
      return literal(x + y)
    case "-":
      return literal(x - y)
    case "*":
      return literal(x * y)
    case "/":
      return literal(x / y)
    case "%":
      return literal(x % y)
    default:
      return undefined
  }
}

export const sequence = (rt: FlowRuntime, s: FlowState, nodes: readonly TS.Expression[]): readonly Outcome<readonly Datum[]>[] =>
  nodes.reduce<readonly Outcome<readonly Datum[]>[]>(
    (outcomes, node) => outcomes.flatMap(({ state, value }) => rt.evaluate(state, node).map((next) => ({ state: next.state, value: [...value, next.value] }))),
    one(s, [])
  )

const evaluateAssignment = (rt: FlowRuntime, s: FlowState, expr: TS.BinaryExpression): readonly Outcome[] => {
  const { ts } = rt.program
  const lhs = unwrapExpr(ts, expr.left)
  if (ts.isIdentifier(lhs)) {
    const id = bindSlot(rt, s, lhs)
    if (id === undefined) return opaque(rt, s, lhs, "Unresolved assignment target")
    return rt.evaluate(s, expr.right).map((v) => {
      v.state.locals.set(id, v.value)
      return v
    })
  }
  if (!ts.isPropertyAccessExpression(lhs) && !ts.isElementAccessExpression(lhs)) return opaque(rt, s, lhs, "Unsupported assignment target")
  return rt.evaluate(s, lhs.expression).flatMap(({ state, value: base }) => {
    const keys = ts.isPropertyAccessExpression(lhs) ? one(state, literal(lhs.name.text)) : rt.evaluate(state, lhs.argumentExpression)
    return keys.flatMap(({ state: atKey, value: key }) =>
      rt.evaluate(atKey, expr.right).map((v) => {
        const name = key.kind === "literal" ? String(key.value) : undefined
        const object = base.kind === "object" ? v.state.heap.get(base.id) : undefined
        if (object !== undefined && name !== undefined && !object.array && name !== "__proto__") {
          object.fields.set(name, v.value)
          v.state.events.push({ kind: "object-write", node: lhs, values: [base, literal(name), v.value] })
        } else {
          v.state.issues.push({ node: lhs, reason: "Write through an unmodeled object, array, or computed property" })
        }
        return v
      })
    )
  })
}

const binary = (rt: FlowRuntime, s: FlowState, e: TS.BinaryExpression): readonly Outcome[] => {
  const op = e.operatorToken.getText()
  if (op === "=") return evaluateAssignment(rt, s, e)
  return rt.evaluate(s, e.left).flatMap(({ state, value: left }) => {
    if (op === "&&" || op === "||" || op === "??") {
      const reach = op === "??" ? isNullish(rt, left) : op === "&&" ? truth(rt, left) : negate(truth(rt, left))
      const next = choose(state, reach)
      const skip = choose(state, negate(reach))
      return [...(skip === undefined ? [] : one(skip, left)), ...(next === undefined ? [] : rt.evaluate(next, e.right))]
    }
    return rt.evaluate(state, e.right).flatMap(({ state: atRight, value: right }) => {
      if (op === ",") return one(atRight, right)
      if (["===", "!==", "==", "!=", "<", "<=", ">", ">="].includes(op)) return one(atRight, asCondition(compare(rt, op, left, right)))
      const computed = primitiveMath(op, left, right)
      return computed !== undefined ? one(atRight, computed) : opaque(rt, atRight, e, `Unsupported symbolic operator "${op}"`)
    })
  })
}

const object = (rt: FlowRuntime, s: FlowState, e: TS.ObjectLiteralExpression): readonly Outcome[] => {
  const { ts } = rt.program
  const entries = e.properties.reduce<readonly Outcome<ReadonlyMap<string, Datum>>[]>(
    (states, prop) =>
      states.flatMap(({ state, value: fieldsSoFar }) => {
        if (ts.isSpreadAssignment(prop)) {
          return rt.evaluate(state, prop.expression).map((v) => {
            const spread = fields(v.state, v.value)
            if (spread === undefined && !(v.value.kind === "literal" && v.value.value == null)) v.state.issues.push({ node: prop, reason: "Object spread of unknown shape" })
            return { state: v.state, value: new Map([...fieldsSoFar, ...(spread ?? [])]) }
          })
        }
        const key = staticProperty(ts, prop.name)
        if (key === undefined || key === "__proto__") {
          state.issues.push({ node: prop, reason: "Object computed property or prototype mutation" })
          return one(state, fieldsSoFar)
        }
        const values = ts.isMethodDeclaration(prop)
          ? one<Datum>(state, closure(rt, state, prop))
          : ts.isShorthandPropertyAssignment(prop)
            ? rt.evaluate(state, prop.name)
            : ts.isPropertyAssignment(prop)
              ? rt.evaluate(state, prop.initializer)
              : opaque(rt, state, prop, "Unsupported object accessor")
        return values.map((v) => ({ state: v.state, value: new Map([...fieldsSoFar, [key, v.value]]) }))
      }),
    one(s, new Map<string, Datum>())
  )
  return entries.map((entry) => ({ state: entry.state, value: rt.alloc(entry.state, false, entry.value) }))
}

const call = (rt: FlowRuntime, s: FlowState, node: TS.CallExpression): readonly Outcome[] => {
  const ts = rt.program.ts
  const calleeExpr = unwrapExpr(ts, node.expression)
  if (ts.isPropertyAccessExpression(calleeExpr) && calleeExpr.questionDotToken !== undefined) {
    return rt
      .evaluate(s, calleeExpr.expression)
      .flatMap(({ state, value }) => opt(rt, state, value, true, (next) => callWith(rt, next, readValue(rt, next, value, calleeExpr.name.text, calleeExpr), node)))
  }
  return rt.evaluate(s, calleeExpr).flatMap((callee) => callWith(rt, callee.state, callee.value, node))
}

const callWith = (rt: FlowRuntime, s: FlowState, callee: Datum, node: TS.CallExpression | TS.NewExpression): readonly Outcome[] =>
  opt(rt, s, callee, rt.program.ts.isCallExpression(node) && node.questionDotToken !== undefined, (next) =>
    sequence(rt, next, node.arguments ?? []).flatMap(({ state, value: args }) => {
      if (callee.kind === "function") return rt.invoke(state, callee, args)
      if (callee.kind === "api") {
        if (callee.module === "host" && callee.names.length === 1 && callee.names[0] === "Boolean") {
          return one(state, asCondition(truth(rt, args[0] ?? empty)))
        }
        if (callee.module === "host" && callee.names.length === 1 && callee.names[0] === "String" && args[0]?.kind === "literal") {
          return one(state, literal(String(args[0].value)))
        }
        const outcome = rt.hooks.call?.(callee, args, state, node)
        if (outcome !== undefined) return outcome
      }
      if (rt.program.ts.isCallExpression(node) && rt.hooks.allowOpaqueCall?.(node, args, callee) === true) return one(state, rt.input(node, node.getText()))
      return opaque(rt, state, node, `Call to ${describe(callee)} has no effect model`)
    })
  )

const jsx = (rt: FlowRuntime, s: FlowState, node: JsxNode): readonly Outcome[] => {
  const { ts } = rt.program
  const start = ts.isJsxElement(node) ? node.openingElement : ts.isJsxFragment(node) ? undefined : node
  const tag = start?.tagName
  const isLiteral = tag !== undefined && ts.isIdentifier(tag) && /^[a-z]/.test(tag.text) && rt.program.symbolOf(tag) === undefined
  const tagValues =
    tag === undefined
      ? one(s, empty)
      : isLiteral
        ? one(s, literal(tag.getText()))
        : ts.isJsxNamespacedName(tag)
          ? opaque(rt, s, tag, "Namespaced JSX element")
          : rt.evaluate(s, tag)
  return tagValues.flatMap(({ state, value: tagValue }) => {
    const props = (start?.attributes.properties ?? []).reduce<readonly Outcome<ReadonlyMap<string, Datum>>[]>(
      (states, item) =>
        states.flatMap((previous) => {
          if (ts.isJsxSpreadAttribute(item)) {
            return rt.evaluate(previous.state, item.expression).map((v) => {
              const spread = fields(v.state, v.value)
              if (spread === undefined) v.state.issues.push({ node: item, reason: "JSX props spread of unknown shape" })
              return { state: v.state, value: new Map([...previous.value, ...(spread ?? [])]) }
            })
          }
          const attribute = item.initializer
          const values =
            attribute === undefined
              ? one(previous.state, literal(true))
              : ts.isJsxExpression(attribute)
                ? attribute.expression === undefined
                  ? one(previous.state, empty)
                  : rt.evaluate(previous.state, attribute.expression)
                : rt.evaluate(previous.state, attribute)
          return values.map((v) => ({ state: v.state, value: new Map([...previous.value, [item.name.getText(), v.value]]) }))
        }),
      one(state, new Map<string, Datum>())
    )
    const children =
      ts.isJsxElement(node) || ts.isJsxFragment(node)
        ? node.children.flatMap((child): TS.Expression[] =>
            ts.isJsxText(child) ? [] : ts.isJsxExpression(child) ? (child.expression === undefined ? [] : [child.expression]) : [child]
          )
        : []
    return props.flatMap(({ state: propState, value }) =>
      sequence(rt, propState, children).map((child) => ({
        state: child.state,
        value: { kind: "jsx", node, tag: tagValue, props: value, children: child.value } satisfies Datum,
      }))
    )
  })
}

export const evaluateExpression = (rt: FlowRuntime, s: FlowState, raw: TS.Expression): readonly Outcome[] => {
  const { ts } = rt.program
  const e = unwrapExpr(ts, raw)
  if (ts.isIdentifier(e)) return identifier(rt, s, e)
  if (ts.isStringLiteralLike(e)) return one(s, literal(e.text))
  if (ts.isNumericLiteral(e)) return one(s, literal(Number(e.text)))
  if (ts.isBigIntLiteral(e)) return one(s, literal(BigInt(e.text.slice(0, -1))))
  if (e.kind === ts.SyntaxKind.TrueKeyword) return one(s, literal(true))
  if (e.kind === ts.SyntaxKind.FalseKeyword) return one(s, literal(false))
  if (e.kind === ts.SyntaxKind.NullKeyword) return one(s, literal(null))
  if (ts.isJsxElement(e) || ts.isJsxSelfClosingElement(e) || ts.isJsxFragment(e)) return jsx(rt, s, e)
  if (functionNode(ts, e)) return one(s, closure(rt, s, e))
  if (ts.isObjectLiteralExpression(e)) return object(rt, s, e)
  if (ts.isArrayLiteralExpression(e)) {
    const outcomes = e.elements.reduce<readonly Outcome<readonly { value: Datum; spread: boolean }[]>[]>(
      (before, item) =>
        before.flatMap(({ state, value: elements }) => {
          if (ts.isOmittedExpression(item)) {
            state.issues.push({ node: item, reason: "Sparse array literal" })
            return one(state, [...elements, { value: empty, spread: false }])
          }
          const spreads = ts.isSpreadElement(item)
          return rt.evaluate(state, spreads ? item.expression : item).map(({ state: next, value }) => {
            if (!spreads) return { state: next, value: [...elements, { value, spread: false }] }
            const prior = value.kind === "object" ? next.heap.get(value.id) : undefined
            if (prior?.array === true) {
              const spread = [...prior.fields].filter(([key]) => key !== "length").map(([, v]) => ({ value: v, spread: false }))
              return { state: next, value: [...elements, ...spread] }
            }
            if (value.kind === "list") return { state: next, value: [...elements, ...value.items] }
            if (rt.hooks.symbolicList?.(value) !== true) next.issues.push({ node: item, reason: "Array spread of unknown iterable" })
            return { state: next, value: [...elements, { value, spread: true }] }
          })
        }),
      one(s, [])
    )
    return outcomes.map(({ state, value }) => ({
      state,
      value: value.some((item) => item.spread)
        ? { kind: "list", items: value }
        : rt.alloc(state, true, [...value.map((item, i) => [String(i), item.value] as const), ["length", literal(value.length)]]),
    }))
  }
  if (ts.isCallExpression(e)) return call(rt, s, e)
  if (ts.isNewExpression(e)) return rt.evaluate(s, e.expression).flatMap((callee) => callWith(rt, callee.state, callee.value, e))
  if (ts.isAwaitExpression(e))
    return rt.evaluate(s, e.expression).flatMap((v) => {
      v.state.events.push({ kind: "await", node: e, values: [v.value] })
      return v.state.pendingThrow !== undefined ? [v] : (rt.hooks.await?.(v.value, v.state, e) ?? [v])
    })
  if (ts.isPropertyAccessExpression(e) || ts.isElementAccessExpression(e)) {
    return rt.evaluate(s, e.expression).flatMap(({ state, value }) =>
      opt(rt, state, value, e.questionDotToken !== undefined, (next) => {
        if (ts.isPropertyAccessExpression(e)) return one(next, readValue(rt, next, value, e.name.text, e))
        return rt
          .evaluate(next, e.argumentExpression)
          .flatMap((key) =>
            key.value.kind === "literal"
              ? one(key.state, readValue(rt, key.state, value, String(key.value.value), e))
              : opaque(rt, key.state, e, "Computed access uses an unknown key")
          )
      })
    )
  }
  if ((ts.isPrefixUnaryExpression(e) || ts.isPostfixUnaryExpression(e)) && (e.operator === ts.SyntaxKind.PlusPlusToken || e.operator === ts.SyntaxKind.MinusMinusToken)) {
    const assigned = unwrapExpr(ts, e.operand)
    if (!ts.isIdentifier(assigned)) return opaque(rt, s, e, "Unmodeled increment target")
    return rt.evaluate(s, assigned).flatMap((value) => {
      const slot = bindSlot(rt, value.state, assigned)
      if (slot === undefined || value.value.kind !== "literal" || typeof value.value.value !== "number") return opaque(rt, value.state, e, "Unmodeled symbolic increment")
      const updated = literal(value.value.value + (e.operator === ts.SyntaxKind.PlusPlusToken ? 1 : -1))
      value.state.locals.set(slot, updated)
      return one(value.state, ts.isPostfixUnaryExpression(e) ? value.value : updated)
    })
  }
  if (ts.isPrefixUnaryExpression(e)) {
    return rt.evaluate(s, e.operand).flatMap((out) => {
      if (e.operator === ts.SyntaxKind.ExclamationToken) return one(out.state, asCondition(negate(truth(rt, out.value))))
      if (out.value.kind === "literal" && typeof out.value.value === "number") {
        if (e.operator === ts.SyntaxKind.MinusToken) return one(out.state, literal(-out.value.value))
        if (e.operator === ts.SyntaxKind.PlusToken) return one(out.state, out.value)
      }
      return opaque(rt, out.state, e, "Unsupported unary operation")
    })
  }
  if (ts.isConditionalExpression(e)) {
    return rt.evaluate(s, e.condition).flatMap(({ state, value }) => {
      const test = truth(rt, value)
      const yes = choose(state, test),
        no = choose(state, negate(test))
      return [...(yes === undefined ? [] : rt.evaluate(yes, e.whenTrue)), ...(no === undefined ? [] : rt.evaluate(no, e.whenFalse))]
    })
  }
  if (ts.isBinaryExpression(e)) return binary(rt, s, e)
  if (ts.isTemplateExpression(e)) {
    return sequence(
      rt,
      s,
      e.templateSpans.map((span) => span.expression)
    ).flatMap(({ state, value }) => {
      if (value.some((v) => v.kind !== "literal")) return opaque(rt, state, e, "Template substitutions are not concrete")
      return one(
        state,
        literal(e.head.text + e.templateSpans.map((span, index) => String((value[index] as Extract<Datum, { kind: "literal" }>).value) + span.literal.text).join(""))
      )
    })
  }
  if (ts.isVoidExpression(e)) return rt.evaluate(s, e.expression).map(({ state }) => ({ state, value: empty }))
  return opaque(rt, s, e, `Unsupported expression ${ts.SyntaxKind[e.kind]}`)
}
