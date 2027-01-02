// Expression semantics for Expo extraction. Branches carry independent heaps
// so a property write through an alias changes subsequent reads on that path only.
import { flatMapAsync, reduceAsync } from "../../lang/ts/async"
import type * as TS from "../../lang/ts"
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

const identifier = async (rt: FlowRuntime, s: FlowState, u: TS.Identifier): Promise<readonly Outcome[]> => {
  const { ts, checker, symbolOf } = rt.program
  const id = await bindSlot(rt, s, u)
  let stored = id === undefined ? undefined : s.locals.get(id)
  if (stored === undefined && ts.isShorthandPropertyAssignment(u.parent) && u.parent.name === u) {
    const sym = await checker.getShorthandAssignmentValueSymbol(u.parent)
    const decl = sym?.valueDeclaration
    const named = decl !== undefined && (ts.isVariableDeclaration(decl) || ts.isBindingElement(decl) || ts.isParameter(decl)) ? decl.name! : undefined
    if (named !== undefined && ts.isIdentifier(named) && named !== u) return await identifier(rt, s, named)
  }
  if (s.depth > 0 && (await canChangeBetweenInvocations(rt.program, u))) {
    return opaque(rt, s, u, `Module binding "${u.text}" can change between invocations`)
  }
  if (stored !== undefined) return one(s, stored)
  const api = await importBinding(rt.program, u)
  if (api !== undefined) return one(s, api)
  const symbol = await symbolOf(u)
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
    return (await rt.evaluate(s, decl.initializer)).map((outcome) => {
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

const opt = async (
  rt: FlowRuntime,
  state: FlowState,
  base: Datum,
  optional: boolean,
  present: (next: FlowState) => readonly Outcome[] | Promise<readonly Outcome[]>
): Promise<readonly Outcome[]> => {
  if (!optional) return await present(state)
  const cond = isNullish(rt, base)
  const nil = choose(state, cond)
  const some = choose(state, negate(cond))
  return [...(nil === undefined ? [] : one(nil, empty)), ...(some === undefined ? [] : await present(some))]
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

export const sequence = async (rt: FlowRuntime, s: FlowState, nodes: readonly TS.Expression[]): Promise<readonly Outcome<readonly Datum[]>[]> =>
  await reduceAsync<TS.Expression, readonly Outcome<readonly Datum[]>[]>(
    nodes,
    async (outcomes, node) =>
      await flatMapAsync(outcomes, async ({ state, value }) => (await rt.evaluate(state, node)).map((next) => ({ state: next.state, value: [...value, next.value] }))),
    one(s, [])
  )

const evaluateAssignment = async (rt: FlowRuntime, s: FlowState, expr: TS.BinaryExpression): Promise<readonly Outcome[]> => {
  const { ts } = rt.program
  const lhs = unwrapExpr(ts, expr.left)
  if (ts.isIdentifier(lhs)) {
    const id = await bindSlot(rt, s, lhs)
    if (id === undefined) return opaque(rt, s, lhs, "Unresolved assignment target")
    return (await rt.evaluate(s, expr.right)).map((v) => {
      v.state.locals.set(id, v.value)
      return v
    })
  }
  if (!ts.isPropertyAccessExpression(lhs) && !ts.isElementAccessExpression(lhs)) return opaque(rt, s, lhs, "Unsupported assignment target")
  return await flatMapAsync(await rt.evaluate(s, lhs.expression), async ({ state, value: base }) => {
    const keys = ts.isPropertyAccessExpression(lhs) ? one(state, literal(lhs.name.text)) : await rt.evaluate(state, lhs.argumentExpression)
    return await flatMapAsync(keys, async ({ state: atKey, value: key }) =>
      (await rt.evaluate(atKey, expr.right)).map((v) => {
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

const binary = async (rt: FlowRuntime, s: FlowState, e: TS.BinaryExpression): Promise<readonly Outcome[]> => {
  const op = e.operatorToken.getText()
  if (op === "=") return await evaluateAssignment(rt, s, e)
  return await flatMapAsync(await rt.evaluate(s, e.left), async ({ state, value: left }) => {
    if (op === "&&" || op === "||" || op === "??") {
      const reach = op === "??" ? isNullish(rt, left) : op === "&&" ? truth(rt, left) : negate(truth(rt, left))
      const next = choose(state, reach)
      const skip = choose(state, negate(reach))
      return [...(skip === undefined ? [] : one(skip, left)), ...(next === undefined ? [] : await rt.evaluate(next, e.right))]
    }
    return (await rt.evaluate(state, e.right)).flatMap(({ state: atRight, value: right }) => {
      if (op === ",") return one(atRight, right)
      if (["===", "!==", "==", "!=", "<", "<=", ">", ">="].includes(op)) return one(atRight, asCondition(compare(rt, op, left, right)))
      const computed = primitiveMath(op, left, right)
      return computed !== undefined ? one(atRight, computed) : opaque(rt, atRight, e, `Unsupported symbolic operator "${op}"`)
    })
  })
}

const object = async (rt: FlowRuntime, s: FlowState, e: TS.ObjectLiteralExpression): Promise<readonly Outcome[]> => {
  const { ts } = rt.program
  const entries = await reduceAsync(
    e.properties,
    async (states, prop) =>
      await flatMapAsync(states, async ({ state, value: fieldsSoFar }) => {
        if (ts.isSpreadAssignment(prop)) {
          return (await rt.evaluate(state, prop.expression)).map((v) => {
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
            ? await rt.evaluate(state, prop.name)
            : ts.isPropertyAssignment(prop)
              ? await rt.evaluate(state, prop.initializer)
              : opaque(rt, state, prop, "Unsupported object accessor")
        return values.map((v) => ({ state: v.state, value: new Map([...fieldsSoFar, [key, v.value]]) }))
      }),
    one(s, new Map<string, Datum>())
  )
  return entries.map((entry) => ({ state: entry.state, value: rt.alloc(entry.state, false, entry.value) }))
}

const call = async (rt: FlowRuntime, s: FlowState, node: TS.CallExpression): Promise<readonly Outcome[]> => {
  const ts = rt.program.ts
  const calleeExpr = unwrapExpr(ts, node.expression)
  if (ts.isPropertyAccessExpression(calleeExpr) && calleeExpr.questionDotToken !== undefined) {
    return await flatMapAsync(
      await rt.evaluate(s, calleeExpr.expression),
      async ({ state, value }) => await opt(rt, state, value, true, async (next) => await callWith(rt, next, readValue(rt, next, value, calleeExpr.name.text, calleeExpr), node))
    )
  }
  return await flatMapAsync(await rt.evaluate(s, calleeExpr), async (callee) => await callWith(rt, callee.state, callee.value, node))
}

const callWith = async (rt: FlowRuntime, s: FlowState, callee: Datum, node: TS.CallExpression | TS.NewExpression): Promise<readonly Outcome[]> =>
  await opt(
    rt,
    s,
    callee,
    rt.program.ts.isCallExpression(node) && node.questionDotToken !== undefined,
    async (next) =>
      await flatMapAsync(await sequence(rt, next, node.arguments ?? []), async ({ state, value: args }) => {
        if (callee.kind === "function") return await rt.invoke(state, callee, args)
        if (callee.kind === "api") {
          if (callee.module === "host" && callee.names.length === 1 && callee.names[0] === "Boolean") {
            return one(state, asCondition(truth(rt, args[0] ?? empty)))
          }
          if (callee.module === "host" && callee.names.length === 1 && callee.names[0] === "String" && args[0]?.kind === "literal") {
            return one(state, literal(String(args[0].value)))
          }
          const outcome = await rt.hooks.call?.(callee, args, state, node)
          if (outcome !== undefined) return outcome
        }
        if (rt.program.ts.isCallExpression(node) && rt.hooks.allowOpaqueCall?.(node, args, callee) === true) return one(state, rt.input(node, node.getText()))
        return opaque(rt, state, node, `Call to ${describe(callee)} has no effect model`)
      })
  )

const taggedTemplate = async (rt: FlowRuntime, s: FlowState, node: TS.TaggedTemplateExpression): Promise<readonly Outcome[]> => {
  const { ts } = rt.program
  const template = node.template
  const cooked: string[] = ts.isNoSubstitutionTemplateLiteral(template) ? [template.text] : [template.head.text, ...template.templateSpans.map((span) => span.literal.text)]
  const exprs: readonly TS.Expression[] = ts.isNoSubstitutionTemplateLiteral(template) ? [] : template.templateSpans.map((span) => span.expression)
  return await flatMapAsync(
    await rt.evaluate(s, node.tag),
    async (tag) =>
      await flatMapAsync(await sequence(rt, tag.state, exprs), async ({ state, value: values }) => {
        const strings = rt.alloc(
          state,
          true,
          cooked.map((part, index) => [String(index), literal(part)])
        )
        const args: readonly Datum[] = [strings, ...values]
        if (tag.value.kind === "function") return await rt.invoke(state, tag.value, args)
        if (tag.value.kind === "api") {
          const outcome = await rt.hooks.call?.(tag.value, args, state, node)
          if (outcome !== undefined) return outcome
        }
        return opaque(rt, state, node, `Call to ${describe(tag.value)} has no effect model`)
      })
  )
}

const jsx = async (rt: FlowRuntime, s: FlowState, node: JsxNode): Promise<readonly Outcome[]> => {
  const { ts } = rt.program
  const start = ts.isJsxElement(node) ? node.openingElement : ts.isJsxFragment(node) ? undefined : node
  const tag = start?.tagName
  const isLiteral = tag !== undefined && ts.isIdentifier(tag) && /^[a-z]/.test(tag.text) && (await rt.program.symbolOf(tag)) === undefined
  const tagValues =
    tag === undefined
      ? one(s, empty)
      : isLiteral
        ? one(s, literal(tag.getText()))
        : ts.isJsxNamespacedName(tag)
          ? opaque(rt, s, tag, "Namespaced JSX element")
          : await rt.evaluate(s, tag)
  return await flatMapAsync(tagValues, async ({ state, value: tagValue }) => {
    const props = await reduceAsync(
      start?.attributes.properties ?? [],
      async (states, item) =>
        await flatMapAsync(states, async (previous) => {
          if (ts.isJsxSpreadAttribute(item)) {
            return (await rt.evaluate(previous.state, item.expression)).map((v) => {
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
                  : await rt.evaluate(previous.state, attribute.expression)
                : await rt.evaluate(previous.state, attribute)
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
    return await flatMapAsync(props, async ({ state: propState, value }) =>
      (await sequence(rt, propState, children)).map((child) => ({
        state: child.state,
        value: { kind: "jsx", node, tag: tagValue, props: value, children: child.value } satisfies Datum,
      }))
    )
  })
}

export const evaluateExpression = async (rt: FlowRuntime, s: FlowState, raw: TS.Expression): Promise<readonly Outcome[]> => {
  const { ts } = rt.program
  const e = unwrapExpr(ts, raw)
  if (ts.isIdentifier(e)) return await identifier(rt, s, e)
  if (ts.isStringLiteralLike(e)) return one(s, literal(e.text))
  if (ts.isNumericLiteral(e)) return one(s, literal(Number(e.text)))
  if (ts.isBigIntLiteral(e)) return one(s, literal(BigInt(e.text.slice(0, -1))))
  if (e.kind === ts.SyntaxKind.TrueKeyword) return one(s, literal(true))
  if (e.kind === ts.SyntaxKind.FalseKeyword) return one(s, literal(false))
  if (e.kind === ts.SyntaxKind.NullKeyword) return one(s, literal(null))
  if (ts.isJsxElement(e) || ts.isJsxSelfClosingElement(e) || ts.isJsxFragment(e)) return await jsx(rt, s, e)
  if (functionNode(ts, e)) return one(s, closure(rt, s, e))
  if (ts.isObjectLiteralExpression(e)) return await object(rt, s, e)
  if (ts.isArrayLiteralExpression(e)) {
    const outcomes = await reduceAsync<TS.Expression, readonly Outcome<readonly { readonly value: Datum; readonly spread: boolean }[]>[]>(
      e.elements,
      async (before, item) =>
        await flatMapAsync(before, async ({ state, value: elements }) => {
          if (ts.isOmittedExpression(item)) {
            state.issues.push({ node: item, reason: "Sparse array literal" })
            return one(state, [...elements, { value: empty, spread: false }])
          }
          const spreads = ts.isSpreadElement(item)
          return (await rt.evaluate(state, spreads ? item.expression : item)).map(({ state: next, value }) => {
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
  if (ts.isCallExpression(e)) return await call(rt, s, e)
  if (ts.isNewExpression(e)) return await flatMapAsync(await rt.evaluate(s, e.expression), async (callee) => await callWith(rt, callee.state, callee.value, e))
  if (ts.isAwaitExpression(e))
    return (await rt.evaluate(s, e.expression)).flatMap((v) => {
      v.state.events.push({ kind: "await", node: e, values: [v.value] })
      return v.state.pendingThrow !== undefined ? [v] : (rt.hooks.await?.(v.value, v.state, e) ?? [v])
    })
  if (ts.isPropertyAccessExpression(e) || ts.isElementAccessExpression(e)) {
    return await flatMapAsync(
      await rt.evaluate(s, e.expression),
      async ({ state, value }) =>
        await opt(rt, state, value, e.questionDotToken !== undefined, async (next) => {
          if (ts.isPropertyAccessExpression(e)) return one(next, readValue(rt, next, value, e.name.text, e))
          return (await rt.evaluate(next, e.argumentExpression)).flatMap((key) =>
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
    return await flatMapAsync(await rt.evaluate(s, assigned), async (value) => {
      const slot = await bindSlot(rt, value.state, assigned)
      if (slot === undefined || value.value.kind !== "literal" || typeof value.value.value !== "number") return opaque(rt, value.state, e, "Unmodeled symbolic increment")
      const updated = literal(value.value.value + (e.operator === ts.SyntaxKind.PlusPlusToken ? 1 : -1))
      value.state.locals.set(slot, updated)
      return one(value.state, ts.isPostfixUnaryExpression(e) ? value.value : updated)
    })
  }
  if (ts.isPrefixUnaryExpression(e)) {
    return (await rt.evaluate(s, e.operand)).flatMap((out) => {
      if (e.operator === ts.SyntaxKind.ExclamationToken) return one(out.state, asCondition(negate(truth(rt, out.value))))
      if (out.value.kind === "literal" && typeof out.value.value === "number") {
        if (e.operator === ts.SyntaxKind.MinusToken) return one(out.state, literal(-out.value.value))
        if (e.operator === ts.SyntaxKind.PlusToken) return one(out.state, out.value)
      }
      return opaque(rt, out.state, e, "Unsupported unary operation")
    })
  }
  if (ts.isConditionalExpression(e)) {
    return await flatMapAsync(await rt.evaluate(s, e.condition), async ({ state, value }) => {
      const test = truth(rt, value)
      const yes = choose(state, test),
        no = choose(state, negate(test))
      return [...(yes === undefined ? [] : await rt.evaluate(yes, e.whenTrue)), ...(no === undefined ? [] : await rt.evaluate(no, e.whenFalse))]
    })
  }
  if (ts.isBinaryExpression(e)) return await binary(rt, s, e)
  if (ts.isTemplateExpression(e)) {
    return (
      await sequence(
        rt,
        s,
        e.templateSpans.map((span) => span.expression)
      )
    ).flatMap(({ state, value }) => {
      if (value.some((v) => v.kind !== "literal")) return opaque(rt, state, e, "Template substitutions are not concrete")
      return one(
        state,
        literal(e.head.text + e.templateSpans.map((span, index) => String((value[index] as Extract<Datum, { kind: "literal" }>).value) + span.literal.text).join(""))
      )
    })
  }
  if (ts.isTaggedTemplateExpression(e)) return await taggedTemplate(rt, s, e)
  if (ts.isVoidExpression(e)) return (await rt.evaluate(s, e.expression)).map(({ state }) => ({ state, value: empty }))
  return opaque(rt, s, e, `Unsupported expression ${ts.SyntaxKind[e.kind]}`)
}
