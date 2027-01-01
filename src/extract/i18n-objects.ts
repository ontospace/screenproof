import type * as ts from "../lang/ts"
import { unwrapExpr } from "../verify/ast-utils"
import { prop } from "./i18n-adapters"
import { allocateBinding, bindingCell, nearestFunction, readIdentifier, resolveIdentifier } from "./i18n-binding"
import { evaluate, flat, step } from "./i18n-expressions"
import { allocate, arrayOf, cap, hasKind, listOf, markOpen, opaque, scalar, type Context, type State, type Step, type Value } from "./i18n-model"
import { integerIndex, propertyKey } from "./i18n-values"

export const nameOf = async (ctx: Context, state: State, name: ts.PropertyName): Promise<Step[]> => {
  const { ts: api } = ctx.execution.program
  if (api.isIdentifier(name) || api.isStringLiteralLike(name) || api.isNumericLiteral(name)) return step(state, name.text)
  if (api.isComputedPropertyName(name)) return await evaluate(ctx, state, name.expression)
  return step(state, opaque("private property"))
}

export const objectLiteral = async (ctx: Context, state: State, node: ts.ObjectLiteralExpression): Promise<Step[]> => {
  const { ts: api } = ctx.execution.program
  const result = allocate(ctx, state, new Map())
  let states = step(state, result)
  for (const element of node.properties) {
    states = await flat(ctx, element, states, async (row) => {
      if (api.isSpreadAssignment(element)) {
        return await flat(ctx, element, await evaluate(ctx, row.state, element.expression), async (spread) => {
          const old = spread.state.heap.get(result.id)!
          const data = hasKind(spread.value, "ref") ? spread.state.heap.get(spread.value.id) : undefined
          const fields = new Map(old.fields)
          if (data) {
            if (data.open) {
              for (const [key, value] of fields) fields.set(key, opaque(data.open, hasKind(value, "translator") || hasKind(value, "adapter")))
            }
            for (const [key, value] of data.fields) fields.set(key, value)
            spread.state.heap.set(result.id, { fields, ...(old.open || data.open ? { open: old.open ?? data.open } : {}) })
          } else if (typeof spread.value === "string") {
            for (let i = 0; i < spread.value.length; i++) fields.set(String(i), spread.value[i])
            spread.state.heap.set(result.id, { ...old, fields })
          } else if (!scalar(spread.value)) {
            const reason = "object spread may supply unknown properties"
            for (const [key, value] of fields) fields.set(key, opaque(reason, hasKind(value, "translator") || hasKind(value, "adapter")))
            spread.state.heap.set(result.id, { fields, open: reason })
          }
          return step(spread.state, result)
        })
      }
      if (!element.name) return step(row.state, result)
      return await flat(ctx, element, await nameOf(ctx, row.state, element.name), async (name) => {
        const key = propertyKey(name.state, name.value)
        if (api.isGetAccessorDeclaration(element) || api.isSetAccessorDeclaration(element) || key === undefined) {
          const previous = name.state.heap.get(result.id)!
          const reason = "object has an unmodeled computed key or accessor"
          const fields = new Map([...previous.fields].map(([id, value]) => [id, opaque(reason, hasKind(value, "translator"))]))
          name.state.heap.set(result.id, { fields, open: reason })
          return step(name.state, result)
        }
        if (api.isMethodDeclaration(element)) {
          writeProperty(ctx, name.state, element, result, key, { kind: "closure", declaration: element, env: ctx.env }, true)
          return step(name.state, result)
        }
        if (api.isShorthandPropertyAssignment(element)) {
          writeProperty(ctx, name.state, element, result, key, await readIdentifier(ctx, name.state, element.name), true)
          return step(name.state, result)
        }
        if (!api.isPropertyAssignment(element)) return step(name.state, result)
        return await flat(ctx, element, await evaluate(ctx, name.state, element.initializer), async (value) => {
          if (key === "__proto__" && !api.isComputedPropertyName(element.name) && (hasKind(value.value, "ref") || value.value === null)) {
            const previous = value.state.heap.get(result.id)!
            value.state.heap.set(result.id, { ...previous, open: "object literal changes its prototype" })
          } else writeProperty(ctx, value.state, element, result, key, value.value, true)
          return step(value.state, result)
        })
      })
    })
  }
  return states
}

export interface Target extends Step {
  readonly receiver?: Value
  readonly key?: string
  readonly cell?: number
}

export const propertyTarget = async (ctx: Context, state: State, node: ts.PropertyAccessExpression | ts.ElementAccessExpression): Promise<Target[]> => {
  const { ts: api } = ctx.execution.program
  const targets: Target[] = []
  for (const receiver of await evaluate(ctx, state, node.expression)) {
    if (receiver.short && api.isOptionalChain(node)) {
      targets.push(receiver)
      continue
    }
    if (receiver.thrown) {
      targets.push(receiver)
      continue
    }
    if (receiver.value === undefined || receiver.value === null) {
      targets.push(
        node.questionDotToken
          ? { state: receiver.state, value: undefined, short: true }
          : { state: receiver.state, value: opaque("property access on null or undefined"), thrown: true }
      )
      continue
    }
    const keys = api.isPropertyAccessExpression(node) ? step(receiver.state, node.name.text) : await evaluate(ctx, receiver.state, node.argumentExpression)
    for (const key of keys) {
      if (key.thrown) {
        targets.push(key)
        continue
      }
      const name = propertyKey(key.state, key.value)
      targets.push({
        state: key.state,
        value:
          name === undefined
            ? opaque("computed property name is outside the finite string language", hasKind(receiver.value, "adapter"))
            : await prop(ctx, key.state, receiver.value, name),
        ...(name === undefined ? {} : { key: name }),
        receiver: receiver.value,
      })
    }
  }
  return cap(ctx, node, targets)
}

export const targetOf = async (ctx: Context, state: State, raw: ts.Expression): Promise<Target[]> => {
  const { ts: api } = ctx.execution.program
  const node = unwrapExpr(api, raw)
  if (api.isParenthesizedExpression(raw) && api.isOptionalChain(node)) return await evaluate(ctx, state, raw)
  if (api.isPropertyAccessExpression(node) || api.isElementAccessExpression(node)) return await propertyTarget(ctx, state, node)
  if (api.isIdentifier(node)) {
    const sym = await resolveIdentifier(ctx, node)
    const cell = sym ? bindingCell(ctx, sym) : undefined
    return [{ state, value: await readIdentifier(ctx, state, node), ...(cell === undefined ? {} : { cell }) }]
  }
  return await evaluate(ctx, state, node)
}

const writeProperty = (ctx: Context, state: State, node: ts.Node, receiver: Value, key: string | undefined, value: Value, define = false): void => {
  if (hasKind(receiver, "ref")) {
    const data = state.heap.get(receiver.id)
    if (!data) return
    if (key === undefined) {
      const open = "a computed assignment may replace the property"
      const fields = new Map([...data.fields].map(([name, old]) => [name, opaque(open, hasKind(old, "translator") || hasKind(old, "adapter"))]))
      state.heap.set(receiver.id, { ...data, fields, open })
      return
    }
    if (key === "__proto__" && !define && !data.fields.has(key) && (hasKind(value, "ref") || value === null)) {
      state.heap.set(receiver.id, { ...data, open: "assignment changes the prototype of an object" })
      return
    }
    const index = integerIndex(key)
    const fields = new Map(data.fields)
    if (key === "length" && data.length !== undefined) {
      const length = scalar(value) ? Number(value) : Number.NaN
      if (!Number.isInteger(length) || length < 0 || length > 4096) {
        state.heap.set(receiver.id, { fields: new Map(), open: "array length assignment outside the modeled range" })
        return
      }
      for (const name of fields.keys()) {
        const existingIndex = integerIndex(name)
        if (existingIndex !== undefined && existingIndex >= length) fields.delete(name)
      }
      state.heap.set(receiver.id, { ...data, fields, length })
      return
    }
    fields.set(key, value)
    state.heap.set(receiver.id, { ...data, fields, ...(data.length !== undefined && index !== undefined ? { length: Math.max(data.length, index + 1) } : {}) })
  } else if (hasKind(receiver, "adapter")) {
    markOpen(ctx, node, "Assignment changes a translation package or native method binding.")
    state.configurations.set(receiver.instance ?? 0, opaque("modified translation API"))
  } else if (scalar(receiver) || hasKind(receiver, "module")) {
    markOpen(ctx, node, "Property assignment requires an unmodeled receiver.")
  }
}

export const write = (ctx: Context, row: Target, node: ts.Node, value: Value): boolean => {
  if (hasKind(row.receiver, "ref") && row.state.heap.get(row.receiver.id)?.frozen) return false
  if (row.cell !== undefined) row.state.cells.set(row.cell, value)
  else if ("receiver" in row) writeProperty(ctx, row.state, node, row.receiver, row.key, value)
  else markOpen(ctx, node, "Assignment has no resolved runtime binding.")
  return true
}

export const assignmentPattern = async (ctx: Context, state: State, lhs: ts.Expression, value: Value): Promise<Step[]> => {
  const { ts: api } = ctx.execution.program
  const target = unwrapExpr(api, lhs)
  let rows = step(state, value)
  if ((api.isArrayLiteralExpression(target) || api.isObjectLiteralExpression(target)) && (value === null || value === undefined)) {
    return [{ state, value: opaque("destructuring a nullish value throws"), thrown: true }]
  }
  if (api.isArrayLiteralExpression(target)) {
    for (const [index, element] of target.elements.entries()) {
      if (api.isOmittedExpression(element)) continue
      rows = await flat(ctx, element, rows, async (row) =>
        (await assignmentPattern(ctx, row.state, element, await prop(ctx, row.state, value, String(index)))).map((result) => ({ ...result, value }))
      )
    }
    return rows
  }
  if (api.isObjectLiteralExpression(target)) {
    for (const element of target.properties) {
      if (!element.name || api.isSpreadAssignment(element)) {
        markOpen(ctx, element, "Rest destructuring assignment is outside modeled bindings.")
        continue
      }
      const expr = api.isShorthandPropertyAssignment(element) ? element.name : api.isPropertyAssignment(element) ? element.initializer : undefined
      if (!expr) continue
      rows = await flat(
        ctx,
        element,
        rows,
        async (row) =>
          await flat(ctx, element, await nameOf(ctx, row.state, element.name!), async (name) => {
            const key = propertyKey(name.state, name.value)
            const field = key === undefined ? opaque("unresolved destructuring key") : await prop(ctx, name.state, value, key)
            return (await assignmentPattern(ctx, name.state, expr, field)).map((result) => ({ ...result, value }))
          })
      )
    }
    return rows
  }
  return (await targetOf(ctx, state, target)).map((row) => {
    if (row.thrown) return row
    return write(ctx, row, lhs, value) ? { ...row, value } : { state: row.state, value: opaque("assignment to frozen object throws"), thrown: true }
  })
}

export const bindPattern = async (ctx: Context, state: State, pattern: ts.BindingName, value: Value, isVar = false): Promise<Step[]> => {
  const { ts: api } = ctx.execution.program
  if (api.isIdentifier(pattern)) {
    const symbol = await resolveIdentifier(ctx, pattern)
    if (symbol) state.cells.set(allocateBinding(ctx, symbol, isVar ? nearestFunction(ctx.env) : ctx.env), value)
    return step(state, value)
  }
  if (value === null || value === undefined) return [{ state, value: opaque("destructuring a nullish value throws"), thrown: true }]
  let rows = step(state, value)
  for (const [index, element] of pattern.elements.entries()) {
    if (api.isOmittedExpression(element)) continue
    rows = await flat(ctx, element, rows, async (row) => {
      const array = api.isArrayBindingPattern(pattern)
      if (element.dotDotDotToken) {
        const data = hasKind(value, "ref") ? row.state.heap.get(value.id) : undefined
        const values = array ? listOf(row.state, value) : undefined
        const named = new Set(
          pattern.elements.flatMap((other) =>
            api.isBindingElement(other) && !other.dotDotDotToken && !api.isComputedPropertyName(other.propertyName ?? other.name!)
              ? [(other.propertyName ?? other.name!).getText().replace(/^['"]|['"]$/g, "")]
              : []
          )
        )
        const rest = values
          ? arrayOf(ctx, row.state, values.slice(index))
          : !array && data
            ? allocate(ctx, row.state, new Map([...data.fields].filter(([key]) => !named.has(key))), undefined, data.open)
            : opaque("unbounded rest binding")
        return (await bindPattern(ctx, row.state, element.name!, rest, isVar)).map((bound) => ({ ...bound, value }))
      }
      const names = array
        ? step(row.state, String(index))
        : element.propertyName
          ? await nameOf(ctx, row.state, element.propertyName)
          : api.isIdentifier(element.name!)
            ? step(row.state, element.name!.text)
            : step(row.state, opaque("destructuring property name"))
      return await flat(ctx, element, names, async (name) => {
        const key = propertyKey(name.state, name.value)
        const extracted = key === undefined ? opaque("unresolved destructuring key") : await prop(ctx, name.state, value, key)
        const fields = extracted === undefined && element.initializer ? await evaluate(ctx, name.state, element.initializer) : step(name.state, extracted)
        return (await flat(ctx, element, fields, async (field) => await bindPattern(ctx, field.state, element.name!, field.value, isVar))).map((bound) => ({ ...bound, value }))
      })
    })
  }
  return rows
}
