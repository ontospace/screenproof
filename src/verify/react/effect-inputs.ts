// Input generation only. A candidate is never evidence: the evaluator
// must execute the original module from mount through every update.
import { forEachChildAsync } from "../../lang/ts/async"
import type { BindingElement, Expression, FunctionLikeDeclaration, Node, ParameterDeclaration } from "../../lang/ts"
import { unwrapExpr } from "../ast-utils"
import { importInfo, inputType, isHookName, REACT_FAMILY } from "./bindings"
import type { Atom, Runtime } from "./model"

export interface Shape {
  readonly fields: Map<string, Shape>
  readonly choices: Set<string>
  readonly label: string
  type?: Atom["type"]
  active?: boolean
  helper?: boolean
  domain?: ReadonlySet<string>
  tuple?: boolean
  spread?: boolean
  result?: Shape
  request?: boolean
  instantiate?: boolean
  projected?: boolean
  prop?: boolean
  prefix?: string
  list?: boolean
  item?: Shape
}
export interface Registration {
  readonly capture: Shape
  readonly receiver: Shape
  readonly argument: Shape
  readonly property: string
}
export interface RequestSpace {
  readonly props: Shape
  readonly imports: Map<string, { readonly from: string; readonly name: string; readonly cell: Shape }>
  readonly tests: Set<Shape>
  readonly registrations: Registration[]
  readonly events: { readonly prop: string; readonly element: string; readonly input?: Shape }[]
}

const cell = (label: string): Shape => ({ fields: new Map(), choices: new Set(), label })
const member = (base: Shape | undefined, name: string): Shape | undefined => {
  if (!base) return
  let shape = base.fields.get(name)
  if (!shape) {
    shape = cell(base.label + "." + name)
    if (base.prop) shape.prop = true
    if (base.helper) shape.helper = !isHookName(name)
    base.fields.set(name, shape)
  }
  return shape
}

// Discover object, tuple and call structure by following bound values.
// Resolved implementations always run through the ordinary interpreter.
export const externalInputs = async (rt: Runtime, responses = false): Promise<RequestSpace> => {
  const p = rt.program
  const { ts } = p
  const props = cell("props")
  if (responses) props.prop = true
  const space: RequestSpace = { props, imports: new Map(), tests: new Set(), registrations: [], events: [] }
  const entries = new Map<ParameterDeclaration, Shape>()
  const stateReads = new Map<BindingElement, Shape>()
  const setters = new Map<BindingElement, Shape>()
  const assignments: [Shape, Shape][] = []
  const first = rt.component.fn.parameters[0]
  if (first) entries.set(first, props)
  const seen = new Set<Node>()
  const nodes = new Map<Node, Shape | undefined>()
  const results = new Map<Node, Shape | undefined>()
  const literalKey = (n: Node | undefined) => (n && (ts.isIdentifier(n) || ts.isStringLiteralLike(n) || ts.isNumericLiteral(n)) ? n.text : undefined)
  const target = async (expr: Expression) => {
    const symbol = ts.isShorthandPropertyAssignment(expr.parent) ? await p.checker.getShorthandAssignmentValueSymbol(expr.parent) : await p.symbolOf(expr)
    return symbol?.valueDeclaration ?? symbol?.declarations?.[0]
  }
  const external = (d: Node) => {
    const spec = importInfo(rt, d)
    if (!spec || REACT_FAMILY.has(spec.from) || p.resolveSourceFile(d.getSourceFile().fileName, spec.from)) return
    const id = JSON.stringify([spec.from, spec.name])
    let entry = space.imports.get(id)
    if (!entry) {
      entry = { ...spec, cell: cell(spec.name === "*" ? spec.from : spec.name) }
      entry.cell.helper = !isHookName(spec.name)
      space.imports.set(id, entry)
    }
    return entry.cell
  }
  const binding = async (d: BindingElement): Promise<Shape | undefined> => {
    if (d.dotDotDotToken) return
    if (stateReads.has(d)) return stateReads.get(d)
    const owner = d.parent.parent
    const base = ts.isParameter(owner)
      ? entries.get(owner)
      : ts.isBindingElement(owner)
        ? await binding(owner)
        : ts.isVariableDeclaration(owner) && owner.initializer
          ? await source(owner.initializer)
          : undefined
    if (!base) return
    if (ts.isArrayBindingPattern(d.parent)) {
      base.tuple = true
      return member(base, String(d.parent.elements.indexOf(d)))
    }
    const name = literalKey(d.propertyName ?? d.name!)
    return name === undefined ? undefined : member(base, name)
  }
  const returned = async (fn: FunctionLikeDeclaration): Promise<Shape | undefined> => {
    if (!fn.body || results.has(fn)) return results.get(fn)
    results.set(fn, undefined)
    const body = fn.body
    const last = ts.isBlock(body) ? body.statements.at(-1) : undefined
    const expr = !ts.isBlock(body) ? body : last && ts.isReturnStatement(last) ? last.expression : undefined
    const out = expr ? await source(expr) : undefined
    results.set(fn, out)
    await visit(body)
    return out
  }
  const object = async (e: import("../../lang/ts").ObjectLiteralExpression) => {
    const out = cell("local")
    for (const prop of e.properties) {
      if (ts.isSpreadAssignment(prop)) {
        const s = await source(prop.expression)
        if (s) {
          s.spread = true
          for (const [k, v] of s.fields) out.fields.set(k, v)
        }
        continue
      }
      const name = literalKey(prop.name)
      if (name === undefined) continue
      const value = ts.isPropertyAssignment(prop) ? await source(prop.initializer) : ts.isShorthandPropertyAssignment(prop) ? await source(prop.name) : undefined
      if (value) out.fields.set(name, value)
    }
    return out
  }
  const derive = async (e: Expression): Promise<Shape | undefined> => {
    if (ts.isIdentifier(e)) {
      const d = await target(e)
      if (!d) return
      if (ts.isParameter(d)) return entries.get(d)
      if (ts.isBindingElement(d)) return await binding(d)
      if (ts.isVariableDeclaration(d) && d.initializer) return await source(d.initializer)
      return external(d)
    }
    if (responses && ts.isAwaitExpression(e)) {
      const result = await source(e.expression)
      if (result) result.request = true
      return result
    }
    if (responses && ts.isNewExpression(e)) {
      const ctor = await source(e.expression)
      if (!ctor) return
      ctor.instantiate = true
      for (const arg of e.arguments ?? []) await source(arg)
      return (ctor.result ??= cell(ctor.label + " instance"))
    }
    if (ts.isPropertyAccessExpression(e)) return member(await source(e.expression), e.name.text)
    if (ts.isElementAccessExpression(e)) {
      const k = e.argumentExpression
      if (ts.isNumericLiteral(k) || ts.isStringLiteralLike(k)) {
        const base = await source(e.expression)
        if (responses && base && ts.isNumericLiteral(k)) base.tuple = true
        return member(base, k.text)
      }
      return
    }
    if (ts.isConditionalExpression(e)) return (await source(e.whenTrue)) ?? (await source(e.whenFalse))
    if (ts.isBinaryExpression(e) && e.operatorToken.kind === ts.SyntaxKind.QuestionQuestionToken) return (await source(e.left)) ?? (await source(e.right))
    if (ts.isObjectLiteralExpression(e)) return await object(e)
    if (!ts.isCallExpression(e)) return
    const callee = unwrapExpr(ts, e.expression)
    if (ts.isIdentifier(callee)) {
      const d = await target(callee)
      if (d && ts.isFunctionDeclaration(d) && d.body) return await returned(d)
      if (d && ts.isVariableDeclaration(d) && d.initializer && (ts.isArrowFunction(d.initializer) || ts.isFunctionExpression(d.initializer))) return await returned(d.initializer)
    }
    if (ts.isPropertyAccessExpression(callee) && callee.name.text === "at") {
      const receiver = await source(callee.expression)
      if (receiver) {
        receiver.tuple = true
        return member(receiver, "0")
      }
    }
    if (responses && ts.isPropertyAccessExpression(callee)) {
      const receiver = await source(callee.expression)
      const method = callee.name.text
      if (receiver && method === "startsWith" && e.arguments[0] && ts.isStringLiteralLike(e.arguments[0])) receiver.prefix = e.arguments[0].text
      if (receiver && ["map", "filter", "forEach", "find", "some", "every"].includes(method)) receiver.list = true
    }
    const call = await source(callee)
    if (!call) return
    if (responses && !call.prop && e.arguments[0] && (await source(e.arguments[0]))?.prop) call.projected = true
    return (call.result ??= cell(call.label + "()"))
  }
  const source = async (expr: Expression): Promise<Shape | undefined> => {
    const e = unwrapExpr(ts, expr)
    if (nodes.has(e)) return nodes.get(e)
    nodes.set(e, undefined)
    const out = await derive(e)
    if (out && (!out.type || out.type === "unknown")) out.type = await inputType(rt, e)
    if (out && !out.domain) {
      const t = await p.checker.getTypeAtLocation(e)
      const options = t.isUnion() ? t.types : [t]
      if (responses && out.type === "unknown") {
        const flags = ts.TypeFlags
        const parts = options.filter((v) => !(v.flags & (flags.Null | flags.Undefined)))
        if (parts.length) {
          if (parts.every((v) => v.flags & flags.BooleanLike)) out.type = "boolean"
          if (parts.every((v) => v.flags & flags.NumberLike)) out.type = "number"
          if (parts.every((v) => v.flags & flags.StringLike)) out.type = "string"
        }
      }
      if (options.every((v) => v.isStringLiteral())) out.domain = new Set(options.map((v) => v.value))
    }
    nodes.set(e, out)
    return out
  }
  // The shape used to read a state cell constrains candidates supplied to
  // its setter. The evaluator, not this backwards flow, decides which
  // writes actually take effect and when the new value can be observed.
  const statePair = async (d: import("../../lang/ts").VariableDeclaration) => {
    const e = d.initializer
    if (!ts.isArrayBindingPattern(d.name) || !e || !ts.isCallExpression(e)) return
    const [read, write] = d.name.elements
    if (!read || !write || !ts.isBindingElement(read) || !ts.isBindingElement(write)) return
    const callee = e.expression
    const decl = await target(ts.isPropertyAccessExpression(callee) ? callee.expression : callee)
    const info = decl && importInfo(rt, decl)
    if (!info || !REACT_FAMILY.has(info.from) || (ts.isPropertyAccessExpression(callee) ? callee.name.text : info.name) !== "useState") return
    const slot = cell("state")
    if (responses && e.arguments[0]) {
      const initial = e.arguments[0]
      if (ts.isArrayLiteralExpression(initial)) slot.list = true
      if (ts.isStringLiteralLike(initial)) slot.type = "string"
      if (ts.isNumericLiteral(initial)) slot.type = "number"
      if (initial.kind === ts.SyntaxKind.TrueKeyword || initial.kind === ts.SyntaxKind.FalseKeyword) slot.type = "boolean"
    }
    stateReads.set(read, slot)
    setters.set(write, slot)
  }
  const register = async (expr: import("../../lang/ts").CallExpression) => {
    // A query client can deliver a registered callback when its returned
    // command runs. Keep the argument flow through an options builder.
    const d = ts.isIdentifier(expr.expression) ? await target(expr.expression) : undefined
    if (d && ts.isBindingElement(d)) {
      const read = setters.get(d)
      if (read && expr.arguments[0]) {
        const value = await source(expr.arguments[0])
        if (value) assignments.push([value, read])
      }
    }
    if (responses && ts.isPropertyAccessExpression(expr.expression) && ["map", "filter", "forEach", "find", "some", "every"].includes(expr.expression.name.text)) {
      const recv = await source(expr.expression.expression)
      const handler = expr.arguments[0]
      if (recv && handler && (ts.isArrowFunction(handler) || ts.isFunctionExpression(handler)) && handler.parameters[0]) {
        const item = (recv.item ??= cell(recv.label + " element"))
        entries.set(handler.parameters[0], item)
      }
    }
    if (responses && ts.isPropertyAccessExpression(expr.expression) && expr.expression.name.text === "then") {
      const recv = await source(expr.expression.expression)
      const handler = expr.arguments[0]
      if (recv) {
        recv.request = true
        if (handler && (ts.isArrowFunction(handler) || ts.isFunctionExpression(handler)) && handler.parameters[0]) entries.set(handler.parameters[0], recv)
      }
    }
    const bound = d && importInfo(rt, d)
    if (bound?.from !== "@tanstack/react-query" || bound.name !== "useMutation") return
    const service = await source(expr)
    const arg = expr.arguments[0]
    if (!service || !arg) return
    const options = ts.isCallExpression(arg) ? arg : expr
    const record = options.arguments[0]
    const capture = await source(options.expression)
    if (!record || !ts.isObjectLiteralExpression(record) || !capture) return
    for (const field of record.properties) {
      if (!ts.isPropertyAssignment(field)) continue
      const key = literalKey(field.name)
      if (key !== "onSuccess" && key !== "onError") continue
      const handler = field.initializer
      if (!ts.isArrowFunction(handler) && !ts.isFunctionExpression(handler)) continue
      const argument = cell(key + " response")
      if (handler.parameters[0]) entries.set(handler.parameters[0], argument)
      space.registrations.push({ capture, receiver: service, argument, property: key })
    }
  }
  const guard = async (expr: Expression, want: boolean) => {
    const e = unwrapExpr(ts, expr)
    if (ts.isPrefixUnaryExpression(e) && e.operator === ts.SyntaxKind.ExclamationToken) {
      await guard(e.operand, !want)
      return
    }
    if (ts.isBinaryExpression(e)) {
      if (e.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken || e.operatorToken.kind === ts.SyntaxKind.BarBarToken) {
        await guard(e.left, want)
        await guard(e.right, want)
      }
      return
    }
    const arg = await source(e)
    if (!arg) return
    space.tests.add(arg)
    if (want) arg.active = true
  }
  const visit = async (n: Node): Promise<void> => {
    if (seen.has(n) || ts.isTypeNode(n)) return
    seen.add(n)
    if (ts.isVariableDeclaration(n)) await statePair(n)
    if (ts.isCallExpression(n)) await register(n)
    if (ts.isExpression(n) && !ts.isJsxElement(n) && !ts.isJsxSelfClosingElement(n)) await source(n)
    if (ts.isSpreadAssignment(n)) {
      const shape = await source(n.expression)
      if (shape) shape.spread = true
    }
    if (ts.isBindingElement(n)) {
      const value = await binding(n)
      if (value && (!value.type || value.type === "unknown")) value.type = await inputType(rt, n.name!)
    }
    if (ts.isIfStatement(n)) {
      const ended = ts.isReturnStatement(n.thenStatement) || (ts.isBlock(n.thenStatement) && n.thenStatement.statements.some(ts.isReturnStatement))
      await guard(n.expression, !ended)
    }
    if (ts.isConditionalExpression(n)) await guard(n.condition, true)
    if (ts.isBinaryExpression(n)) {
      const op = n.operatorToken.kind
      if (op === ts.SyntaxKind.BarBarToken || op === ts.SyntaxKind.AmpersandAmpersandToken) {
        for (const side of [n.left, n.right]) {
          const value = await source(side)
          if (value) space.tests.add(value)
        }
      }
      if ([ts.SyntaxKind.GreaterThanToken, ts.SyntaxKind.GreaterThanEqualsToken, ts.SyntaxKind.LessThanToken, ts.SyntaxKind.LessThanEqualsToken].includes(op)) {
        for (const side of [n.left, n.right]) {
          const value = await source(side)
          if (value && (!value.type || value.type === "unknown")) value.type = "number"
        }
      }
      if (
        op === ts.SyntaxKind.EqualsEqualsEqualsToken ||
        op === ts.SyntaxKind.EqualsEqualsToken ||
        op === ts.SyntaxKind.ExclamationEqualsEqualsToken ||
        op === ts.SyntaxKind.ExclamationEqualsToken
      ) {
        if (ts.isStringLiteralLike(n.right)) (await source(n.left))?.choices.add(n.right.text)
        if (ts.isStringLiteralLike(n.left)) (await source(n.right))?.choices.add(n.left.text)
      }
    }
    if (ts.isJsxAttribute(n) && ts.isIdentifier(n.name) && ts.isIdentifier(n.parent.parent.tagName)) {
      const prop = n.name.text,
        element = n.parent.parent.tagName.text
      if (responses && (prop === "onInput" || prop === "onChange" || prop === "onChangeText")) {
        const fn = n.initializer && ts.isJsxExpression(n.initializer) ? n.initializer.expression : undefined
        const input = cell(prop)
        if (fn && (ts.isArrowFunction(fn) || ts.isFunctionExpression(fn)) && fn.parameters[0]) entries.set(fn.parameters[0], input)
        space.events.push({ prop, element, input })
      } else if (prop === "onClick" || prop === "onPress") space.events.push({ prop, element })
    }
    await forEachChildAsync(n, visit)
  }
  if (rt.component.fn.body) await visit(rt.component.fn.body)
  for (const [value, read] of assignments) {
    if (responses) {
      if (read.type && (!value.type || value.type === "unknown")) value.type = read.type
      if (read.item) value.item = read.item
      if (read.list) value.list = true
      if (read.prefix) value.prefix = read.prefix
    }
    for (const [key, shape] of read.fields) if (!value.fields.has(key)) value.fields.set(key, shape)
    for (const label of read.choices) value.choices.add(label)
  }
  return space
}
