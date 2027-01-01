import type { CallExpression, Expression, FunctionLikeDeclaration, Node, SourceFile, Statement } from "typescript"
import { expressionProp, type EffectBindings } from "./bindings"
import type { CommandModel } from "./command-model"
import type { EffectUiDefinition } from "./ui-extract"

type Gate = NonNullable<CommandModel["guard"]>
interface StepResult {
  readonly busy: boolean
  readonly issue: number
}
interface GateContext {
  readonly bindings: EffectBindings
  readonly step: string
  readonly command: string
  readonly field: string
}

const asFunction = (bindings: EffectBindings, value: Expression | FunctionLikeDeclaration | undefined): FunctionLikeDeclaration | undefined =>
  value === undefined ? undefined : bindings.program.ts.isMethodDeclaration(value) ? value : bindings.functionOf(value as Expression)

const returnedExpression = (bindings: EffectBindings, fn: FunctionLikeDeclaration | undefined): Expression | undefined => {
  if (fn?.body === undefined) return undefined
  const { ts } = bindings.program
  if (!ts.isBlock(fn.body)) return fn.body
  const last = fn.body.statements.at(-1)
  return last !== undefined &&
    ts.isReturnStatement(last) &&
    fn.body.statements.slice(0, -1).every((s) => ts.isVariableStatement(s) && (s.declarationList.flags & ts.NodeFlags.Const) !== 0)
    ? last.expression
    : undefined
}

const booleanValue = (ctx: GateContext, expression: Expression, busy: boolean): boolean | undefined => {
  const { ts } = ctx.bindings.program
  const value = ctx.bindings.constValue(expression)
  if (value.kind === ts.SyntaxKind.TrueKeyword || value.kind === ts.SyntaxKind.FalseKeyword) return value.kind === ts.SyntaxKind.TrueKeyword
  if (ts.isPrefixUnaryExpression(value) && value.operator === ts.SyntaxKind.ExclamationToken) {
    const known = booleanValue(ctx, value.operand, busy)
    return known === undefined ? undefined : !known
  }
  if (
    ts.isPropertyAccessExpression(value) &&
    value.name.text === ctx.field &&
    ts.isPropertyAccessExpression(value.expression) &&
    value.expression.name.text === "model" &&
    ctx.bindings.identity(value.expression.expression) === ctx.step
  )
    return busy
  if (ts.isBinaryExpression(value)) {
    const a = booleanValue(ctx, value.left, busy)
    const b = booleanValue(ctx, value.right, busy)
    if (a === undefined || b === undefined) return undefined
    switch (value.operatorToken.kind) {
      case ts.SyntaxKind.AmpersandAmpersandToken:
        return a && b
      case ts.SyntaxKind.BarBarToken:
        return a || b
      case ts.SyntaxKind.EqualsEqualsEqualsToken:
        return a === b
      case ts.SyntaxKind.ExclamationEqualsEqualsToken:
        return a !== b
    }
  }
  return undefined
}

const issuedCommand = (bindings: EffectBindings, expression: Expression): string | undefined => {
  const { ts } = bindings.program
  const e = bindings.constValue(expression)
  if (!ts.isCallExpression(e) || !ts.isPropertyAccessExpression(e.expression)) return undefined
  const callee = e.expression
  if (callee.name.text === "make") return bindings.bindingIdentity(callee.expression)
  if (callee.name.text === "pipe" && e.arguments.every((op) => bindings.path(op) === "UI.Command.asNoop")) return issuedCommand(bindings, callee.expression)
  return undefined
}

const executeResult = (ctx: GateContext, expression: Expression, busy: boolean): StepResult | undefined => {
  const { ts } = ctx.bindings.program
  const value = ctx.bindings.constValue(expression)
  if (ctx.bindings.identity(value) === ctx.step) return { busy, issue: 0 }
  if (ts.isConditionalExpression(value)) {
    const take = booleanValue(ctx, value.condition, busy)
    return take === undefined ? undefined : executeResult(ctx, take ? value.whenTrue : value.whenFalse, busy)
  }
  if (ts.isPropertyAccessExpression(value) && value.name.text === "model" && ctx.bindings.identity(value.expression) === ctx.step) return { busy, issue: 0 }
  if (ts.isObjectLiteralExpression(value)) {
    const next = expressionProp(ctx.bindings, ctx.bindings.props(value), ctx.field)
    const result = next === undefined ? undefined : booleanValue(ctx, next, busy)
    return result === undefined ? undefined : { busy: result, issue: 0 }
  }
  if (!ts.isCallExpression(value) || !ts.isPropertyAccessExpression(value.expression)) return undefined
  const callee = value.expression
  const base = executeResult(ctx, callee.expression, busy)
  if (base === undefined) return undefined
  if (callee.name.text === "set" || callee.name.text === "evolve") {
    const props = ctx.bindings.props(value.arguments[0])
    if (props === undefined) return undefined
    const property = expressionProp(ctx.bindings, props, ctx.field)
    const next = property === undefined ? (callee.name.text === "evolve" ? base.busy : undefined) : booleanValue(ctx, property, busy)
    return next === undefined ? undefined : { ...base, busy: next }
  }
  if (callee.name.text === "run") {
    const commands = value.arguments.map((arg) => issuedCommand(ctx.bindings, arg))
    if (commands.some((symbol) => symbol === undefined)) return undefined
    return { ...base, issue: base.issue + commands.filter((symbol) => symbol === ctx.command).length }
  }
  return undefined
}

const executeStatements = (ctx: GateContext, stmts: readonly Statement[], busy: boolean): StepResult | undefined => {
  const { ts } = ctx.bindings.program
  const [statement, ...tail] = stmts
  if (statement === undefined) return undefined
  if (ts.isReturnStatement(statement)) return statement.expression === undefined ? undefined : executeResult(ctx, statement.expression, busy)
  if (ts.isBlock(statement)) return executeStatements(ctx, [...statement.statements, ...tail], busy)
  if (ts.isIfStatement(statement)) {
    const take = booleanValue(ctx, statement.expression, busy)
    if (take === undefined) return undefined
    const selected = take ? statement.thenStatement : statement.elseStatement
    return executeStatements(ctx, selected === undefined ? tail : [selected, ...tail], busy)
  }
  if (ts.isVariableStatement(statement) && (statement.declarationList.flags & ts.NodeFlags.Const) !== 0) {
    // Only inert aliases are accepted, since unmodeled eager calls can bypass the step.
    if (
      statement.declarationList.declarations.some(
        (d) => d.initializer !== undefined && !ts.isIdentifier(d.initializer) && !ts.isPropertyAccessExpression(d.initializer) && !ts.isLiteralExpression(d.initializer)
      )
    )
      return undefined
    return executeStatements(ctx, tail, busy)
  }
  return undefined
}

const executeHandler = (ctx: GateContext, fn: FunctionLikeDeclaration, busy: boolean): StepResult | undefined => {
  const { ts } = ctx.bindings.program
  return fn.body === undefined ? undefined : ts.isBlock(fn.body) ? executeStatements(ctx, fn.body.statements, busy) : executeResult(ctx, fn.body, busy)
}

const messageConstructor = (bindings: EffectBindings, expression: Expression): { readonly source: string; readonly tag: string } | undefined => {
  const { ts } = bindings.program
  const e = bindings.constValue(expression)
  if (!ts.isCallExpression(e) || !ts.isPropertyAccessExpression(e.expression)) return undefined
  const owner = bindings.constValue(e.expression.expression)
  if (!ts.isCallExpression(owner) || bindings.path(owner.expression) !== "UI.UiSchema.TaggedEnum") return undefined
  const tag = e.expression.name.text
  const fields = bindings.props(owner.arguments[0])
  return fields?.has(tag) === true ? { source: bindings.identity(e.expression.expression) ?? `${owner.getSourceFile().fileName}:${owner.pos}`, tag } : undefined
}

const completion = (bindings: EffectBindings, def: EffectUiDefinition): { readonly source: string; readonly tag: string } | undefined => {
  const body = returnedExpression(bindings, asFunction(bindings, def.implementation))
  if (body === undefined) return undefined
  const { ts } = bindings.program
  const expression = bindings.constValue(body)
  if (!ts.isCallExpression(expression)) return undefined
  const p = bindings.path(expression.expression)
  const message = p === "Effect.succeed" ? expression.arguments[0] : p === "Effect.as" ? expression.arguments[1] : undefined
  return message !== undefined ? messageConstructor(bindings, message) : undefined
}

const modelObject = (bindings: EffectBindings, fn: FunctionLikeDeclaration | undefined): Expression | undefined => {
  const value = returnedExpression(bindings, fn)
  if (value === undefined) return undefined
  const { ts } = bindings.program
  const e = bindings.constValue(value)
  if (!ts.isCallExpression(e)) return e
  if (
    !ts.isPropertyAccessExpression(e.expression) ||
    e.expression.name.text !== "set" ||
    fn?.parameters[0] === undefined ||
    bindings.identity(e.expression.expression) !== bindings.identity(fn.parameters[0].name)
  )
    return undefined
  return e.arguments[0]
}

const componentGate = (bindings: EffectBindings, def: EffectUiDefinition, call: CallExpression): Gate | undefined => {
  const { ts } = bindings.program
  const options = bindings.props(call.arguments[0])
  const update = asFunction(bindings, options?.get("update"))
  const init = modelObject(bindings, asFunction(bindings, options?.get("init")))
  const props = bindings.props(init)
  const stepParam = update?.parameters[0]?.name
  const messageParam = update?.parameters[1]?.name
  const step = stepParam === undefined ? undefined : bindings.identity(stepParam)
  const message = messageParam === undefined ? undefined : bindings.identity(messageParam)
  if (step === undefined || def.symbol === undefined || props === undefined) return undefined
  const reduced = returnedExpression(bindings, update)
  if (reduced === undefined) return undefined
  const e = bindings.constValue(reduced)
  let cases = new Map<string, FunctionLikeDeclaration>()
  let matchedSource: string | undefined
  if (ts.isCallExpression(e) && ts.isPropertyAccessExpression(e.expression) && e.expression.name.text === "match") {
    const enumObject = bindings.constValue(e.expression.expression)
    if (
      !ts.isCallExpression(enumObject) ||
      bindings.path(enumObject.expression) !== "UI.UiSchema.TaggedEnum" ||
      e.arguments[0] === undefined ||
      bindings.identity(e.arguments[0]) !== message
    )
      return undefined
    matchedSource = bindings.identity(e.expression.expression) ?? `${enumObject.getSourceFile().fileName}:${enumObject.pos}`
    const handlers = bindings.props(e.arguments[1])
    if (handlers === undefined) return undefined
    for (const [tag, handler] of handlers) {
      const fn = asFunction(bindings, handler)
      if (fn === undefined) return undefined
      cases.set(tag, fn)
    }
  } else {
    if (update === undefined) return undefined
    cases = new Map([["input", update]])
  }
  const done = completion(bindings, def)
  if (done !== undefined) {
    let createdOutsideCommand = false
    const inspect = (node: Node): void => {
      if (ts.isPropertyAccessExpression(node) && node.name.text === done.tag && bindings.identity(node.expression) === done.source) {
        createdOutsideCommand = true
      }
      ts.forEachChild(node, inspect)
    }
    // Completion-only messages cannot also be issued by the component's host, view, or reducer.
    inspect(call)
    if (createdOutsideCommand) return undefined
  }
  for (const [field] of props) {
    const ctx: GateContext = { bindings, field, command: def.symbol, step }
    const initialValue = expressionProp(bindings, props, field)
    const initial = initialValue === undefined ? undefined : booleanValue(ctx, initialValue, false)
    if (initial === undefined) continue
    let submit: Gate["onSubmit"] | undefined
    let onComplete: Gate["onComplete"] = { idle: { busy: false, issue: 0 }, busy: { busy: true, issue: 0 } }
    let valid = true
    for (const [tag, handler] of cases) {
      const idle = executeHandler(ctx, handler, false)
      const busy = executeHandler(ctx, handler, true)
      if (idle === undefined || busy === undefined) {
        valid = false
        break
      }
      if (done !== undefined && matchedSource === done.source && tag === done.tag) {
        onComplete = { idle, busy }
      } else if (idle.issue > 0 || busy.issue > 0) {
        if (submit !== undefined) {
          valid = false
          break
        }
        submit = { idle, busy }
      } else if (idle.busy || !busy.busy) {
        // Any external event must preserve the gate to prove the closed admission protocol.
        valid = false
        break
      }
    }
    if (valid && submit !== undefined) return { initial, onSubmit: submit, onComplete }
  }
  return undefined
}

export const extractCommandGate = (bindings: EffectBindings, file: SourceFile, def: EffectUiDefinition): Gate | undefined => {
  const { ts } = bindings.program
  const selected: Gate[] = []
  let installations = 0
  const visit = (node: Node): void => {
    if (ts.isCallExpression(node) && ts.isPropertyAccessExpression(node.expression) && node.expression.name.text === "make") {
      const receiver = bindings.constValue(node.expression.expression)
      if (ts.isCallExpression(receiver) && bindings.path(receiver.expression) === "UI.Component.define") {
        let issuesTarget = false
        const look = (child: Node): void => {
          if (ts.isCallExpression(child) && issuedCommand(bindings, child) === def.symbol) issuesTarget = true
          ts.forEachChild(child, look)
        }
        if (def.symbol !== undefined) look(node)
        if (issuesTarget) {
          installations += 1
          const gate = componentGate(bindings, def, node)
          if (gate !== undefined) selected.push(gate)
        }
      }
    }
    ts.forEachChild(node, visit)
  }
  visit(file)
  return installations === 1 && selected.length === 1 ? selected[0] : undefined
}
