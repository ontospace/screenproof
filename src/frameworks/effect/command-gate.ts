import { everyAsync, forEachChildAsync, mapAsync } from "../../lang/ts/async"
import type { CallExpression, Expression, FunctionLikeDeclaration, Node, SourceFile, Statement } from "../../lang/ts"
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

const asFunction = async (bindings: EffectBindings, value: Expression | FunctionLikeDeclaration | undefined): Promise<FunctionLikeDeclaration | undefined> =>
  value === undefined ? undefined : bindings.program.ts.isMethodDeclaration(value) ? value : await bindings.functionOf(value as Expression)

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

const booleanValue = async (ctx: GateContext, expression: Expression, busy: boolean): Promise<boolean | undefined> => {
  const { ts } = ctx.bindings.program
  const value = await ctx.bindings.constValue(expression)
  if (value.kind === ts.SyntaxKind.TrueKeyword || value.kind === ts.SyntaxKind.FalseKeyword) return value.kind === ts.SyntaxKind.TrueKeyword
  if (ts.isPrefixUnaryExpression(value) && value.operator === ts.SyntaxKind.ExclamationToken) {
    const known = await booleanValue(ctx, value.operand, busy)
    return known === undefined ? undefined : !known
  }
  if (
    ts.isPropertyAccessExpression(value) &&
    value.name.text === ctx.field &&
    ts.isPropertyAccessExpression(value.expression) &&
    value.expression.name.text === "model" &&
    (await ctx.bindings.identity(value.expression.expression)) === ctx.step
  )
    return busy
  if (ts.isBinaryExpression(value)) {
    const a = await booleanValue(ctx, value.left, busy)
    const b = await booleanValue(ctx, value.right, busy)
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

const issuedCommand = async (bindings: EffectBindings, expression: Expression): Promise<string | undefined> => {
  const { ts } = bindings.program
  const e = await bindings.constValue(expression)
  if (!ts.isCallExpression(e) || !ts.isPropertyAccessExpression(e.expression)) return undefined
  const callee = e.expression
  if (callee.name.text === "make") return await bindings.bindingIdentity(callee.expression)
  if (callee.name.text === "pipe" && (await everyAsync(e.arguments, async (op) => (await bindings.path(op)) === "UI.Command.asNoop")))
    return await issuedCommand(bindings, callee.expression)
  return undefined
}

const executeResult = async (ctx: GateContext, expression: Expression, busy: boolean): Promise<StepResult | undefined> => {
  const { ts } = ctx.bindings.program
  const value = await ctx.bindings.constValue(expression)
  if ((await ctx.bindings.identity(value)) === ctx.step) return { busy, issue: 0 }
  if (ts.isConditionalExpression(value)) {
    const take = await booleanValue(ctx, value.condition, busy)
    return take === undefined ? undefined : await executeResult(ctx, take ? value.whenTrue : value.whenFalse, busy)
  }
  if (ts.isPropertyAccessExpression(value) && value.name.text === "model" && (await ctx.bindings.identity(value.expression)) === ctx.step) return { busy, issue: 0 }
  if (ts.isObjectLiteralExpression(value)) {
    const next = expressionProp(ctx.bindings, await ctx.bindings.props(value), ctx.field)
    const result = next === undefined ? undefined : await booleanValue(ctx, next, busy)
    return result === undefined ? undefined : { busy: result, issue: 0 }
  }
  if (!ts.isCallExpression(value) || !ts.isPropertyAccessExpression(value.expression)) return undefined
  const callee = value.expression
  const base = await executeResult(ctx, callee.expression, busy)
  if (base === undefined) return undefined
  if (callee.name.text === "set" || callee.name.text === "evolve") {
    const props = await ctx.bindings.props(value.arguments[0])
    if (props === undefined) return undefined
    const property = expressionProp(ctx.bindings, props, ctx.field)
    const next = property === undefined ? (callee.name.text === "evolve" ? base.busy : undefined) : await booleanValue(ctx, property, busy)
    return next === undefined ? undefined : { ...base, busy: next }
  }
  if (callee.name.text === "run") {
    const commands = await mapAsync(value.arguments, async (arg) => await issuedCommand(ctx.bindings, arg))
    if (commands.some((symbol) => symbol === undefined)) return undefined
    return { ...base, issue: base.issue + commands.filter((symbol) => symbol === ctx.command).length }
  }
  return undefined
}

const executeStatements = async (ctx: GateContext, stmts: readonly Statement[], busy: boolean): Promise<StepResult | undefined> => {
  const { ts } = ctx.bindings.program
  const [statement, ...tail] = stmts
  if (statement === undefined) return undefined
  if (ts.isReturnStatement(statement)) return statement.expression === undefined ? undefined : await executeResult(ctx, statement.expression, busy)
  if (ts.isBlock(statement)) return await executeStatements(ctx, [...statement.statements, ...tail], busy)
  if (ts.isIfStatement(statement)) {
    const take = await booleanValue(ctx, statement.expression, busy)
    if (take === undefined) return undefined
    const selected = take ? statement.thenStatement : statement.elseStatement
    return await executeStatements(ctx, selected === undefined ? tail : [selected, ...tail], busy)
  }
  if (ts.isVariableStatement(statement) && (statement.declarationList.flags & ts.NodeFlags.Const) !== 0) {
    // Only inert aliases are accepted, since unmodeled eager calls can bypass the step.
    if (
      statement.declarationList.declarations.some(
        (d) => d.initializer !== undefined && !ts.isIdentifier(d.initializer) && !ts.isPropertyAccessExpression(d.initializer) && !ts.isLiteralExpression(d.initializer)
      )
    )
      return undefined
    return await executeStatements(ctx, tail, busy)
  }
  return undefined
}

const executeHandler = async (ctx: GateContext, fn: FunctionLikeDeclaration, busy: boolean): Promise<StepResult | undefined> => {
  const { ts } = ctx.bindings.program
  return fn.body === undefined ? undefined : ts.isBlock(fn.body) ? await executeStatements(ctx, fn.body.statements, busy) : await executeResult(ctx, fn.body, busy)
}

const messageConstructor = async (bindings: EffectBindings, expression: Expression): Promise<{ readonly source: string; readonly tag: string } | undefined> => {
  const { ts } = bindings.program
  const e = await bindings.constValue(expression)
  if (!ts.isCallExpression(e) || !ts.isPropertyAccessExpression(e.expression)) return undefined
  const owner = await bindings.constValue(e.expression.expression)
  if (!ts.isCallExpression(owner) || (await bindings.path(owner.expression)) !== "UI.UiSchema.TaggedEnum") return undefined
  const tag = e.expression.name.text
  const fields = await bindings.props(owner.arguments[0])
  return fields?.has(tag) === true ? { source: (await bindings.identity(e.expression.expression)) ?? `${owner.getSourceFile().fileName}:${owner.pos}`, tag } : undefined
}

const completion = async (bindings: EffectBindings, def: EffectUiDefinition): Promise<{ readonly source: string; readonly tag: string } | undefined> => {
  const body = returnedExpression(bindings, await asFunction(bindings, def.implementation))
  if (body === undefined) return undefined
  const { ts } = bindings.program
  const expression = await bindings.constValue(body)
  if (!ts.isCallExpression(expression)) return undefined
  const p = await bindings.path(expression.expression)
  const message = p === "Effect.succeed" ? expression.arguments[0] : p === "Effect.as" ? expression.arguments[1] : undefined
  return message !== undefined ? await messageConstructor(bindings, message) : undefined
}

const modelObject = async (bindings: EffectBindings, fn: FunctionLikeDeclaration | undefined): Promise<Expression | undefined> => {
  const value = returnedExpression(bindings, fn)
  if (value === undefined) return undefined
  const { ts } = bindings.program
  const e = await bindings.constValue(value)
  if (!ts.isCallExpression(e)) return e
  if (
    !ts.isPropertyAccessExpression(e.expression) ||
    e.expression.name.text !== "set" ||
    fn?.parameters[0] === undefined ||
    (await bindings.identity(e.expression.expression)) !== (await bindings.identity(fn.parameters[0].name))
  )
    return undefined
  return e.arguments[0]
}

const componentGate = async (bindings: EffectBindings, def: EffectUiDefinition, call: CallExpression): Promise<Gate | undefined> => {
  const { ts } = bindings.program
  const options = await bindings.props(call.arguments[0])
  const update = await asFunction(bindings, options?.get("update"))
  const init = await modelObject(bindings, await asFunction(bindings, options?.get("init")))
  const props = await bindings.props(init)
  const stepParam = update?.parameters[0]?.name
  const messageParam = update?.parameters[1]?.name
  const step = stepParam === undefined ? undefined : await bindings.identity(stepParam)
  const message = messageParam === undefined ? undefined : await bindings.identity(messageParam)
  if (step === undefined || def.symbol === undefined || props === undefined) return undefined
  const reduced = returnedExpression(bindings, update)
  if (reduced === undefined) return undefined
  const e = await bindings.constValue(reduced)
  let cases = new Map<string, FunctionLikeDeclaration>()
  let matchedSource: string | undefined
  if (ts.isCallExpression(e) && ts.isPropertyAccessExpression(e.expression) && e.expression.name.text === "match") {
    const enumObject = await bindings.constValue(e.expression.expression)
    if (
      !ts.isCallExpression(enumObject) ||
      (await bindings.path(enumObject.expression)) !== "UI.UiSchema.TaggedEnum" ||
      e.arguments[0] === undefined ||
      (await bindings.identity(e.arguments[0])) !== message
    )
      return undefined
    matchedSource = (await bindings.identity(e.expression.expression)) ?? `${enumObject.getSourceFile().fileName}:${enumObject.pos}`
    const handlers = await bindings.props(e.arguments[1])
    if (handlers === undefined) return undefined
    for (const [tag, handler] of handlers) {
      const fn = await asFunction(bindings, handler)
      if (fn === undefined) return undefined
      cases.set(tag, fn)
    }
  } else {
    if (update === undefined) return undefined
    cases = new Map([["input", update]])
  }
  const done = await completion(bindings, def)
  if (done !== undefined) {
    let createdOutsideCommand = false
    const inspect = async (node: Node): Promise<void> => {
      if (ts.isPropertyAccessExpression(node) && node.name.text === done.tag && (await bindings.identity(node.expression)) === done.source) {
        createdOutsideCommand = true
      }
      await forEachChildAsync(node, inspect)
    }
    // Completion-only messages cannot also be issued by the component's host, view, or reducer.
    await inspect(call)
    if (createdOutsideCommand) return undefined
  }
  for (const [field] of props) {
    const ctx: GateContext = { bindings, field, command: def.symbol, step }
    const initialValue = expressionProp(bindings, props, field)
    const initial = initialValue === undefined ? undefined : await booleanValue(ctx, initialValue, false)
    if (initial === undefined) continue
    let submit: Gate["onSubmit"] | undefined
    let onComplete: Gate["onComplete"] = { idle: { busy: false, issue: 0 }, busy: { busy: true, issue: 0 } }
    let valid = true
    for (const [tag, handler] of cases) {
      const idle = await executeHandler(ctx, handler, false)
      const busy = await executeHandler(ctx, handler, true)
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

export const extractCommandGate = async (bindings: EffectBindings, file: SourceFile, def: EffectUiDefinition): Promise<Gate | undefined> => {
  const { ts } = bindings.program
  const selected: Gate[] = []
  let installations = 0
  const visit = async (node: Node): Promise<void> => {
    if (ts.isCallExpression(node) && ts.isPropertyAccessExpression(node.expression) && node.expression.name.text === "make") {
      const receiver = await bindings.constValue(node.expression.expression)
      if (ts.isCallExpression(receiver) && (await bindings.path(receiver.expression)) === "UI.Component.define") {
        let issuesTarget = false
        const look = async (child: Node): Promise<void> => {
          if (ts.isCallExpression(child) && (await issuedCommand(bindings, child)) === def.symbol) issuesTarget = true
          await forEachChildAsync(child, look)
        }
        if (def.symbol !== undefined) await look(node)
        if (issuesTarget) {
          installations += 1
          const gate = await componentGate(bindings, def, node)
          if (gate !== undefined) selected.push(gate)
        }
      }
    }
    await forEachChildAsync(node, visit)
  }
  await visit(file)
  return installations === 1 && selected.length === 1 ? selected[0] : undefined
}
