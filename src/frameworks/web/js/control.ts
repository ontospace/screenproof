import { flatMapAsync, mapAsync } from "../../../lang/ts/async"
import { heritageExpression } from "../../../lang/ts"
import { getDecorators, getModifiers } from "../../../lang/ts/compat"
import type { ArrayLiteralExpression, BindingName, Block, ClassDeclaration, Expression, Node, Statement, VariableDeclarationList } from "../../../lang/ts"
import { cleanup, register } from "./lifecycle"
import { isKind, step, unknown, widen, type Completion, type Engine, type Frame, type Resource, type State, type Step, type Steps, type Value } from "./model"
import { observePrecision } from "./obligations"
import { truth } from "./operators"

export interface Flow extends Completion {
  readonly origin?: Node
}
interface ScopeFlow {
  readonly completion: Flow
  readonly resources: readonly Resource[]
}
const next: Flow = { kind: "next" }
const complete = (value: Value, origin: Node, normal: Flow = next): Flow => (isKind(value, "exception") ? { kind: "throw", value: value.value, origin } : normal)

export const bind = async (engine: Engine, s: State, f: Frame, name: BindingName, value: Value): Promise<State> => {
  const { model } = engine
  if (model.ts.isIdentifier(name)) {
    const cell = await model.cell(name, f.env)
    if (cell === undefined) return widen(s, `The lexical binding '${name.text}' could not be resolved.`)
    s.cells.set(cell, value)
    return s
  }
  const object = isKind(value, "ref") ? s.heap.get(value.id) : undefined
  if (object === undefined) return widen(s, "A destructuring binding needs a resolved object or iterator.")
  let nextState = s
  for (const [i, child] of name.elements.entries()) {
    if (model.ts.isOmittedExpression(child)) continue
    if (child.dotDotDotToken !== undefined || child.initializer !== undefined)
      return widen(nextState, "Rest and default destructuring bindings need additional iteration semantics.")
    const key = child.propertyName ?? child.name!
    if (model.ts.isArrayBindingPattern(name)) nextState = await bind(engine, nextState, f, child.name!, object.elements?.[i])
    else if (model.ts.isIdentifier(key) || model.ts.isStringLiteralLike(key) || model.ts.isNumericLiteral(key))
      nextState = await bind(engine, nextState, f, child.name!, object.properties.get(key.text))
    else return widen(nextState, "A destructuring property name is not concrete.")
  }
  return nextState
}

const declarations = async (e: Engine, list: VariableDeclarationList, s: State, f: Frame, owned: readonly Resource[]): Promise<Steps<ScopeFlow>> => {
  const { ts } = e.model
  const flags = ts.NodeFlags
  if (ts.isVariableStatement(list.parent) && list.parent.modifiers?.some((mod) => mod.kind === ts.SyntaxKind.DeclareKeyword)) return step(s, { completion: next, resources: owned })
  const disposable = (list.flags & flags.Using) !== 0
  const asynchronous = (list.flags & flags.AwaitUsing) === flags.AwaitUsing
  let lanes: Steps<ScopeFlow> = step(s, { completion: next, resources: owned })
  for (const declaration of list.declarations)
    lanes = await flatMapAsync(lanes, async ({ state, value }) => {
      if (value.completion.kind !== "next") return step(state, value)
      const evaluated = declaration.initializer === undefined ? step(state, undefined) : await e.eval(declaration.initializer, state, f)
      return await mapAsync(evaluated, async ({ state: after, value: v }) => {
        if (isKind(v, "exception")) return { state: after, value: { ...value, completion: complete(v, declaration) } }
        const entry = disposable ? register(e.model, after, declaration, v, asynchronous) : "none"
        if (entry !== "none" && "failure" in entry) return { state: after, value: { ...value, completion: { kind: "throw", value: entry.failure, origin: declaration } } }
        const afterBind = await bind(e, after, f, declaration.name, v)
        if (f.pure !== true && isKind(v, "number")) observePrecision(e.model, afterBind, declaration, v.term)
        return { state: afterBind, value: { completion: next, resources: entry === "none" ? value.resources : [...value.resources, entry] } }
      })
    })
  return lanes
}

const branch = async (
  e: Engine,
  expr: Expression,
  s: State,
  f: Frame,
  yes: (state: State) => Steps<Flow> | Promise<Steps<Flow>>,
  no: (state: State) => Steps<Flow> | Promise<Steps<Flow>>
): Promise<Steps<Flow>> => {
  const out: Steps<Flow> = []
  for (const { state, value } of await e.eval(expr, s, f)) {
    if (isKind(value, "exception")) {
      out.push({ state, value: complete(value, expr) })
      continue
    }
    const test = truth(e.model, state, value)
    if (test === undefined) {
      out.push({ state: widen(state, isKind(value, "unknown") ? value.reason : "Control depends on an unresolved value."), value: next })
      continue
    }
    const [onTrue, onFalse] = e.model.split(state, test, expr)
    if (onTrue !== undefined) {
      const yesOut = await yes(onTrue)
      for (const item of yesOut) e.model.noteOpaque(item.state)
      out.push(...yesOut)
    }
    if (onFalse !== undefined) {
      const noOut = await no(onFalse)
      for (const item of noOut) e.model.noteOpaque(item.state)
      out.push(...noOut)
    }
  }
  return out
}

const branchLoop = async (
  e: Engine,
  s: State,
  f: Frame,
  node: Statement,
  test: Expression | undefined,
  update: Expression | undefined,
  runFirst: boolean,
  count = 0
): Promise<Steps<Flow>> => {
  if (count >= 40) return step(widen(s, "The loop did not converge within 40 iterations per path."), next)
  const run = async (state: State): Promise<Steps<Flow>> =>
    await flatMapAsync(await execute(e, node, state, f), async ({ state: after, value }) => {
      if (value.kind === "break") return step(after, next)
      if (value.kind !== "next" && value.kind !== "continue") return step(after, value)
      const progress = update === undefined ? step(after, undefined) : await e.eval(update, after, f)
      return await flatMapAsync(progress, async ({ state: ready, value: updated }) =>
        isKind(updated, "exception") ? step(ready, complete(updated, node)) : await branchLoop(e, ready, f, node, test, update, false, count + 1)
      )
    })
  return runFirst || test === undefined ? await run(s) : await branch(e, test, s, f, run, async (state) => step(state, next))
}

const executeForOf = async (e: Engine, node: import("../../../lang/ts").ForOfStatement, s: State, f: Frame): Promise<Steps<Flow>> => {
  const { model } = e
  const initializer = node.initializer
  if (!model.ts.isVariableDeclarationList(initializer) || initializer.declarations.length !== 1 || node.awaitModifier !== undefined)
    return step(widen(s, "This for-of initializer or iterator protocol is unsupported."), next)
  return await flatMapAsync(await e.eval(node.expression, s, f), async ({ state, value }) => {
    if (isKind(value, "exception")) return step(state, complete(value, node.expression))
    const characters = typeof value === "string" ? [...value] : undefined
    const object = isKind(value, "ref") ? state.heap.get(value.id) : undefined
    if (characters === undefined && object?.kind !== "array") return step(widen(state, "The for-of iterator is not a modeled array or string."), next)
    const declaration = initializer.declarations[0]!
    const iterate = async (after: State, index: number): Promise<Steps<Flow>> => {
      const elements = characters ?? (isKind(value, "ref") ? after.heap.get(value.id)?.elements : undefined)
      if (elements === undefined) return step(widen(after, "The live array iterator lost its target."), next)
      if (index >= elements.length) return step(after, next)
      if (index >= 120) return step(widen(after, "The live array iterator has not finished after 120 entries."), next)
      const item = elements[index]
      const frame = { ...f, env: model.env(node, f.env, f.env.thisValue) }
      const linked = await bind(e, after, frame, declaration.name, item)
      const disposable = (initializer.flags & model.ts.NodeFlags.Using) !== 0
      const async = (initializer.flags & model.ts.NodeFlags.AwaitUsing) === model.ts.NodeFlags.AwaitUsing
      const resource = disposable ? register(model, linked, declaration, item, async) : "none"
      if (resource !== "none" && "failure" in resource) return step(linked, { kind: "throw", value: resource.failure, origin: declaration })
      return await flatMapAsync(
        await flatMapAsync(
          await execute(e, node.statement, linked, frame),
          async ({ state: child, value: flow }) => await settle(e, resource === "none" ? [] : [resource], child, frame, flow, node)
        ),
        async ({ state: child, value: flow }) => {
          if (flow.kind === "break") return step(child, next)
          return flow.kind === "next" || flow.kind === "continue" ? await iterate(child, index + 1) : step(child, flow)
        }
      )
    }
    return await iterate(state, 0)
  })
}

const executeTry = async (e: Engine, node: import("../../../lang/ts").TryStatement, s: State, f: Frame): Promise<Steps<Flow>> => {
  const { model } = e
  const handler = node.catchClause
  const outcomes = await block(e, node.tryBlock, s, f)
  const recovered =
    handler === undefined
      ? outcomes
      : await flatMapAsync(outcomes, async ({ state, value }) => {
          if (value.kind !== "throw") return step(state, value)
          const frame = { ...f, env: model.env(handler, f.env, f.env.thisValue) }
          const bound = handler.variableDeclaration === undefined ? state : await bind(e, state, frame, handler.variableDeclaration.name, value.value)
          return await block(e, handler.block, bound, frame)
        })
  const finallyBlock = node.finallyBlock
  if (finallyBlock === undefined) return recovered
  return await flatMapAsync(recovered, async ({ state, value }) =>
    (await block(e, finallyBlock, state, f)).map((cleanup) => ({ state: cleanup.state, value: cleanup.value.kind === "next" ? value : cleanup.value }))
  )
}

const settle = async (e: Engine, resources: readonly Resource[], s: State, f: Frame, prior: Flow, node: Node): Promise<Steps<Flow>> =>
  (await cleanup(e, resources, s, f, prior, node)).map(({ state, value }) => ({ state, value: value === prior ? prior : { ...value, origin: prior.origin ?? node } }))

const lowerClass = async (e: Engine, node: ClassDeclaration, s: State, f: Frame): Promise<Steps<Flow>> => {
  const { ts } = e.model
  if ((getDecorators(node)?.length ?? 0) > 0) return step(widen(s, "Class decorators have unmodeled evaluation effects."), next)
  let lanes: Steps<undefined> = step(s, undefined)
  const evalPart = async (expr: Expression): Promise<void> => {
    lanes = await flatMapAsync(lanes, async ({ state }) =>
      (await e.eval(expr, state, f)).map(({ state: after, value }) => ({
        state: isKind(value, "unknown") ? widen(after, value.reason) : after,
        value: undefined,
      }))
    )
  }
  for (const heritage of node.heritageClauses ?? []) {
    if (heritage.token !== ts.SyntaxKind.ExtendsKeyword) continue
    for (const base of heritage.types) await evalPart(heritageExpression(base) as Expression)
  }
  for (const member of node.members) {
    if (member.kind === ts.SyntaxKind.ClassStaticBlockDeclaration) {
      const staticBody = (member as Node & { readonly body?: Block }).body
      if (staticBody === undefined) {
        lanes = lanes.map(({ state }) => ({ state: widen(state, "A class static block lacks a modeled body."), value: undefined }))
        continue
      }
      lanes = await flatMapAsync(lanes, async ({ state }) =>
        (await block(e, staticBody, state, f)).map(({ state: after, value }) => ({
          state: value.kind === "throw" ? widen(after, "A class static block throws during initialization.") : after,
          value: undefined,
        }))
      )
      continue
    }
    if ((getDecorators(member)?.length ?? 0) > 0) {
      lanes = lanes.map(({ state }) => ({ state: widen(state, "Class member decorators have unmodeled evaluation effects."), value: undefined }))
      continue
    }
    if (member.name !== undefined && ts.isComputedPropertyName(member.name)) await evalPart(member.name.expression)
    const isStatic = getModifiers(member)?.some((mod) => mod.kind === ts.SyntaxKind.StaticKeyword) ?? false
    if (isStatic && ts.isPropertyDeclaration(member) && member.initializer !== undefined) await evalPart(member.initializer)
  }
  return await mapAsync(lanes, async ({ state }) => ({
    state: node.name === undefined ? state : await bind(e, state, f, node.name, unknown(`Class '${node.name.text}' constructor is outside the runtime model.`)),
    value: next,
  }))
}

export const assignArrayValue = async (
  e: Engine,
  left: ArrayLiteralExpression,
  value: Value,
  state: State,
  f: Frame,
  assignOne: (target: Expression, value: Value, state: State) => Promise<Steps>
): Promise<Steps> => {
  if (isKind(value, "exception")) return step(state, value)
  const elements = isKind(value, "ref") ? state.heap.get(value.id)?.elements : undefined
  if (elements === undefined) return step(widen(state, "A destructuring assignment needs a resolved array or iterator."), value)
  let lanes: Steps = step(state, value)
  for (const [i, target] of left.elements.entries()) {
    if (e.model.ts.isOmittedExpression(target)) continue
    if (e.model.ts.isSpreadElement(target) || (e.model.ts.isBinaryExpression(target) && target.operatorToken.kind === e.model.ts.SyntaxKind.EqualsToken)) {
      return step(widen(state, "Rest and default destructuring assignments need additional semantics."), value)
    }
    const elem = elements[i]
    lanes = await flatMapAsync(lanes, async ({ state: cur }) =>
      (await assignOne(target, elem, cur)).map(({ state: after, value: assigned }) => ({
        state: after,
        value: isKind(assigned, "exception") ? assigned : value,
      }))
    )
  }
  return lanes
}

export const assignArrayTarget = async (
  e: Engine,
  left: ArrayLiteralExpression,
  rhs: Expression,
  s: State,
  f: Frame,
  assignOne: (target: Expression, value: Value, state: State) => Promise<Steps>
): Promise<Steps> => await flatMapAsync(await e.eval(rhs, s, f), async ({ state, value }) => await assignArrayValue(e, left, value, state, f, assignOne))

export const writeIdentOrMember = async (
  engine: Engine,
  left: Expression,
  rhs: Value,
  s: State,
  f: Frame,
  writeMem: (target: Expression, val: Value, state: State) => Promise<Steps>
): Promise<Steps> => {
  const { ts } = engine.model
  if (ts.isArrayLiteralExpression(left)) return await assignArrayValue(engine, left, rhs, s, f, async (t, v, st) => await writeIdentOrMember(engine, t, v, st, f, writeMem))
  if (ts.isIdentifier(left)) {
    const key = await engine.model.cell(left, f.env)
    if (key === undefined) return step(widen(s, `Assignment to '${left.text}' is outside this lexical scope.`), rhs)
    const decl = (await engine.model.program.symbolOf(left))?.valueDeclaration
    if (decl !== undefined && ts.isVariableDeclaration(decl) && ts.isVariableDeclarationList(decl.parent) && (decl.parent.flags & ts.NodeFlags.Const) !== 0)
      return step(s, { kind: "exception", value: "TypeError: assignment to constant" })
    if (!isKind(rhs, "exception")) s.cells.set(key, rhs)
    return step(s, rhs)
  }
  return await writeMem(left, rhs, s)
}

export const execute = async (e: Engine, node: Statement, s: State, f: Frame): Promise<Steps<Flow>> => {
  const { model } = e
  const { ts } = model
  model.tick()
  if (ts.isBlock(node)) return await block(e, node, s, f)
  if (ts.isExpressionStatement(node)) return (await e.eval(node.expression, s, f)).map(({ state, value }) => ({ state, value: complete(value, node.expression) }))
  if (ts.isReturnStatement(node) || ts.isThrowStatement(node)) {
    const results = node.expression === undefined ? step(s, undefined) : await e.eval(node.expression, s, f)
    return results.map(({ state, value }) => ({ state, value: complete(value, node, { kind: ts.isThrowStatement(node) ? "throw" : "return", value, origin: node }) }))
  }
  if (ts.isVariableStatement(node))
    return await flatMapAsync(await declarations(e, node.declarationList, s, f, []), async ({ state, value }) => await settle(e, value.resources, state, f, value.completion, node))
  if (ts.isIfStatement(node))
    return await branch(
      e,
      node.expression,
      s,
      f,
      async (state) => await execute(e, node.thenStatement, state, f),
      async (state) => (node.elseStatement === undefined ? step(state, next) : await execute(e, node.elseStatement, state, f))
    )
  if (ts.isWhileStatement(node) || ts.isDoStatement(node)) return await branchLoop(e, s, f, node.statement, node.expression, undefined, ts.isDoStatement(node))
  if (ts.isForOfStatement(node)) return await executeForOf(e, node, s, f)
  if (ts.isForStatement(node)) {
    const inner = { ...f, env: model.env(node, f.env, f.env.thisValue) }
    const initializer = node.initializer
    const initial =
      initializer === undefined
        ? step(s, { completion: next, resources: [] })
        : ts.isVariableDeclarationList(initializer)
          ? await declarations(e, initializer, s, inner, [])
          : (await e.eval(initializer, s, inner)).map(({ state, value }) => ({ state, value: { completion: complete(value, initializer), resources: [] } }))
    return await flatMapAsync(initial, async ({ state, value }) =>
      value.completion.kind !== "next"
        ? await settle(e, value.resources, state, inner, value.completion, node)
        : await flatMapAsync(
            await branchLoop(e, state, inner, node.statement, node.condition, node.incrementor, false),
            async (result) => await settle(e, value.resources, result.state, inner, result.value, node)
          )
    )
  }
  if (ts.isTryStatement(node)) return await executeTry(e, node, s, f)
  if (ts.isBreakStatement(node) || ts.isContinueStatement(node)) {
    if (node.label !== undefined) return step(widen(s, "A labeled jump needs an explicit outer control target."), next)
    return step(s, { kind: ts.isBreakStatement(node) ? "break" : "continue", origin: node })
  }
  if (ts.isClassDeclaration(node)) return await lowerClass(e, node, s, f)
  if (
    ts.isEmptyStatement(node) ||
    ts.isFunctionDeclaration(node) ||
    ts.isInterfaceDeclaration(node) ||
    ts.isTypeAliasDeclaration(node) ||
    ts.isImportDeclaration(node) ||
    ts.isExportDeclaration(node)
  )
    return step(s, next)
  if (ts.isExportAssignment(node))
    return (await e.eval(node.expression, s, f)).map(({ state, value }) => ({ state, value: complete(value, node, { kind: "next", value, origin: node }) }))
  return step(widen(s, `Statement ${ts.SyntaxKind[node.kind]} lacks runtime lowering.`), next)
}

export const statements = async (e: Engine, lines: readonly Statement[], s: State, f: Frame, node: Node): Promise<Steps<Flow>> => {
  const { ts } = e.model
  // A function declaration is initialized at scope entrance, before any write
  // in its statement list. Binding cells preserve later writes and aliases.
  for (const stmt of lines)
    if (ts.isFunctionDeclaration(stmt) && stmt.name !== undefined && stmt.body !== undefined)
      s = await bind(e, s, f, stmt.name, { kind: "function", node: stmt, env: f.env, arrow: false })
  let states: Steps<ScopeFlow> = step(s, { completion: next, resources: [] })
  for (const stmt of lines) {
    states = await flatMapAsync(states, async ({ state, value }) => {
      if (value.completion.kind !== "next") return step(state, value)
      if (ts.isVariableStatement(stmt)) return await declarations(e, stmt.declarationList, state, f, value.resources)
      return (await execute(e, stmt, state, f)).map((result) => ({ state: result.state, value: { completion: result.value, resources: value.resources } }))
    })
    if (states.length > 240) return step(widen(states[0]!.state, "The control-flow frontier exceeded 240 states."), next)
  }
  return await flatMapAsync(states, async ({ state, value }) => await settle(e, value.resources, state, f, value.completion, node))
}
export const block = async (e: Engine, node: Block, s: State, f: Frame): Promise<Steps<Flow>> =>
  await statements(e, node.statements, s, { ...f, env: e.model.env(node, f.env, f.env.thisValue) }, node)

export const actualArgs = async (
  e: Engine,
  params: readonly import("../../../lang/ts").ParameterDeclaration[],
  args: readonly Value[],
  base: Step<Frame>
): Promise<Steps<Frame>> => {
  let lanes = step(base.state, base.value)
  for (let i = 0; i < params.length; i++) {
    const param = params[i]!
    if (e.model.ts.isIdentifier(param.name) && param.name.text === "this") continue
    const supplied = args[i]
    lanes = await flatMapAsync(lanes, async ({ state, value: frame }) => {
      const evaluated =
        param.dotDotDotToken !== undefined
          ? step(state, e.model.alloc(state, { kind: "array", properties: new Map(), elements: args.slice(i) }))
          : supplied === undefined && param.initializer !== undefined
            ? await e.eval(param.initializer, state, frame)
            : step(state, supplied)
      return await mapAsync(evaluated, async ({ state: after, value }) => ({
        state: isKind(value, "exception") ? widen(after, "A parameter initializer throws before function body entry.") : await bind(e, after, frame, param.name, value),
        value: frame,
      }))
    })
  }
  return lanes
}

export const unknownEntry = (name: string): Value => unknown(`Entry parameter '${name}' has no resolved runtime domain.`)
