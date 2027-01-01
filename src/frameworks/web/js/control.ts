import type { BindingName, Block, Expression, Node, Statement, VariableDeclarationList } from "typescript"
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

export const bind = (engine: Engine, s: State, f: Frame, name: BindingName, value: Value): State => {
  const { model } = engine
  if (model.ts.isIdentifier(name)) {
    const cell = model.cell(name, f.env)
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
    const key = child.propertyName ?? child.name
    if (model.ts.isArrayBindingPattern(name)) nextState = bind(engine, nextState, f, child.name, object.elements?.[i])
    else if (model.ts.isIdentifier(key) || model.ts.isStringLiteralLike(key) || model.ts.isNumericLiteral(key))
      nextState = bind(engine, nextState, f, child.name, object.properties.get(key.text))
    else return widen(nextState, "A destructuring property name is not concrete.")
  }
  return nextState
}

const declarations = (e: Engine, list: VariableDeclarationList, s: State, f: Frame, owned: readonly Resource[]): Steps<ScopeFlow> => {
  const { ts } = e.model
  const flags = ts.NodeFlags
  if (ts.isVariableStatement(list.parent) && list.parent.modifiers?.some((mod) => mod.kind === ts.SyntaxKind.DeclareKeyword)) return step(s, { completion: next, resources: owned })
  const disposable = (list.flags & flags.Using) !== 0
  const asynchronous = (list.flags & flags.AwaitUsing) === flags.AwaitUsing
  let lanes: Steps<ScopeFlow> = step(s, { completion: next, resources: owned })
  for (const declaration of list.declarations)
    lanes = lanes.flatMap(({ state, value }) => {
      if (value.completion.kind !== "next") return step(state, value)
      const evaluated = declaration.initializer === undefined ? step(state, undefined) : e.eval(declaration.initializer, state, f)
      return evaluated.map(({ state: after, value: v }) => {
        if (isKind(v, "exception")) return { state: after, value: { ...value, completion: complete(v, declaration) } }
        const entry = disposable ? register(e.model, after, declaration, v, asynchronous) : "none"
        if (entry !== "none" && "failure" in entry) return { state: after, value: { ...value, completion: { kind: "throw", value: entry.failure, origin: declaration } } }
        const afterBind = bind(e, after, f, declaration.name, v)
        if (f.pure !== true && isKind(v, "number")) observePrecision(e.model, afterBind, declaration, v.term)
        return { state: afterBind, value: { completion: next, resources: entry === "none" ? value.resources : [...value.resources, entry] } }
      })
    })
  return lanes
}

const branch = (e: Engine, expr: Expression, s: State, f: Frame, yes: (state: State) => Steps<Flow>, no: (state: State) => Steps<Flow>): Steps<Flow> => {
  const out: Steps<Flow> = []
  for (const { state, value } of e.eval(expr, s, f)) {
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
    if (onTrue !== undefined) out.push(...yes(onTrue))
    if (onFalse !== undefined) out.push(...no(onFalse))
  }
  return out
}

const branchLoop = (e: Engine, s: State, f: Frame, node: Statement, test: Expression | undefined, update: Expression | undefined, runFirst: boolean, count = 0): Steps<Flow> => {
  if (count >= 40) return step(widen(s, "The loop did not converge within 40 iterations per path."), next)
  const run = (state: State): Steps<Flow> =>
    execute(e, node, state, f).flatMap(({ state: after, value }) => {
      if (value.kind === "break") return step(after, next)
      if (value.kind !== "next" && value.kind !== "continue") return step(after, value)
      const progress = update === undefined ? step(after, undefined) : e.eval(update, after, f)
      return progress.flatMap(({ state: ready, value: updated }) =>
        isKind(updated, "exception") ? step(ready, complete(updated, node)) : branchLoop(e, ready, f, node, test, update, false, count + 1)
      )
    })
  return runFirst || test === undefined ? run(s) : branch(e, test, s, f, run, (state) => step(state, next))
}

const executeForOf = (e: Engine, node: import("typescript").ForOfStatement, s: State, f: Frame): Steps<Flow> => {
  const { model } = e
  const initializer = node.initializer
  if (!model.ts.isVariableDeclarationList(initializer) || initializer.declarations.length !== 1 || node.awaitModifier !== undefined)
    return step(widen(s, "This for-of initializer or iterator protocol is unsupported."), next)
  return e.eval(node.expression, s, f).flatMap(({ state, value }) => {
    if (isKind(value, "exception")) return step(state, complete(value, node.expression))
    const characters = typeof value === "string" ? [...value] : undefined
    const object = isKind(value, "ref") ? state.heap.get(value.id) : undefined
    if (characters === undefined && object?.kind !== "array") return step(widen(state, "The for-of iterator is not a modeled array or string."), next)
    const declaration = initializer.declarations[0]!
    const iterate = (after: State, index: number): Steps<Flow> => {
      const elements = characters ?? (isKind(value, "ref") ? after.heap.get(value.id)?.elements : undefined)
      if (elements === undefined) return step(widen(after, "The live array iterator lost its target."), next)
      if (index >= elements.length) return step(after, next)
      if (index >= 120) return step(widen(after, "The live array iterator has not finished after 120 entries."), next)
      const item = elements[index]
      const frame = { ...f, env: model.env(node, f.env, f.env.thisValue) }
      const linked = bind(e, after, frame, declaration.name, item)
      const disposable = (initializer.flags & model.ts.NodeFlags.Using) !== 0
      const async = (initializer.flags & model.ts.NodeFlags.AwaitUsing) === model.ts.NodeFlags.AwaitUsing
      const resource = disposable ? register(model, linked, declaration, item, async) : "none"
      if (resource !== "none" && "failure" in resource) return step(linked, { kind: "throw", value: resource.failure, origin: declaration })
      return execute(e, node.statement, linked, frame)
        .flatMap(({ state: child, value: flow }) => settle(e, resource === "none" ? [] : [resource], child, frame, flow, node))
        .flatMap(({ state: child, value: flow }) => {
          if (flow.kind === "break") return step(child, next)
          return flow.kind === "next" || flow.kind === "continue" ? iterate(child, index + 1) : step(child, flow)
        })
    }
    return iterate(state, 0)
  })
}

const executeTry = (e: Engine, node: import("typescript").TryStatement, s: State, f: Frame): Steps<Flow> => {
  const { model } = e
  const handler = node.catchClause
  const outcomes = block(e, node.tryBlock, s, f)
  const recovered =
    handler === undefined
      ? outcomes
      : outcomes.flatMap(({ state, value }) => {
          if (value.kind !== "throw") return step(state, value)
          const frame = { ...f, env: model.env(handler, f.env, f.env.thisValue) }
          const bound = handler.variableDeclaration === undefined ? state : bind(e, state, frame, handler.variableDeclaration.name, value.value)
          return block(e, handler.block, bound, frame)
        })
  const finallyBlock = node.finallyBlock
  if (finallyBlock === undefined) return recovered
  return recovered.flatMap(({ state, value }) =>
    block(e, finallyBlock, state, f).map((cleanup) => ({ state: cleanup.state, value: cleanup.value.kind === "next" ? value : cleanup.value }))
  )
}

const settle = (e: Engine, resources: readonly Resource[], s: State, f: Frame, prior: Flow, node: Node): Steps<Flow> =>
  cleanup(e, resources, s, f, prior, node).map(({ state, value }) => ({ state, value: value === prior ? prior : { ...value, origin: prior.origin ?? node } }))

export const execute = (e: Engine, node: Statement, s: State, f: Frame): Steps<Flow> => {
  const { model } = e
  const { ts } = model
  model.tick()
  if (ts.isBlock(node)) return block(e, node, s, f)
  if (ts.isExpressionStatement(node)) return e.eval(node.expression, s, f).map(({ state, value }) => ({ state, value: complete(value, node.expression) }))
  if (ts.isReturnStatement(node) || ts.isThrowStatement(node)) {
    const results = node.expression === undefined ? step(s, undefined) : e.eval(node.expression, s, f)
    return results.map(({ state, value }) => ({ state, value: complete(value, node, { kind: ts.isThrowStatement(node) ? "throw" : "return", value, origin: node }) }))
  }
  if (ts.isVariableStatement(node))
    return declarations(e, node.declarationList, s, f, []).flatMap(({ state, value }) => settle(e, value.resources, state, f, value.completion, node))
  if (ts.isIfStatement(node))
    return branch(
      e,
      node.expression,
      s,
      f,
      (state) => execute(e, node.thenStatement, state, f),
      (state) => (node.elseStatement === undefined ? step(state, next) : execute(e, node.elseStatement, state, f))
    )
  if (ts.isWhileStatement(node) || ts.isDoStatement(node)) return branchLoop(e, s, f, node.statement, node.expression, undefined, ts.isDoStatement(node))
  if (ts.isForOfStatement(node)) return executeForOf(e, node, s, f)
  if (ts.isForStatement(node)) {
    const inner = { ...f, env: model.env(node, f.env, f.env.thisValue) }
    const initializer = node.initializer
    const initial =
      initializer === undefined
        ? step(s, { completion: next, resources: [] })
        : ts.isVariableDeclarationList(initializer)
          ? declarations(e, initializer, s, inner, [])
          : e.eval(initializer, s, inner).map(({ state, value }) => ({ state, value: { completion: complete(value, initializer), resources: [] } }))
    return initial.flatMap(({ state, value }) =>
      value.completion.kind !== "next"
        ? settle(e, value.resources, state, inner, value.completion, node)
        : branchLoop(e, state, inner, node.statement, node.condition, node.incrementor, false).flatMap((result) =>
            settle(e, value.resources, result.state, inner, result.value, node)
          )
    )
  }
  if (ts.isTryStatement(node)) return executeTry(e, node, s, f)
  if (ts.isBreakStatement(node) || ts.isContinueStatement(node)) {
    if (node.label !== undefined) return step(widen(s, "A labeled jump needs an explicit outer control target."), next)
    return step(s, { kind: ts.isBreakStatement(node) ? "break" : "continue", origin: node })
  }
  if (
    ts.isEmptyStatement(node) ||
    ts.isFunctionDeclaration(node) ||
    ts.isInterfaceDeclaration(node) ||
    ts.isTypeAliasDeclaration(node) ||
    ts.isImportDeclaration(node) ||
    ts.isExportDeclaration(node)
  )
    return step(s, next)
  if (ts.isExportAssignment(node)) return e.eval(node.expression, s, f).map(({ state, value }) => ({ state, value: complete(value, node, { kind: "next", value, origin: node }) }))
  return step(widen(s, `Statement ${ts.SyntaxKind[node.kind]} lacks runtime lowering.`), next)
}

export const statements = (e: Engine, lines: readonly Statement[], s: State, f: Frame, node: Node): Steps<Flow> => {
  const { ts } = e.model
  // A function declaration is initialized at scope entrance, before any write
  // in its statement list. Binding cells preserve later writes and aliases.
  for (const stmt of lines)
    if (ts.isFunctionDeclaration(stmt) && stmt.name !== undefined && stmt.body !== undefined)
      s = bind(e, s, f, stmt.name, { kind: "function", node: stmt, env: f.env, arrow: false })
  let states: Steps<ScopeFlow> = step(s, { completion: next, resources: [] })
  for (const stmt of lines) {
    states = states.flatMap(({ state, value }) => {
      if (value.completion.kind !== "next") return step(state, value)
      if (ts.isVariableStatement(stmt)) return declarations(e, stmt.declarationList, state, f, value.resources)
      return execute(e, stmt, state, f).map((result) => ({ state: result.state, value: { completion: result.value, resources: value.resources } }))
    })
    if (states.length > 240) return step(widen(states[0]!.state, "The control-flow frontier exceeded 240 states."), next)
  }
  return states.flatMap(({ state, value }) => settle(e, value.resources, state, f, value.completion, node))
}
export const block = (e: Engine, node: Block, s: State, f: Frame): Steps<Flow> => statements(e, node.statements, s, { ...f, env: e.model.env(node, f.env, f.env.thisValue) }, node)

export const actualArgs = (e: Engine, params: readonly import("typescript").ParameterDeclaration[], args: readonly Value[], base: Step<Frame>): Steps<Frame> => {
  let lanes = step(base.state, base.value)
  for (let i = 0; i < params.length; i++) {
    const param = params[i]!
    if (e.model.ts.isIdentifier(param.name) && param.name.text === "this") continue
    const supplied = args[i]
    lanes = lanes.flatMap(({ state, value: frame }) => {
      const evaluated =
        param.dotDotDotToken !== undefined
          ? step(state, e.model.alloc(state, { kind: "array", properties: new Map(), elements: args.slice(i) }))
          : supplied === undefined && param.initializer !== undefined
            ? e.eval(param.initializer, state, frame)
            : step(state, supplied)
      return evaluated.map(({ state: after, value }) => ({
        state: isKind(value, "exception") ? widen(after, "A parameter initializer throws before function body entry.") : bind(e, after, frame, param.name, value),
        value: frame,
      }))
    })
  }
  return lanes
}

export const unknownEntry = (name: string): Value => unknown(`Entry parameter '${name}' has no resolved runtime domain.`)
