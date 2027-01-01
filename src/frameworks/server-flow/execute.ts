// Execute source completions and ordered events, retaining a condition on every path.
import { flatMapAsync } from "../../lang/ts/async"
import type * as ts from "../../lang/ts"
import { evaluate, lookupMember, onNormal, step } from "./expressions"
import { equal, isTrue, truth } from "./conditions"
import { walkExecutable } from "./source"
import {
  asEval,
  event,
  lit,
  NORMAL,
  setBinding,
  stop,
  UNDEFINED,
  unwrapOptional,
  type Evaluation,
  type FlowContext,
  type FlowFunction,
  type FlowState,
  type ServerFlow,
  type ServerFlowSpec,
  type Value,
} from "./types"
import type { DataflowProgram } from "../../verify/ts-dataflow"

const MAX_LOOP_STEPS = 8
const MAX_EVALUATION_STEPS = 3000
const MAX_CALL_DEPTH = 12

const normal = (state: FlowState): FlowState => ({ ...state, completion: NORMAL })

const lookupKey = (ts: typeof import("../../lang/ts"), name: ts.PropertyName | ts.BindingName): string | undefined =>
  ts.isIdentifier(name) || ts.isStringLiteralLike(name) || ts.isNumericLiteral(name) ? name.text : undefined

export const bind = async (ctx: FlowContext, start: FlowState, node: ts.BindingName, value: Value): Promise<readonly FlowState[]> => {
  const { ts } = ctx.prog
  if (start.completion.kind !== "normal") return [start]
  if (ts.isIdentifier(node)) {
    const id = await ctx.prog.symbolId(node)
    return [id === undefined ? stop(start, node, "binding has no source identity") : setBinding(start, id, unwrapOptional(value))]
  }
  let states: readonly FlowState[] = [start]
  for (const [i, element] of node.elements.entries()) {
    if (!ts.isBindingElement(element)) continue
    const key = ts.isArrayBindingPattern(node) ? String(i) : lookupKey(ts, element.propertyName ?? element.name!)
    states = await forward(states, async (state) => {
      if (key === undefined || element.dotDotDotToken !== undefined) return [stop(state, element, "computed or rest destructuring")]
      const member = await lookupMember(ctx, value, key, state, element)
      const values = await withDefault(ctx, member.state, member.value, element.initializer)
      return await flatMapAsync(values, async (v) => await bind(ctx, v.state, element.name!, v.value))
    })
  }
  return states
}

const withDefault = async (ctx: FlowContext, state: FlowState, value: Value, fallback: ts.Expression | undefined): Promise<readonly Evaluation[]> => {
  if (fallback === undefined) return [asEval(state, value)]
  return await onNormal(equal(value, UNDEFINED, state, fallback), async (t) => (isTrue(t.value) ? await evaluate(ctx, t.state, fallback) : [asEval(t.state, value)]))
}

const forward = async (states: readonly FlowState[], next: (state: FlowState) => readonly FlowState[] | Promise<readonly FlowState[]>): Promise<FlowState[]> =>
  await flatMapAsync(states, async (state) => (state.completion.kind === "normal" ? await next(state) : [state]))

const list = async (ctx: FlowContext, states: readonly FlowState[], stmts: readonly ts.Statement[]): Promise<readonly FlowState[]> => {
  let open = states
  for (const stmt of stmts) open = await forward(open, async (state) => await statement(ctx, state, stmt))
  return open
}

const declaration = async (ctx: FlowContext, start: FlowState, node: ts.VariableDeclarationList): Promise<readonly FlowState[]> => {
  let states: readonly FlowState[] = [start]
  for (const d of node.declarations) {
    states = await forward(states, async (state) => {
      const values = d.initializer === undefined ? [asEval(state)] : await evaluate(ctx, state, d.initializer)
      return await flatMapAsync(values, async ({ state: at, value }) => await bind(ctx, at, d.name, value))
    })
  }
  return states
}

const condition = async (ctx: FlowContext, state: FlowState, expr: ts.Expression): Promise<readonly Evaluation[]> =>
  await onNormal(await evaluate(ctx, state, expr), async (e) => truth(e.value, e.state, expr))

const ifStatement = async (ctx: FlowContext, start: FlowState, node: ts.IfStatement): Promise<readonly FlowState[]> =>
  await flatMapAsync(await condition(ctx, start, node.expression), async ({ state, value }) => {
    if (state.completion.kind !== "normal") return [state]
    if (isTrue(value)) return await statement(ctx, state, node.thenStatement)
    return node.elseStatement === undefined ? [state] : await statement(ctx, state, node.elseStatement)
  })

const executeTry = async (ctx: FlowContext, start: FlowState, node: ts.TryStatement): Promise<readonly FlowState[]> => {
  const attempted = await statement(ctx, start, node.tryBlock)
  const handler = node.catchClause
  const caught =
    handler === undefined
      ? attempted
      : await flatMapAsync(attempted, async (state) => {
          if (state.completion.kind !== "throw") return [state]
          const entered = event(normal(state), "catch", handler, "enter catch with the pending exception")
          const initialized = handler.variableDeclaration === undefined ? [entered] : await bind(ctx, entered, handler.variableDeclaration.name, state.completion.value)
          return await forward(initialized, async (s) => await statement(ctx, s, handler.block))
        })
  const fin = node.finallyBlock
  if (fin === undefined) return caught
  return await flatMapAsync(caught, async (state) => {
    if (state.completion.kind === "incomplete") return [state]
    const saved = state.completion
    const entered = event(normal(state), "finally", fin, `enter finally with ${saved.kind} completion`)
    return (await statement(ctx, entered, fin)).map((finished) => (finished.completion.kind === "normal" ? { ...finished, completion: saved } : finished))
  })
}

const executeSwitch = async (ctx: FlowContext, start: FlowState, node: ts.SwitchStatement): Promise<readonly FlowState[]> => {
  const { ts } = ctx.prog
  const clauses = node.caseBlock.clauses
  const defaultIndex = clauses.findIndex((clause) => ts.isDefaultClause(clause))
  const tail = async (state: FlowState, index: number): Promise<readonly FlowState[]> => {
    if (index < 0) return [state]
    return (
      await list(
        ctx,
        [state],
        clauses.slice(index).flatMap((clause) => [...clause.statements])
      )
    ).map((out) => (out.completion.kind === "break" ? normal(out) : out))
  }
  const search = async (state: FlowState, discriminant: Value, index: number): Promise<readonly FlowState[]> => {
    const clause = clauses[index]
    if (clause === undefined) return await tail(state, defaultIndex)
    if (ts.isDefaultClause(clause)) return await search(state, discriminant, index + 1)
    return await flatMapAsync(await evaluate(ctx, state, clause.expression), async (c) => {
      if (c.state.completion.kind !== "normal") return [c.state]
      return await flatMapAsync(equal(discriminant, c.value, c.state, clause.expression), async (test) => {
        if (test.state.completion.kind !== "normal") return [test.state]
        return isTrue(test.value) ? await tail(test.state, index) : await search(test.state, discriminant, index + 1)
      })
    })
  }
  return await flatMapAsync(await evaluate(ctx, start, node.expression), async (e) => (e.state.completion.kind === "normal" ? await search(e.state, e.value, 0) : [e.state]))
}

const afterIteration = async (out: FlowState, next: (state: FlowState) => readonly FlowState[] | Promise<readonly FlowState[]>): Promise<readonly FlowState[]> => {
  if (out.completion.kind === "break") return [normal(out)]
  if (out.completion.kind === "continue" || out.completion.kind === "normal") return await next(normal(out))
  return [out]
}

const executeLoop = async (ctx: FlowContext, start: FlowState, node: ts.WhileStatement | ts.DoStatement | ts.ForStatement): Promise<readonly FlowState[]> => {
  const { ts } = ctx.prog
  const guard = ts.isForStatement(node) ? node.condition : node.expression
  const increment = ts.isForStatement(node) ? node.incrementor : undefined
  const loop = async (state: FlowState, depth: number): Promise<readonly FlowState[]> => {
    const guards = ts.isDoStatement(node) && depth === 0 ? [asEval(state, lit(true))] : guard === undefined ? [asEval(state, lit(true))] : await condition(ctx, state, guard)
    return await flatMapAsync(guards, async (g) => {
      if (g.state.completion.kind !== "normal" || !isTrue(g.value)) return [g.state]
      if (depth >= MAX_LOOP_STEPS) return [stop(g.state, node, `loop exceeds ${MAX_LOOP_STEPS} iterations`)]
      return await flatMapAsync(
        await statement(ctx, g.state, node.statement),
        async (out) =>
          await afterIteration(out, async (resumed) => {
            const updated = increment === undefined ? [resumed] : (await evaluate(ctx, resumed, increment)).map((e) => e.state)
            return await forward(updated, async (s) => await loop(s, depth + 1))
          })
      )
    })
  }
  const init = ts.isForStatement(node) ? node.initializer : undefined
  const initialized =
    init === undefined ? [start] : ts.isVariableDeclarationList(init) ? await declaration(ctx, start, init) : (await evaluate(ctx, start, init)).map((e) => e.state)
  return await forward(initialized, async (state) => await loop(state, 0))
}

const forOf = async (ctx: FlowContext, start: FlowState, node: ts.ForOfStatement): Promise<readonly FlowState[]> =>
  await flatMapAsync(await evaluate(ctx, start, node.expression), async ({ state, value }) => {
    if (state.completion.kind !== "normal") return [state]
    const array = value.kind === "object" ? state.heap.get(value.id) : undefined
    if (array?.kind !== "array" || node.awaitModifier !== undefined || !ctx.prog.ts.isVariableDeclarationList(node.initializer)) {
      return [stop(state, node, "for-of iterable or binding is not modeled")]
    }
    const binding = node.initializer.declarations[0]?.name
    if (binding === undefined) return [stop(state, node, "missing for-of binding")]
    const next = async (s: FlowState, idx: number): Promise<readonly FlowState[]> => {
      if (idx >= (array.length ?? 0)) return [s]
      const initialized = await bind(ctx, s, binding, array.props.get(String(idx)) ?? UNDEFINED)
      return await flatMapAsync(
        await forward(initialized, async (at) => await statement(ctx, at, node.statement)),
        async (o) => await afterIteration(o, async (resumed) => await next(resumed, idx + 1))
      )
    }
    return await next(state, 0)
  })

const statement = async (ctx: FlowContext, start: FlowState, node: ts.Statement): Promise<readonly FlowState[]> => {
  const { ts } = ctx.prog
  const state = step(ctx, start, node)
  if (state.completion.kind !== "normal") return [state]
  if (ts.isBlock(node)) return await list(ctx, [state], node.statements)
  if (ts.isExpressionStatement(node)) return (await evaluate(ctx, state, node.expression)).map((e) => e.state)
  if (ts.isVariableStatement(node)) return await declaration(ctx, state, node.declarationList)
  if (ts.isIfStatement(node)) return await ifStatement(ctx, state, node)
  if (ts.isTryStatement(node)) return await executeTry(ctx, state, node)
  if (ts.isSwitchStatement(node)) return await executeSwitch(ctx, state, node)
  if (ts.isForOfStatement(node)) return await forOf(ctx, state, node)
  if (ts.isDoStatement(node) || ts.isWhileStatement(node) || ts.isForStatement(node)) return await executeLoop(ctx, state, node)
  if (ts.isReturnStatement(node) || ts.isThrowStatement(node)) {
    const evaluated = node.expression === undefined ? [asEval(state)] : await evaluate(ctx, state, node.expression)
    const kind = ts.isReturnStatement(node) ? "return" : "throw"
    return evaluated.map((item) => (item.state.completion.kind === "normal" ? { ...item.state, completion: { kind, value: unwrapOptional(item.value) } } : item.state))
  }
  if (ts.isBreakStatement(node) || ts.isContinueStatement(node)) {
    if (node.label !== undefined) return [stop(state, node, "labeled control transfer")]
    return [{ ...state, completion: { kind: ts.isBreakStatement(node) ? "break" : "continue" } }]
  }
  if (
    ts.isEmptyStatement(node) ||
    ts.isFunctionDeclaration(node) ||
    ts.isInterfaceDeclaration(node) ||
    ts.isTypeAliasDeclaration(node) ||
    ts.isImportDeclaration(node) ||
    ts.isExportDeclaration(node)
  )
    return [state]
  return [stop(state, node, `unsupported statement ${ts.SyntaxKind[node.kind]}`)]
}

const fnBody = async (ctx: FlowContext, start: FlowState, fn: FlowFunction, args: readonly Value[]): Promise<readonly FlowState[]> => {
  const { ts } = ctx.prog
  let initialized: readonly FlowState[] = [start]
  for (const [i, param] of fn.parameters.entries()) {
    initialized = await forward(initialized, async (state) => {
      if (param.dotDotDotToken !== undefined) return [stop(state, param, "rest parameter")]
      return await flatMapAsync(await withDefault(ctx, state, args[i] ?? UNDEFINED, param.initializer), async (v) => await bind(ctx, v.state, param.name, v.value))
    })
  }
  const body = fn.body
  if (body === undefined) return initialized.map((state) => stop(state, fn, "function has no implementation"))
  if (ts.isBlock(body)) return await forward(initialized, async (state) => await statement(ctx, state, body))
  return await forward(initialized, async (state) =>
    (await evaluate(ctx, state, body)).map((e) => (e.state.completion.kind === "normal" ? { ...e.state, completion: { kind: "return", value: unwrapOptional(e.value) } } : e.state))
  )
}

const localIds = async (ctx: FlowContext, fn: FlowFunction): Promise<ReadonlySet<string>> => {
  const { ts } = ctx.prog
  const ids = new Set<string>()
  await walkExecutable(ts, fn, async (node) => {
    if (ts.isBindingElement(node) || ts.isVariableDeclaration(node) || ts.isParameter(node)) {
      if (!ts.isIdentifier(node.name!)) return
      const id = await ctx.prog.symbolId(node.name!)
      if (id !== undefined) ids.add(id)
    }
  })
  return ids
}

export const invokeFunction = async (
  ctx: FlowContext,
  start: FlowState,
  fn: FlowFunction,
  args: readonly Value[],
  call: ts.Node,
  awaited = false
): Promise<readonly Evaluation[]> => {
  const { ts } = ctx.prog
  if (ctx.depth >= MAX_CALL_DEPTH) return [asEval(stop(start, call, "call/recursion budget reached"))]
  if (fn.asteriskToken !== undefined) return [asEval(stop(start, call, "generator invocation"))]
  const async = ts.getModifiers(fn)?.some((mod) => mod.kind === ts.SyntaxKind.AsyncKeyword) === true
  let suspends = false
  if (async)
    await walkExecutable(ts, fn, async (n) => {
      if (ts.isAwaitExpression(n)) suspends = true
    })
  if (suspends && !awaited) return [asEval(stop(start, call, "unawaited function may resume outside the current execution"))]
  const ids = await localIds(ctx, fn)
  const locals = new Map(start.bindings)
  for (const id of ids) locals.delete(id)
  return (await fnBody({ ...ctx, depth: ctx.depth + 1 }, { ...start, bindings: locals }, fn, args)).map((out) => {
    const bindings = new Map(out.bindings)
    for (const id of ids) {
      const prior = start.bindings.get(id)
      if (prior === undefined) bindings.delete(id)
      else bindings.set(id, prior)
    }
    const state = { ...out, bindings }
    const completion = state.completion
    if (completion.kind === "return") {
      if (completion.value.kind === "function") return asEval(stop(state, call, "escaping local closure"))
      const result = completion.value
      return asEval(normal(state), async && result.kind !== "promise" ? { kind: "promise", value: result, rejected: false } : result)
    }
    if (async && completion.kind === "throw") return asEval(normal(state), { kind: "promise", value: completion.value, rejected: true })
    if (async && completion.kind === "normal") return asEval(state, { kind: "promise", value: UNDEFINED, rejected: false })
    return asEval(state)
  })
}

export const executeServerEntry = async (
  prog: DataflowProgram,
  spec: ServerFlowSpec,
  run: (ctx: FlowContext, state: FlowState) => readonly FlowState[] | Promise<readonly FlowState[]>
): Promise<ServerFlow> => {
  const ctx: FlowContext = { prog, spec, depth: 0, budget: { remaining: MAX_EVALUATION_STEPS } }
  const start: FlowState = { bindings: new Map(), heap: new Map(), tests: [], events: [], completion: NORMAL, steps: 0 }
  const paths = await run(ctx, start)
  const reasons = [...new Set(paths.flatMap((p) => (p.completion.kind === "incomplete" ? [p.completion.reason] : [])))]
  return { paths, reasons }
}

export const executeServerFunction = async (prog: DataflowProgram, fn: FlowFunction | ts.SourceFile, args: readonly Value[], spec: ServerFlowSpec): Promise<ServerFlow> =>
  await executeServerEntry(prog, spec, async (ctx, start) => (prog.ts.isSourceFile(fn) ? await list(ctx, [start], fn.statements) : await fnBody(ctx, start, fn, args)))
