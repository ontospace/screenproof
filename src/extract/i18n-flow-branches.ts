import { flatMapAsync, mapAsync } from "../lang/ts/async"
import type * as ts from "../lang/ts"
import { evaluate } from "./i18n-expressions"
import { assignmentPattern, bindPattern } from "./i18n-objects"
import { childScope, completion, executeDeclarations, executeList } from "./i18n-flow"
import { assume, budget, cap, concrete, hasKind, listOf, markOpen, opaque, strictEqual, type Completion, type Context, type State, type Value } from "./i18n-model"

const MAX_LOOP_ITERATIONS = 128
type Execute = (ctx: Context, state: State, statement: ts.Statement) => Promise<Completion[]>

export const executeTry = async (ctx: Context, state: State, statement: ts.TryStatement, execute: Execute): Promise<Completion[]> => {
  const thrownAware = statement.catchClause ? { ...ctx, catchUnknown: true } : ctx
  const body = await execute(thrownAware, state, statement.tryBlock)
  const caught = await flatMapAsync(body, async (row) => {
    if (row.kind !== "throw" || !statement.catchClause) return [row]
    const scope = childScope(ctx)
    const part = statement.catchClause
    const states = part.variableDeclaration ? await bindPattern(scope, row.state, part.variableDeclaration.name, row.value) : [row]
    return await flatMapAsync(states, async (entry) => (entry.thrown ? [completion(entry.state, "throw", entry.value)] : await execute(scope, entry.state, part.block)))
  })
  if (!statement.finallyBlock) return cap(ctx, statement, caught)
  return cap(
    ctx,
    statement,
    await flatMapAsync(caught, async (row) =>
      (await execute(ctx, row.state, statement.finallyBlock!)).map((final) => (final.kind === "next" ? { ...row, state: final.state } : final))
    )
  )
}

export const executeSwitch = async (ctx: Context, state: State, statement: ts.SwitchStatement): Promise<Completion[]> => {
  const { ts: api } = ctx.execution.program
  const clauses = statement.caseBlock.clauses
  const scope = childScope(ctx)
  const results: Completion[] = []
  for (const match of await evaluate(ctx, state, statement.expression)) {
    if (match.thrown) {
      results.push(completion(match.state, "throw", match.value))
      continue
    }
    let pending = [match.state]
    const selected: { state: State; index: number }[] = []
    let defaultIndex = clauses.length
    for (const [index, clause] of clauses.entries()) {
      if (api.isDefaultClause(clause)) {
        defaultIndex = index
        continue
      }
      const remaining: State[] = []
      for (const candidate of pending) {
        for (const key of await evaluate(scope, candidate, clause.expression)) {
          if (key.thrown) {
            results.push(completion(key.state, "throw", key.value))
            continue
          }
          const equal = strictEqual(key.state, match.value, key.value)
          for (const outcome of assume(scope, key.state, equal, true, clause.expression)) selected.push({ state: outcome, index })
          remaining.push(...assume(scope, key.state, equal, false, clause.expression))
        }
      }
      pending = cap(scope, clause, remaining)
    }
    for (const last of pending) selected.push({ state: last, index: defaultIndex })
    for (const entry of cap(scope, statement, selected)) {
      const fallthrough = clauses.slice(entry.index).flatMap((clause) => [...clause.statements])
      results.push(...(await executeList(scope, entry.state, fallthrough)).map((row) => (row.kind === "break" && row.label === undefined ? completion(row.state) : row)))
    }
  }
  return cap(scope, statement, results)
}

const canContinue = (row: Completion, label?: string): boolean => row.kind === "next" || (row.kind === "continue" && (row.label === undefined || row.label === label))

const consumeBreak = (row: Completion, label?: string): Completion => (row.kind === "break" && (row.label === undefined || row.label === label) ? completion(row.state) : row)

const checkLoopCondition = async (ctx: Context, state: State, guard?: ts.Expression): Promise<{ run: State[]; exit: Completion[] }> => {
  const run: State[] = []
  const exit: Completion[] = []
  if (!guard) return { run: [state], exit }
  for (const value of await evaluate(ctx, state, guard)) {
    if (value.thrown) {
      exit.push(completion(value.state, "throw", value.value))
      continue
    }
    run.push(...assume(ctx, value.state, value.value, true, guard))
    exit.push(...assume(ctx, value.state, value.value, false, guard).map((branch) => completion(branch)))
  }
  return { run, exit }
}

const cloneLoopScope = (ctx: Context, state: State): Context => {
  const cells = new Map(
    [...ctx.env.cells].map(([symbol, before]) => {
      const after = ctx.execution.nextId++
      if (state.cells.has(before)) state.cells.set(after, state.cells.get(before))
      return [symbol, after]
    })
  )
  return { ...ctx, env: { ...ctx.env, cells } }
}

const countedLoop = async (
  original: Context,
  state: State,
  loop: ts.ForStatement | ts.WhileStatement | ts.DoStatement,
  execute: Execute,
  label?: string
): Promise<Completion[]> => {
  const { ts: api } = original.execution.program
  const scoped = api.isForStatement(loop) ? childScope(original) : original
  const initializer = api.isForStatement(loop) ? loop.initializer : undefined
  const declarations = initializer && api.isVariableDeclarationList(initializer) ? initializer : undefined
  const perIterationScope = declarations && (declarations.flags & api.NodeFlags.BlockScoped) !== 0
  const initialized = declarations
    ? await executeDeclarations(scoped, state, declarations)
    : initializer && !api.isVariableDeclarationList(initializer)
      ? (await evaluate(scoped, state, initializer)).map((row) => completion(row.state, row.thrown ? "throw" : "next", row.value))
      : [completion(state)]
  let active = initialized.filter((row) => row.kind === "next").map((row) => ({ ctx: scoped, state: row.state }))
  const exits = initialized.filter((row) => row.kind !== "next")
  const guard = api.isForStatement(loop) ? loop.condition : loop.expression
  const increment = api.isForStatement(loop) ? loop.incrementor : undefined
  for (let iteration = 0; active.length && iteration < MAX_LOOP_ITERATIONS; iteration++) {
    if (!budget(scoped, loop)) return exits
    const continuations: { ctx: Context; state: State }[] = []
    for (const path of active) {
      const next = api.isDoStatement(loop) && iteration === 0 ? { run: [path.state], exit: [] } : await checkLoopCondition(path.ctx, path.state, guard)
      exits.push(...next.exit)
      for (const start of next.run) {
        for (const row of await execute(path.ctx, start, loop.statement)) {
          if (!canContinue(row, label)) {
            exits.push(consumeBreak(row, label))
            continue
          }
          const ctx = perIterationScope ? cloneLoopScope(path.ctx, row.state) : path.ctx
          if (increment) {
            for (const updated of await evaluate(ctx, row.state, increment)) {
              if (updated.thrown) exits.push(completion(updated.state, "throw", updated.value))
              else continuations.push({ ctx, state: updated.state })
            }
          } else continuations.push({ ctx, state: row.state })
        }
      }
    }
    active = cap(scoped, loop, continuations)
  }
  if (active.length) {
    const remaining = await mapAsync(active, async (path) => await checkLoopCondition(path.ctx, path.state, guard))
    exits.push(...remaining.flatMap((check) => check.exit))
    const stillRunning = remaining.some((check) => check.run.length > 0)
    if (stillRunning) markOpen(scoped, loop, `Loop may exceed ${MAX_LOOP_ITERATIONS} iterations in the translation model.`)
  }
  return cap(scoped, loop, exits)
}

const enumerate = (ctx: Context, state: State, loop: ts.ForOfStatement | ts.ForInStatement, input: Value): Value[] | undefined => {
  const { ts: api } = ctx.execution.program
  if (api.isForOfStatement(loop)) {
    if (loop.awaitModifier) return undefined
    const value = concrete(state, input)
    if (hasKind(value, "ref")) {
      const collection = state.heap.get(value.id)?.collection
      if (collection) return [...collection.values]
    }
    return typeof value === "string" ? [...value] : listOf(state, value)
  }
  if (input === undefined || input === null) return []
  if (!hasKind(input, "ref")) return typeof input === "string" ? Object.keys(input) : undefined
  const data = state.heap.get(input.id)
  return data && !data.open ? Object.keys(Object.fromEntries(data.fields)) : undefined
}

const iterationRow = async (ctx: Context, state: State, loop: ts.ForOfStatement | ts.ForInStatement, value: Value): Promise<Completion[]> => {
  const { ts: api } = ctx.execution.program
  if (api.isVariableDeclarationList(loop.initializer)) {
    const binding = loop.initializer.declarations[0]
    if (!binding) return [completion(state)]
    return (await bindPattern(ctx, state, binding.name, value, (loop.initializer.flags & api.NodeFlags.BlockScoped) === 0)).map((row) =>
      completion(row.state, row.thrown ? "throw" : "next", row.value)
    )
  }
  return (await assignmentPattern(ctx, state, loop.initializer, value)).map((row) => completion(row.state, row.thrown ? "throw" : "next", row.value))
}

const collectionLoop = async (ctx: Context, state: State, loop: ts.ForOfStatement | ts.ForInStatement, execute: Execute, label?: string): Promise<Completion[]> => {
  const { ts: api } = ctx.execution.program
  const result: Completion[] = []
  for (const item of await evaluate(ctx, state, loop.expression)) {
    if (item.thrown) {
      result.push(completion(item.state, "throw", item.value))
      continue
    }
    const initial = enumerate(ctx, item.state, loop, item.value)
    if (!initial) {
      markOpen(ctx, loop, "Loop iterable is outside the finite translation data-flow model.")
      continue
    }
    const originalCollection = hasKind(item.value, "ref") ? item.state.heap.get(item.value.id)?.collection : undefined
    let active = [item.state]
    for (let index = 0; active.length && index < MAX_LOOP_ITERATIONS; index++) {
      const continuing: State[] = []
      for (const next of active) {
        if (originalCollection && hasKind(item.value, "ref") && next.heap.get(item.value.id)?.collection !== originalCollection) {
          markOpen(ctx, loop, "Set iteration was interrupted by an update to the iterated collection.")
          continue
        }
        const live = api.isForOfStatement(loop) ? enumerate(ctx, next, loop, item.value) : initial
        if (!live) {
          markOpen(ctx, loop, "Loop iterable mutated outside the modeled heap.")
          continue
        }
        if (index >= live.length) {
          result.push(completion(next))
          continue
        }
        const scope = childScope(ctx)
        const selected = live[index]
        if (api.isForInStatement(loop) && hasKind(item.value, "ref") && typeof selected === "string" && !next.heap.get(item.value.id)?.fields.has(selected)) {
          continuing.push(next)
          continue
        }
        for (const assigned of await iterationRow(scope, next, loop, selected)) {
          const outcomes = assigned.kind === "next" ? await execute(scope, assigned.state, loop.statement) : [assigned]
          for (const row of outcomes) {
            if (canContinue(row, label)) continuing.push(row.state)
            else result.push(consumeBreak(row, label))
          }
        }
      }
      active = cap(ctx, loop, continuing)
    }
    for (const remaining of active) {
      const live = api.isForOfStatement(loop) ? enumerate(ctx, remaining, loop, item.value) : initial
      if (live && live.length <= MAX_LOOP_ITERATIONS) result.push(completion(remaining))
      else markOpen(ctx, loop, `Loop may exceed ${MAX_LOOP_ITERATIONS} iterations in the translation model.`)
    }
  }
  return cap(ctx, loop, result)
}

export const executeLoop = async (ctx: Context, state: State, loop: ts.IterationStatement, execute: Execute, label?: string): Promise<Completion[]> => {
  const { ts: api } = ctx.execution.program
  if (api.isForInStatement(loop) || api.isForOfStatement(loop)) return await collectionLoop(ctx, state, loop, execute, label)
  if (api.isForStatement(loop) || api.isWhileStatement(loop) || api.isDoStatement(loop)) return await countedLoop(ctx, state, loop, execute, label)
  markOpen(ctx, loop, "Loop form is outside the translation model.")
  return [completion(state, "next", opaque("unmodeled loop completion"))]
}
