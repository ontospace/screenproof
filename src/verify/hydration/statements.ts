import { flatMapAsync } from "../../lang/ts/async"
import type { Expression, ForStatement, Node, Statement, SwitchStatement, VariableDeclarationList, WhileStatement } from "../../lang/ts"
import type { Execution } from "./execute"
import { branch, cap, expandPaths, isError, opaque, select, sourceSite, UNDEFINED, type Branch, type RenderState, type Value } from "./render-ir"
import { arrayItems, conditionOf, jsEqual, materialize } from "./render-values"

type Completion = { readonly kind: "next" } | { readonly kind: "return" | "throw"; readonly value: Value } | { readonly kind: "break" | "continue"; readonly label?: string }

const NEXT: Completion = { kind: "next" }
const follow = (state: RenderState): Branch<Completion> => branch(state, NEXT)
const complete = (r: Branch<Value>): Branch<Completion> => (isError(r.value) ? branch(r.state, { kind: "throw", value: r.value }) : follow(r.state))

const declarations = async (ex: Execution, state: RenderState, list: VariableDeclarationList): Promise<Branch<Completion>[]> => {
  let paths = [follow(state)]
  for (const declaration of list.declarations) {
    paths = await expandPaths(ex.ctx, list, paths, async (path) => {
      if (path.value.kind !== "next") return [path]
      const initialized = declaration.initializer ? await ex.evaluate(path.state, declaration.initializer) : [branch(path.state, UNDEFINED)]
      return await flatMapAsync(initialized, async (entry) => (await ex.bind(entry.state, declaration.name, entry.value)).map(complete))
    })
  }
  return paths
}

const unknown = (state: RenderState, at: Node, reason: string): Branch<Completion> => branch(state, { kind: "return", value: opaque(at, reason) })

const guarded = async (
  ex: Execution,
  state: RenderState,
  guard: Expression,
  onTrue: (state: RenderState) => readonly Branch<Completion>[] | Promise<readonly Branch<Completion>[]>,
  onFalse: (state: RenderState) => readonly Branch<Completion>[] | Promise<readonly Branch<Completion>[]>
): Promise<Branch<Completion>[]> =>
  await flatMapAsync(await ex.evaluate(state, guard), async (test) => {
    if (isError(test.value)) return [complete(test)]
    const predicate = conditionOf(test.value)
    if (predicate === undefined) return [unknown(test.state, guard, "Cannot lower the runtime branch condition.")]
    return await select(test.state, predicate, onTrue, onFalse)
  })

const forLoop = async (ex: Execution, state: RenderState, stmt: ForStatement | WhileStatement, label?: string): Promise<Branch<Completion>[]> => {
  const { ts } = ex.ctx.program
  const isFor = ts.isForStatement(stmt)
  const condition = isFor ? stmt.condition : stmt.expression
  const initialize = isFor && stmt.initializer
  const start = !initialize
    ? [follow(state)]
    : ts.isVariableDeclarationList(initialize)
      ? await declarations(ex, state, initialize)
      : (await ex.evaluate(state, initialize)).map(complete)
  let active = start
  const exits: Branch<Completion>[] = []
  for (let step = 0; step < 96 && active.length; step++) {
    const run = async (current: RenderState): Promise<Branch<Completion>[]> => await executeStatement(ex, current, stmt.statement)
    const entered = cap(
      ex.ctx,
      stmt,
      await flatMapAsync(active, async (current) => {
        if (current.value.kind !== "next") {
          exits.push(current)
          return []
        }
        if (!condition) return await run(current.state)
        return await guarded(ex, current.state, condition, run, async (end) => {
          exits.push(follow(end))
          return []
        })
      })
    )
    active = cap(
      ex.ctx,
      stmt,
      await flatMapAsync(entered, async (completed) => {
        const c = completed.value
        if (c.kind === "break" && (c.label === undefined || c.label === label)) {
          exits.push(follow(completed.state))
          return []
        }
        if (c.kind !== "next" && !(c.kind === "continue" && (c.label === undefined || c.label === label))) {
          exits.push(completed)
          return []
        }
        return isFor && stmt.incrementor ? (await ex.evaluate(completed.state, stmt.incrementor)).map(complete) : [follow(completed.state)]
      })
    )
    // Exits precede all future iterations. Once the retained prefix
    // overflows, no later path can change it.
    if (exits.length > ex.ctx.maxPaths) return cap(ex.ctx, stmt, exits)
  }
  return cap(ex.ctx, stmt, [...exits, ...active.map((entry) => unknown(entry.state, stmt, "Loop needs more than 96 modeled iterations."))])
}

const switchStatement = async (ex: Execution, state: RenderState, statement: SwitchStatement): Promise<Branch<Completion>[]> => {
  const { ts } = ex.ctx.program
  const clauses = statement.caseBlock.clauses
  return await flatMapAsync(await ex.evaluate(state, statement.expression), async (test) => {
    if (isError(test.value)) return [complete(test)]
    const starts: Branch<number>[] = []
    const invalid: Branch<Completion>[] = []
    let active = [test.state]
    let defaultIndex = -1
    for (const [i, clause] of clauses.entries()) {
      if (ts.isDefaultClause(clause)) {
        defaultIndex = i
        continue
      }
      active = await flatMapAsync(
        active,
        async (candidate) =>
          await flatMapAsync(await ex.evaluate(candidate, clause.expression), async (key) => {
            if (isError(key.value)) {
              invalid.push(complete(key))
              return []
            }
            const same = jsEqual(test.value, key.value)
            if (!same) {
              invalid.push(unknown(key.state, clause, "Cannot model strict equality in switch case."))
              return []
            }
            return (
              await select<RenderState>(
                key.state,
                same,
                async (match) => {
                  starts.push(branch(match, i))
                  return []
                },
                async (no) => [branch(no, no)]
              )
            ).map((no) => no.state)
          })
      )
    }
    const fallthrough = await flatMapAsync([...starts, ...active.map((other) => branch(other, defaultIndex))], async (entry) =>
      entry.value === -1
        ? [follow(entry.state)]
        : (
            await executeStatements(
              ex,
              entry.state,
              clauses.slice(entry.value).flatMap((clause) => [...clause.statements])
            )
          ).map((end) => (end.value.kind === "break" && !end.value.label ? follow(end.state) : end))
    )
    return cap(ex.ctx, statement, [...invalid, ...fallthrough])
  })
}

const executeStatement = async (ex: Execution, state: RenderState, stmt: Statement, label?: string): Promise<Branch<Completion>[]> => {
  const { ts } = ex.ctx.program
  const k = ts.SyntaxKind
  if (ts.isBlock(stmt)) return await executeStatements(ex, state, stmt.statements)
  if (ts.isVariableStatement(stmt)) return await declarations(ex, state, stmt.declarationList)
  if (ts.isExpressionStatement(stmt)) return (await ex.evaluate(state, stmt.expression)).map(complete)
  if (ts.isReturnStatement(stmt) || ts.isThrowStatement(stmt)) {
    const results = stmt.expression ? await ex.evaluate(state, stmt.expression) : [branch(state, UNDEFINED)]
    return results.map((entry) => {
      if (isError(entry.value)) return branch(entry.state, { kind: "throw", value: entry.value })
      if (!ts.isThrowStatement(stmt)) return branch(entry.state, { kind: "return", value: entry.value })
      return branch(entry.state, { kind: "throw", value: { tag: "error", site: sourceSite(stmt), message: "A reachable throw terminates this render." } })
    })
  }
  if (ts.isIfStatement(stmt)) {
    return await guarded(
      ex,
      state,
      stmt.expression,
      async (yes) => await executeStatement(ex, yes, stmt.thenStatement),
      async (no) => (stmt.elseStatement ? await executeStatement(ex, no, stmt.elseStatement) : [follow(no)])
    )
  }
  if (ts.isSwitchStatement(stmt)) return await switchStatement(ex, state, stmt)
  if (ts.isForStatement(stmt) || ts.isWhileStatement(stmt)) return await forLoop(ex, state, stmt, label)
  if (ts.isForOfStatement(stmt) && !stmt.awaitModifier) {
    const initializer = stmt.initializer
    return await flatMapAsync(await ex.evaluate(state, stmt.expression), async (array) => {
      if (isError(array.value)) return [complete(array)]
      if (array.value.tag !== "array" || arrayItems(array.state, array.value).length > 96)
        return [unknown(array.state, stmt, "for-of needs a finite array with at most 96 modeled items.")]
      let active = [follow(array.state)]
      const breaks: Branch<Completion>[] = []
      for (const item of arrayItems(array.state, array.value)) {
        active = cap(
          ex.ctx,
          stmt,
          await flatMapAsync(active, async (path) => {
            if (path.value.kind !== "next") return [path]
            return await flatMapAsync(await materialize(ex.ctx, path.state, item ?? UNDEFINED, stmt), async (read) => {
              const initialized =
                ts.isVariableDeclarationList(initializer) && initializer.declarations[0]
                  ? await ex.bind(read.state, initializer.declarations[0].name, read.value)
                  : ts.isVariableDeclarationList(initializer)
                    ? [branch(read.state, opaque(stmt, "Missing for-of declaration."))]
                    : await ex.assign(read.state, initializer, read.value)
              return (
                await flatMapAsync(initialized, async (value) => (isError(value.value) ? [complete(value)] : await executeStatement(ex, value.state, stmt.statement)))
              ).flatMap((end) => {
                const c = end.value
                if (c.kind === "break" && (c.label === undefined || c.label === label)) {
                  breaks.push(follow(end.state))
                  return []
                }
                return [c.kind === "continue" && (c.label === undefined || c.label === label) ? follow(end.state) : end]
              })
            })
          })
        )
      }
      return cap(ex.ctx, stmt, [...breaks, ...active])
    })
  }
  if (ts.isBreakStatement(stmt) || ts.isContinueStatement(stmt)) {
    return [branch(state, { kind: ts.isBreakStatement(stmt) ? "break" : "continue", ...(stmt.label ? { label: stmt.label.text } : {}) })]
  }
  if (ts.isLabeledStatement(stmt)) {
    return (await executeStatement(ex, state, stmt.statement, stmt.label.text)).map((end) =>
      end.value.kind === "break" && end.value.label === stmt.label.text ? follow(end.state) : end
    )
  }
  if (ts.isTryStatement(stmt)) {
    const didTry = await executeStatements(ex, state, stmt.tryBlock.statements)
    const catcher = stmt.catchClause
    const results = catcher
      ? await flatMapAsync(didTry, async (result) => {
          if (result.value.kind !== "throw") return [result]
          const bound = catcher.variableDeclaration
            ? await ex.bind(result.state, catcher.variableDeclaration.name, opaque(catcher, "Runtime exception payload is outside the render model."))
            : [branch(result.state, UNDEFINED)]
          return await flatMapAsync(bound, async (entry) => await executeStatements(ex, entry.state, catcher.block.statements))
        })
      : didTry
    const cleanup = stmt.finallyBlock
    if (!cleanup) return results
    return cap(
      ex.ctx,
      stmt,
      await flatMapAsync(results, async (before) =>
        (await executeStatements(ex, before.state, cleanup.statements)).map((after) => (after.value.kind === "next" ? branch(after.state, before.value) : after))
      )
    )
  }
  if (ts.isFunctionDeclaration(stmt) || ts.isTypeAliasDeclaration(stmt) || ts.isInterfaceDeclaration(stmt) || stmt.kind === k.EmptyStatement) return [follow(state)]
  return [unknown(state, stmt, `Render statement has no execution model: ${k[stmt.kind]}.`)]
}

export const executeStatements = async (ex: Execution, state: RenderState, statements: readonly Statement[]): Promise<Branch<Completion>[]> => {
  let paths = [follow(state)]
  for (const statement of statements) {
    paths = await expandPaths(ex.ctx, statement, paths, async (path) => (path.value.kind === "next" ? await executeStatement(ex, path.state, statement) : [path]))
  }
  return paths
}
