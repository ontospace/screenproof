import { flatMapAsync } from "../../lang/ts/async"
import type { Expression, ForInStatement, ForOfStatement, Node, Statement, SwitchStatement, VariableDeclarationList } from "../../lang/ts"
import { literal } from "../hydration/terms"
import type { Execution } from "./execution-types"
import { bounded, done, modelGap, opaque, path, scalar, select, UNDEFINED, type Path, type State, type Value } from "./model"
import { strictEqual, truth } from "./operators"
import { bindPattern, readArray, writeName } from "./properties"

export type Completion =
  | { readonly kind: "next" | "stop" }
  | { readonly kind: "return" | "throw"; readonly value: Value }
  | { readonly kind: "break" | "continue"; readonly label?: string }

const NEXT: Completion = { kind: "next" }
const proceed = async (state: State): Promise<Path<Completion>[]> => done(state, NEXT)
const complete = (entry: Path): Path<Completion> => path(entry.state, entry.value.kind === "throw" ? { kind: "throw", value: entry.value } : NEXT)

const stop = (ex: Execution, state: State, node: Node, reason: string): Path<Completion>[] => {
  modelGap(ex.model, node, reason, state)
  return done(state, { kind: "stop" })
}

const declarations = async (ex: Execution, state: State, list: VariableDeclarationList): Promise<Path<Completion>[]> => {
  const { ts } = ex.model.program
  if (ts.NodeFlags.Using !== undefined && (list.flags & ts.NodeFlags.Using) !== 0) return stop(ex, state, list, "A using declaration has unsupported disposal effects.")
  let paths = await proceed(state)
  for (const declaration of list.declarations) {
    paths = bounded(
      ex.model,
      declaration,
      await flatMapAsync(paths, async (prior) => {
        if (prior.value.kind !== "next") return [prior]
        const initializers = declaration.initializer ? await ex.evaluate(prior.state, declaration.initializer) : done(prior.state, UNDEFINED)
        return await flatMapAsync(initializers, async (entry) => (await bindPattern(ex, entry.state, declaration.name, entry.value)).map(complete))
      })
    )
  }
  return paths
}

const condition = async (
  ex: Execution,
  state: State,
  expression: Expression,
  yes: (state: State) => Path<Completion>[] | Promise<Path<Completion>[]>,
  no: (state: State) => Path<Completion>[] | Promise<Path<Completion>[]>
): Promise<Path<Completion>[]> =>
  await flatMapAsync(await ex.evaluate(state, expression), async (test) => (test.value.kind === "throw" ? [complete(test)] : await select(test.state, truth(test.value), yes, no)))

const matches = (completion: Completion, kind: "break" | "continue", label: string | undefined): boolean =>
  completion.kind === kind && (completion.label === undefined || completion.label === label)

const loop = async (
  ex: Execution,
  start: Path<Completion>[],
  node: Statement,
  body: Statement,
  guard: Expression | undefined,
  increment: Expression | undefined,
  post: boolean,
  label?: string
): Promise<Path<Completion>[]> => {
  let active = start
  let finished: Path<Completion>[] = []
  const lowerBody = async (state: State): Promise<Path<Completion>[]> => await statement(ex, state, body)
  for (let step = 0; step < 64 && active.length > 0; step++) {
    const entered = bounded(
      ex.model,
      node,
      await flatMapAsync(active, async (entry) => {
        if (entry.value.kind !== "next") return [entry]
        return guard && !post
          ? await condition(ex, entry.state, guard, lowerBody, async (no) => {
              finished.push(path(no, NEXT))
              return []
            })
          : await lowerBody(entry.state)
      })
    )
    active = bounded(
      ex.model,
      node,
      await flatMapAsync(entered, async (entry) => {
        if (matches(entry.value, "break", label)) {
          finished.push(path(entry.state, NEXT))
          return []
        }
        if (entry.value.kind !== "next" && !matches(entry.value, "continue", label)) {
          finished.push(entry)
          return []
        }
        if (guard && post)
          return await condition(ex, entry.state, guard, proceed, async (no) => {
            finished.push(path(no, NEXT))
            return []
          })
        return increment ? (await ex.evaluate(entry.state, increment)).map(complete) : await proceed(entry.state)
      })
    )
    finished = bounded(ex.model, node, finished)
  }
  for (const entry of active) {
    if (entry.value.kind === "next") finished.push(...stop(ex, entry.state, node, "Execution exceeded the 64-iteration loop bound."))
    else finished.push(entry)
  }
  return bounded(ex.model, node, finished)
}

const finiteIteration = async (ex: Execution, state: State, node: ForOfStatement | ForInStatement, label?: string): Promise<Path<Completion>[]> => {
  const { ts } = ex.model.program
  if (ts.isForOfStatement(node) && node.awaitModifier) return stop(ex, state, node, "Async iteration has no synchronous execution model.")
  return await flatMapAsync(await ex.evaluate(state, node.expression), async (entry) => {
    if (entry.value.kind === "throw") return [complete(entry)]
    let values = ts.isForOfStatement(node) ? readArray(entry.state, entry.value) : undefined
    if (ts.isForInStatement(node) && entry.value.kind === "record") {
      const props = entry.state.heap.get(entry.value.id)
      if (props && !props.open) values = Object.keys(Object.fromEntries(props.fields)).map((name) => scalar(literal(name)))
    }
    if (!values || values.length > 64) return stop(ex, entry.state, node, "Iteration requires a known record or array with at most 64 entries.")
    let active = await proceed(entry.state)
    const finished: Path<Completion>[] = []
    for (const value of values) {
      active = bounded(
        ex.model,
        node,
        await flatMapAsync(active, async (prior) => {
          if (prior.value.kind !== "next") return [prior]
          const initializer = node.initializer
          const bound = ts.isVariableDeclarationList(initializer)
            ? initializer.declarations[0]
              ? await bindPattern(ex, prior.state, initializer.declarations[0].name, value)
              : []
            : [await writeName(ex, prior.state, initializer, value)]
          return (await flatMapAsync(bound, async (item) => (item.value.kind === "throw" ? [complete(item)] : await statement(ex, item.state, node.statement)))).flatMap((end) => {
            if (matches(end.value, "break", label)) {
              finished.push(path(end.state, NEXT))
              return []
            }
            return [matches(end.value, "continue", label) ? path(end.state, NEXT) : end]
          })
        })
      )
    }
    return bounded(ex.model, node, [...finished, ...active])
  })
}

const switchCompletion = async (ex: Execution, state: State, node: SwitchStatement): Promise<Path<Completion>[]> => {
  const { ts } = ex.model.program
  const clauses = node.caseBlock.clauses
  return await flatMapAsync(await ex.evaluate(state, node.expression), async (test) => {
    if (test.value.kind === "throw") return [complete(test)]
    let rest = [test.state]
    let otherwise = -1
    const matching: Path<number>[] = []
    const errors: Path<Completion>[] = []
    for (const [i, clause] of clauses.entries()) {
      if (ts.isDefaultClause(clause)) {
        otherwise = i
        continue
      }
      rest = await flatMapAsync(
        rest,
        async (prior) =>
          await flatMapAsync(await ex.evaluate(prior, clause.expression), async (entry) => {
            if (entry.value.kind === "throw") {
              errors.push(complete(entry))
              return []
            }
            return (
              await select(
                entry.state,
                strictEqual(test.value, entry.value),
                async (yes) => {
                  matching.push(path(yes, i))
                  return []
                },
                async (no) => done(no, no)
              )
            ).map(({ value }) => value)
          })
      )
      if (rest.length + matching.length > ex.model.maxPaths) return stop(ex, state, node, "Switch evaluation exceeded the path bound.")
    }
    return bounded(ex.model, node, [
      ...errors,
      ...(await flatMapAsync([...matching, ...rest.map((remaining) => path(remaining, otherwise))], async (entry) =>
        entry.value < 0
          ? await proceed(entry.state)
          : (
              await statements(
                ex,
                entry.state,
                clauses.slice(entry.value).flatMap((clause) => [...clause.statements])
              )
            ).map((result) => (result.value.kind === "break" && result.value.label === undefined ? path(result.state, NEXT) : result))
      )),
    ])
  })
}

export const statement = async (ex: Execution, state: State, node: Statement, label?: string): Promise<Path<Completion>[]> => {
  const { ts } = ex.model.program
  const k = ts.SyntaxKind
  if (ts.isBlock(node)) return await statements(ex, state, node.statements)
  if (ts.isVariableStatement(node)) {
    if (ts.getModifiers(node)?.some((modifier) => modifier.kind === k.DeclareKeyword)) return await proceed(state)
    return await declarations(ex, state, node.declarationList)
  }
  if (ts.isExpressionStatement(node)) return (await ex.evaluate(state, node.expression)).map(complete)
  if (ts.isReturnStatement(node) || ts.isThrowStatement(node)) {
    const values = node.expression ? await ex.evaluate(state, node.expression) : done(state, UNDEFINED)
    return values.map((entry) => path(entry.state, { kind: entry.value.kind === "throw" || ts.isThrowStatement(node) ? "throw" : "return", value: entry.value }))
  }
  if (ts.isIfStatement(node))
    return await condition(
      ex,
      state,
      node.expression,
      async (yes) => await statement(ex, yes, node.thenStatement),
      async (no) => (node.elseStatement ? await statement(ex, no, node.elseStatement) : await proceed(no))
    )
  if (ts.isWhileStatement(node) || ts.isDoStatement(node))
    return await loop(ex, await proceed(state), node, node.statement, node.expression, undefined, ts.isDoStatement(node), label)
  if (ts.isForStatement(node)) {
    const setup = node.initializer
    const initial = !setup ? await proceed(state) : ts.isVariableDeclarationList(setup) ? await declarations(ex, state, setup) : (await ex.evaluate(state, setup)).map(complete)
    return await loop(ex, initial, node, node.statement, node.condition, node.incrementor, false, label)
  }
  if (ts.isForInStatement(node) || ts.isForOfStatement(node)) return await finiteIteration(ex, state, node, label)
  if (ts.isSwitchStatement(node)) return await switchCompletion(ex, state, node)
  if (ts.isBreakStatement(node) || ts.isContinueStatement(node))
    return done(state, { kind: ts.isBreakStatement(node) ? "break" : "continue", ...(node.label ? { label: node.label.text } : {}) })
  if (ts.isLabeledStatement(node))
    return (await statement(ex, state, node.statement, node.label.text)).map((end) =>
      end.value.kind === "break" && end.value.label === node.label.text ? path(end.state, NEXT) : end
    )
  if (ts.isTryStatement(node)) {
    const start = await statements(ex, state, node.tryBlock.statements)
    const catcher = node.catchClause
    const afterCatch = !catcher
      ? start
      : await flatMapAsync(start, async (result) => {
          if (result.value.kind !== "throw") return [result]
          const error = result.value.value.kind === "throw" ? opaque(result.value.value.reason) : result.value.value
          const bound = catcher.variableDeclaration ? await bindPattern(ex, result.state, catcher.variableDeclaration.name, error) : done(result.state, UNDEFINED)
          return await flatMapAsync(bound, async (entry) => (entry.value.kind === "throw" ? [complete(entry)] : await statements(ex, entry.state, catcher.block.statements)))
        })
    const final = node.finallyBlock
    return !final
      ? afterCatch
      : bounded(
          ex.model,
          node,
          await flatMapAsync(afterCatch, async (result) =>
            result.value.kind === "stop"
              ? [result]
              : (await statements(ex, result.state, final.statements)).map((cleanup) => (cleanup.value.kind === "next" ? path(cleanup.state, result.value) : cleanup))
          )
        )
  }
  if (
    ts.isFunctionDeclaration(node) ||
    ts.isInterfaceDeclaration(node) ||
    ts.isTypeAliasDeclaration(node) ||
    ts.isImportDeclaration(node) ||
    ts.isImportEqualsDeclaration(node) ||
    ts.isExportDeclaration(node) ||
    node.kind === k.EmptyStatement ||
    node.kind === k.DebuggerStatement
  )
    return await proceed(state)
  return stop(ex, state, node, `Statement ${k[node.kind]} has no execution model.`)
}

export const statements = async (ex: Execution, state: State, nodes: readonly Statement[]): Promise<Path<Completion>[]> => {
  let paths = await proceed(state)
  for (const node of nodes)
    paths = bounded(ex.model, node, await flatMapAsync(paths, async (entry) => (entry.value.kind === "next" ? await statement(ex, entry.state, node) : [entry])))
  return paths
}
