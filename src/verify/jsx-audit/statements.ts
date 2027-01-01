import type { Expression, ForInStatement, ForOfStatement, Node, Statement, SwitchStatement, VariableDeclarationList } from "typescript"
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
const proceed = (state: State): Path<Completion>[] => done(state, NEXT)
const complete = (entry: Path): Path<Completion> => path(entry.state, entry.value.kind === "throw" ? { kind: "throw", value: entry.value } : NEXT)

const stop = (ex: Execution, state: State, node: Node, reason: string): Path<Completion>[] => {
  modelGap(ex.model, node, reason, state)
  return done(state, { kind: "stop" })
}

const declarations = (ex: Execution, state: State, list: VariableDeclarationList): Path<Completion>[] => {
  const { ts } = ex.model.program
  if (ts.NodeFlags.Using !== undefined && (list.flags & ts.NodeFlags.Using) !== 0) return stop(ex, state, list, "A using declaration has unsupported disposal effects.")
  let paths = proceed(state)
  for (const declaration of list.declarations) {
    paths = bounded(
      ex.model,
      declaration,
      paths.flatMap((prior) => {
        if (prior.value.kind !== "next") return [prior]
        const initializers = declaration.initializer ? ex.evaluate(prior.state, declaration.initializer) : done(prior.state, UNDEFINED)
        return initializers.flatMap((entry) => bindPattern(ex, entry.state, declaration.name, entry.value).map(complete))
      })
    )
  }
  return paths
}

const condition = (ex: Execution, state: State, expression: Expression, yes: (state: State) => Path<Completion>[], no: (state: State) => Path<Completion>[]): Path<Completion>[] =>
  ex.evaluate(state, expression).flatMap((test) => (test.value.kind === "throw" ? [complete(test)] : select(test.state, truth(test.value), yes, no)))

const matches = (completion: Completion, kind: "break" | "continue", label: string | undefined): boolean =>
  completion.kind === kind && (completion.label === undefined || completion.label === label)

const loop = (
  ex: Execution,
  start: Path<Completion>[],
  node: Statement,
  body: Statement,
  guard: Expression | undefined,
  increment: Expression | undefined,
  post: boolean,
  label?: string
): Path<Completion>[] => {
  let active = start
  let finished: Path<Completion>[] = []
  const lowerBody = (state: State): Path<Completion>[] => statement(ex, state, body)
  for (let step = 0; step < 64 && active.length > 0; step++) {
    const entered = bounded(
      ex.model,
      node,
      active.flatMap((entry) => {
        if (entry.value.kind !== "next") return [entry]
        return guard && !post
          ? condition(ex, entry.state, guard, lowerBody, (no) => {
              finished.push(path(no, NEXT))
              return []
            })
          : lowerBody(entry.state)
      })
    )
    active = bounded(
      ex.model,
      node,
      entered.flatMap((entry) => {
        if (matches(entry.value, "break", label)) {
          finished.push(path(entry.state, NEXT))
          return []
        }
        if (entry.value.kind !== "next" && !matches(entry.value, "continue", label)) {
          finished.push(entry)
          return []
        }
        if (guard && post)
          return condition(ex, entry.state, guard, proceed, (no) => {
            finished.push(path(no, NEXT))
            return []
          })
        return increment ? ex.evaluate(entry.state, increment).map(complete) : proceed(entry.state)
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

const finiteIteration = (ex: Execution, state: State, node: ForOfStatement | ForInStatement, label?: string): Path<Completion>[] => {
  const { ts } = ex.model.program
  if (ts.isForOfStatement(node) && node.awaitModifier) return stop(ex, state, node, "Async iteration has no synchronous execution model.")
  return ex.evaluate(state, node.expression).flatMap((entry) => {
    if (entry.value.kind === "throw") return [complete(entry)]
    let values = ts.isForOfStatement(node) ? readArray(entry.state, entry.value) : undefined
    if (ts.isForInStatement(node) && entry.value.kind === "record") {
      const props = entry.state.heap.get(entry.value.id)
      if (props && !props.open) values = Object.keys(Object.fromEntries(props.fields)).map((name) => scalar(literal(name)))
    }
    if (!values || values.length > 64) return stop(ex, entry.state, node, "Iteration requires a known record or array with at most 64 entries.")
    let active = proceed(entry.state)
    const finished: Path<Completion>[] = []
    for (const value of values) {
      active = bounded(
        ex.model,
        node,
        active.flatMap((prior) => {
          if (prior.value.kind !== "next") return [prior]
          const initializer = node.initializer
          const bound = ts.isVariableDeclarationList(initializer)
            ? initializer.declarations[0]
              ? bindPattern(ex, prior.state, initializer.declarations[0].name, value)
              : []
            : [writeName(ex, prior.state, initializer, value)]
          return bound
            .flatMap((item) => (item.value.kind === "throw" ? [complete(item)] : statement(ex, item.state, node.statement)))
            .flatMap((end) => {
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

const switchCompletion = (ex: Execution, state: State, node: SwitchStatement): Path<Completion>[] => {
  const { ts } = ex.model.program
  const clauses = node.caseBlock.clauses
  return ex.evaluate(state, node.expression).flatMap((test) => {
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
      rest = rest.flatMap((prior) =>
        ex.evaluate(prior, clause.expression).flatMap((entry) => {
          if (entry.value.kind === "throw") {
            errors.push(complete(entry))
            return []
          }
          return select(
            entry.state,
            strictEqual(test.value, entry.value),
            (yes) => {
              matching.push(path(yes, i))
              return []
            },
            (no) => done(no, no)
          ).map(({ value }) => value)
        })
      )
      if (rest.length + matching.length > ex.model.maxPaths) return stop(ex, state, node, "Switch evaluation exceeded the path bound.")
    }
    return bounded(ex.model, node, [
      ...errors,
      ...[...matching, ...rest.map((remaining) => path(remaining, otherwise))].flatMap((entry) =>
        entry.value < 0
          ? proceed(entry.state)
          : statements(
              ex,
              entry.state,
              clauses.slice(entry.value).flatMap((clause) => [...clause.statements])
            ).map((result) => (result.value.kind === "break" && result.value.label === undefined ? path(result.state, NEXT) : result))
      ),
    ])
  })
}

export const statement = (ex: Execution, state: State, node: Statement, label?: string): Path<Completion>[] => {
  const { ts } = ex.model.program
  const k = ts.SyntaxKind
  if (ts.isBlock(node)) return statements(ex, state, node.statements)
  if (ts.isVariableStatement(node)) {
    if (ts.getModifiers(node)?.some((modifier) => modifier.kind === k.DeclareKeyword)) return proceed(state)
    return declarations(ex, state, node.declarationList)
  }
  if (ts.isExpressionStatement(node)) return ex.evaluate(state, node.expression).map(complete)
  if (ts.isReturnStatement(node) || ts.isThrowStatement(node)) {
    const values = node.expression ? ex.evaluate(state, node.expression) : done(state, UNDEFINED)
    return values.map((entry) => path(entry.state, { kind: entry.value.kind === "throw" || ts.isThrowStatement(node) ? "throw" : "return", value: entry.value }))
  }
  if (ts.isIfStatement(node))
    return condition(
      ex,
      state,
      node.expression,
      (yes) => statement(ex, yes, node.thenStatement),
      (no) => (node.elseStatement ? statement(ex, no, node.elseStatement) : proceed(no))
    )
  if (ts.isWhileStatement(node) || ts.isDoStatement(node)) return loop(ex, proceed(state), node, node.statement, node.expression, undefined, ts.isDoStatement(node), label)
  if (ts.isForStatement(node)) {
    const setup = node.initializer
    const initial = !setup ? proceed(state) : ts.isVariableDeclarationList(setup) ? declarations(ex, state, setup) : ex.evaluate(state, setup).map(complete)
    return loop(ex, initial, node, node.statement, node.condition, node.incrementor, false, label)
  }
  if (ts.isForInStatement(node) || ts.isForOfStatement(node)) return finiteIteration(ex, state, node, label)
  if (ts.isSwitchStatement(node)) return switchCompletion(ex, state, node)
  if (ts.isBreakStatement(node) || ts.isContinueStatement(node))
    return done(state, { kind: ts.isBreakStatement(node) ? "break" : "continue", ...(node.label ? { label: node.label.text } : {}) })
  if (ts.isLabeledStatement(node))
    return statement(ex, state, node.statement, node.label.text).map((end) => (end.value.kind === "break" && end.value.label === node.label.text ? path(end.state, NEXT) : end))
  if (ts.isTryStatement(node)) {
    const start = statements(ex, state, node.tryBlock.statements)
    const catcher = node.catchClause
    const afterCatch = !catcher
      ? start
      : start.flatMap((result) => {
          if (result.value.kind !== "throw") return [result]
          const error = result.value.value.kind === "throw" ? opaque(result.value.value.reason) : result.value.value
          const bound = catcher.variableDeclaration ? bindPattern(ex, result.state, catcher.variableDeclaration.name, error) : done(result.state, UNDEFINED)
          return bound.flatMap((entry) => (entry.value.kind === "throw" ? [complete(entry)] : statements(ex, entry.state, catcher.block.statements)))
        })
    const final = node.finallyBlock
    return !final
      ? afterCatch
      : bounded(
          ex.model,
          node,
          afterCatch.flatMap((result) =>
            result.value.kind === "stop"
              ? [result]
              : statements(ex, result.state, final.statements).map((cleanup) => (cleanup.value.kind === "next" ? path(cleanup.state, result.value) : cleanup))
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
    return proceed(state)
  return stop(ex, state, node, `Statement ${k[node.kind]} has no execution model.`)
}

export const statements = (ex: Execution, state: State, nodes: readonly Statement[]): Path<Completion>[] => {
  let paths = proceed(state)
  for (const node of nodes)
    paths = bounded(
      ex.model,
      node,
      paths.flatMap((entry) => (entry.value.kind === "next" ? statement(ex, entry.state, node) : [entry]))
    )
  return paths
}
