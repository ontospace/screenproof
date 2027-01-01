// Symbol-resolved, bounded execution of source handlers. A path limit returns an
// explicit gap. It does not retain a prefix and treat it as the whole program.
import type TS from "typescript"
import { negate } from "../../check/routing/condition"
import type { DataflowProgram } from "../../verify/ts-dataflow"
import { staticProperty } from "./source-bindings"
import { evaluateExpression, readValue } from "./source-expressions"
import {
  at,
  bindSlot,
  choose,
  compare,
  empty,
  freshState,
  functionNode,
  one,
  opaque,
  truth,
  type Datum,
  type FlowHooks,
  type FlowRuntime,
  type FlowState,
  type FunctionNode,
  type Outcome,
  type ScopeNode,
} from "./source-values"

type Completion = { readonly kind: "normal" | "break" | "continue" } | { readonly kind: "return" | "throw"; readonly value: Datum }
const next: Completion = { kind: "normal" }

const limits = { operations: 12_000, callDepth: 14, paths: 256 } as const

export const createFlowRuntime = (program: DataflowProgram, hooks: FlowHooks = {}): FlowRuntime => {
  let nextId = 0
  const rt: FlowRuntime = {
    program,
    hooks,
    tests: new Map(),
    inputs: new Map(),
    activation: () => ++nextId,
    input(node, label, key = `input:${at(node)}:${node.pos}:${++nextId}`) {
      const existing = rt.inputs.get(key)
      if (existing !== undefined) return existing
      const value = { kind: "symbolic", key, label } as const
      rt.inputs.set(key, value)
      return value
    },
    alloc(state, array, fields) {
      const id = ++nextId
      state.heap.set(id, { array, fields: new Map(fields) })
      return { kind: "object", id }
    },
    evaluate(state, expression) {
      if (state.pendingThrow !== undefined) return one(state, empty)
      if (++state.steps.count > limits.operations) return opaque(rt, state, expression, "Source operation limit reached")
      const outcomes = evaluateExpression(rt, state, expression)
      return outcomes.length > limits.paths ? opaque(rt, state, expression, "Source expression path limit reached") : outcomes
    },
    invoke(state, fn, args) {
      const node = "kind" in fn && fn.kind === "function" ? fn.node : (fn as FunctionNode)
      const enclosing = "kind" in fn && fn.kind === "function" ? fn.scopes : state.scopes
      return invoke(rt, state, node, args, enclosing)
    },
  }
  return rt
}

const bindDefault = (rt: FlowRuntime, s: FlowState, pattern: TS.BindingName, initializer: TS.Expression | undefined, value: Datum): readonly Outcome<void>[] => {
  if (initializer === undefined) return bind(rt, s, pattern, value)
  const missing = compare(rt, "===", value, empty)
  const omit = choose(s, missing),
    present = choose(s, negate(missing))
  return [
    ...(present === undefined ? [] : bind(rt, present, pattern, value)),
    ...(omit === undefined ? [] : rt.evaluate(omit, initializer).flatMap((parsed) => bind(rt, parsed.state, pattern, parsed.value))),
  ]
}

export const bind = (rt: FlowRuntime, s: FlowState, pattern: TS.BindingName, value: Datum): readonly Outcome<void>[] => {
  const ts = rt.program.ts
  if (ts.isIdentifier(pattern)) {
    const id = bindSlot(rt, s, pattern)
    if (id === undefined) s.issues.push({ node: pattern, reason: "Unresolved binding" })
    else s.locals.set(id, value)
    return one(s, undefined)
  }
  if (value.kind === "literal" && value.value == null) {
    s.issues.push({ node: pattern, reason: "Destructuring can read a nullish value" })
    return one(s, undefined)
  }
  return pattern.elements.reduce<readonly Outcome<void>[]>(
    (outcomes, element, index) =>
      outcomes.flatMap(({ state }) => {
        if (!ts.isBindingElement(element)) return one(state, undefined)
        const key = ts.isArrayBindingPattern(pattern)
          ? String(index)
          : element.propertyName !== undefined
            ? staticProperty(ts, element.propertyName)
            : ts.isIdentifier(element.name)
              ? element.name.text
              : undefined
        if (element.dotDotDotToken !== undefined || key === undefined) {
          state.issues.push({ node: element, reason: "Computed or rest destructuring" })
          return bind(rt, state, element.name, rt.input(element, element.name.getText()))
        }
        return bindDefault(rt, state, element.name, element.initializer, readValue(rt, state, value, key, element))
      }),
    one(s, undefined)
  )
}

const invoke = (rt: FlowRuntime, s: FlowState, fn: FunctionNode, args: readonly Datum[], enclosing: ReadonlyMap<ScopeNode, number>): readonly Outcome[] => {
  const { ts } = rt.program
  const body = fn.body
  if (body === undefined || fn.asteriskToken !== undefined) return opaque(rt, s, fn, "Unmodeled generator or missing function body")
  if (s.depth >= limits.callDepth) return opaque(rt, s, fn, "Source call depth limit reached")
  const start = { ...s, depth: s.depth + 1, scopes: new Map([...enclosing, [fn, rt.activation()]]) }
  const bindings = fn.parameters.reduce<readonly Outcome<void>[]>(
    (states, parameter, i) =>
      states.flatMap(({ state }) => {
        if (parameter.dotDotDotToken !== undefined) {
          const rest = args.slice(i)
          return bind(rt, state, parameter.name, rt.alloc(state, true, [...rest.map((v, j) => [String(j), v] as const), ["length", { kind: "literal", value: rest.length }]]))
        }
        return bindDefault(rt, state, parameter.name, parameter.initializer, args[i] ?? empty)
      }),
    one(start, undefined)
  )
  const result = bindings.flatMap(({ state }) =>
    ts.isBlock(body)
      ? executeStatements(rt, state, body.statements).flatMap((out) => {
          if (out.value.kind === "throw") {
            return one({ ...out.state, pendingThrow: out.value.value }, empty)
          }
          return one(out.state, out.value.kind === "return" ? out.value.value : empty)
        })
      : rt.evaluate(state, body)
  )
  return result.map(({ state, value }) => ({ state: { ...state, depth: s.depth, scopes: s.scopes }, value }))
}

const declaration = (rt: FlowRuntime, state: FlowState, node: TS.VariableDeclaration): readonly Outcome<void>[] => {
  if (node.initializer === undefined) return bind(rt, state, node.name, empty)
  return rt.evaluate(state, node.initializer).flatMap(({ state: nextState, value }) => bind(rt, nextState, node.name, value))
}

const executeSwitch = (rt: FlowRuntime, s: FlowState, stmt: TS.SwitchStatement): readonly Outcome<Completion>[] => {
  const { ts } = rt.program
  const clauses = stmt.caseBlock.clauses
  const executeFrom = (state: FlowState, index: number): readonly Outcome<Completion>[] => {
    if (index === -1) return one(state, next)
    return executeStatements(
      rt,
      state,
      clauses.slice(index).flatMap((clause) => [...clause.statements])
    ).map((out) => (out.value.kind === "break" ? { state: out.state, value: next } : out))
  }

  return rt.evaluate(s, stmt.expression).flatMap(({ state, value }) => {
    const fallback = clauses.findIndex(ts.isDefaultClause)
    const out: Outcome<Completion>[] = []
    let remaining: readonly FlowState[] = [state]
    for (let index = 0; index < clauses.length; index += 1) {
      const clause = clauses[index]!
      if (!ts.isCaseClause(clause)) continue
      remaining = remaining.flatMap((cur) =>
        rt.evaluate(cur, clause.expression).flatMap((test) => {
          const matches = compare(rt, "===", value, test.value)
          const selected = choose(test.state, matches)
          const skip = choose(test.state, negate(matches))
          if (selected !== undefined) out.push(...executeFrom(selected, index))
          return skip === undefined ? [] : [skip]
        })
      )
    }
    out.push(...remaining.flatMap((otherwise) => executeFrom(otherwise, fallback)))
    return out
  })
}

const executeTry = (rt: FlowRuntime, s: FlowState, stmt: TS.TryStatement): readonly Outcome<Completion>[] => {
  const caught = executeStatements(rt, s, stmt.tryBlock.statements).flatMap((start) => {
    if (start.value.kind !== "throw" || stmt.catchClause === undefined) return [start]
    const variable = stmt.catchClause.variableDeclaration
    const locals = variable === undefined ? one(start.state, undefined) : bind(rt, start.state, variable.name, start.value.value)
    return locals.flatMap(({ state }) => executeStatements(rt, state, stmt.catchClause!.block.statements))
  })
  if (stmt.finallyBlock === undefined) return caught
  return caught.flatMap((out) =>
    executeStatements(rt, out.state, stmt.finallyBlock!.statements).map((end) => (end.value.kind === "normal" ? { state: end.state, value: out.value } : end))
  )
}

const propagateThrow = (outcome: Outcome<Completion>): Outcome<Completion> => {
  const error = outcome.state.pendingThrow
  return error === undefined ? outcome : { state: { ...outcome.state, pendingThrow: undefined }, value: { kind: "throw", value: error } }
}

type Loop = TS.ForStatement | TS.WhileStatement | TS.DoStatement | TS.ForOfStatement

const executeLoop = (rt: FlowRuntime, original: FlowState, statement: Loop): readonly Outcome<Completion>[] => {
  const ts = rt.program.ts
  const stopOnBudget = (state: FlowState): readonly Outcome<Completion>[] => {
    state.issues.push({ node: statement, reason: "Loop can exceed the 32-iteration source bound" })
    return one(state, next)
  }
  const restore = (outcome: Outcome<Completion>): Outcome<Completion> => ({ ...outcome, state: { ...outcome.state, scopes: original.scopes } })
  const after = (state: FlowState, resume: (step: FlowState) => readonly Outcome<Completion>[]) =>
    execute(rt, state, statement.statement)
      .map(propagateThrow)
      .flatMap((outcome) => {
        const completion = outcome.value
        if (completion.kind === "break") return one(outcome.state, next)
        if (completion.kind === "normal" || completion.kind === "continue") return resume(outcome.state)
        return [outcome]
      })

  if (ts.isForOfStatement(statement)) {
    const initializer = statement.initializer
    if (statement.awaitModifier !== undefined || !ts.isVariableDeclarationList(initializer) || initializer.declarations.length !== 1) {
      original.issues.push({ node: statement, reason: "Unmodeled for-of iterator or assignment" })
      return one(original, next)
    }
    const name = initializer.declarations[0]!.name
    return rt.evaluate(original, statement.expression).flatMap<Outcome<Completion>>(({ state, value }) => {
      if (state.pendingThrow !== undefined) return one(state, next).map(propagateThrow)
      const object = value.kind === "object" ? state.heap.get(value.id) : undefined
      if (object?.array !== true) {
        state.issues.push({ node: statement, reason: "For-of needs a finite concrete array" })
        return one(state, next)
      }
      const ordered = [...object.fields].filter(([key]) => key !== "length").map(([, element]) => element)
      const each = (current: FlowState, index: number): readonly Outcome<Completion>[] => {
        if (index === ordered.length) return one(current, next)
        if (index >= 32) return stopOnBudget(current)
        const frame = { ...current, scopes: new Map([...current.scopes, [statement, rt.activation()]]) }
        return bind(rt, frame, name, ordered[index]!).flatMap(({ state: bound }) => after(bound, (s) => each(s, index + 1)))
      }
      return each(state, 0).map(restore)
    })
  }

  const initialization = ts.isForStatement(statement) ? statement.initializer : undefined
  const scopedInit = initialization !== undefined && ts.isVariableDeclarationList(initialization) && (initialization.flags & ts.NodeFlags.BlockScoped) !== 0
  const base = ts.isForStatement(statement) ? { ...original, scopes: new Map([...original.scopes, [statement, rt.activation()]]) } : original
  const bindings =
    initialization === undefined
      ? one(base, undefined)
      : ts.isVariableDeclarationList(initialization)
        ? initialization.declarations.reduce<readonly Outcome<void>[]>((out, decl) => out.flatMap(({ state }) => declaration(rt, state, decl)), one(base, undefined))
        : rt.evaluate(base, initialization).map(({ state }) => ({ state, value: undefined }))
  const condExpr = ts.isForStatement(statement) ? statement.condition : statement.expression
  const run = (cur: FlowState, index: number, test: boolean): readonly Outcome<Completion>[] => {
    const step = (s: FlowState) =>
      index === 32
        ? stopOnBudget(s)
        : after(s, (state) => {
            if (!ts.isForStatement(statement)) return run(state, index + 1, true)
            const incremented =
              !scopedInit || initialization === undefined || !ts.isVariableDeclarationList(initialization)
                ? state
                : { ...state, scopes: new Map([...state.scopes, [statement, rt.activation()]]) }
            if (incremented !== state && initialization !== undefined && ts.isVariableDeclarationList(initialization)) {
              for (const decl of initialization.declarations) {
                if (!ts.isIdentifier(decl.name)) {
                  incremented.issues.push({ node: decl, reason: "Unmodeled loop destructuring frame" })
                  continue
                }
                const old = bindSlot(rt, state, decl.name),
                  replacement = bindSlot(rt, incremented, decl.name)
                const value = old === undefined ? undefined : state.locals.get(old)
                if (replacement !== undefined && value !== undefined) incremented.locals.set(replacement, value)
              }
            }
            if (statement.incrementor === undefined) return run(incremented, index + 1, true)
            return rt
              .evaluate(incremented, statement.incrementor)
              .flatMap((value) => (value.state.pendingThrow !== undefined ? one(value.state, next).map(propagateThrow) : run(value.state, index + 1, true)))
          })
    if (!test || condExpr === undefined) return step(cur)
    return rt.evaluate(cur, condExpr).flatMap(({ state, value }) => {
      if (state.pendingThrow !== undefined) return one(state, next).map(propagateThrow)
      const condition = truth(rt, value)
      const iterate = choose(state, condition),
        stop = choose(state, negate(condition))
      return [...(stop === undefined ? [] : one(stop, next)), ...(iterate === undefined ? [] : step(iterate))]
    })
  }
  return bindings.flatMap(({ state }) => run(state, 0, !ts.isDoStatement(statement))).map(restore)
}

const execute = (rt: FlowRuntime, s: FlowState, stmt: TS.Statement): readonly Outcome<Completion>[] => {
  const { ts } = rt.program
  if (ts.isBlock(stmt)) {
    const nested = { ...s, scopes: new Map([...s.scopes, [stmt, rt.activation()]]) }
    return executeStatements(rt, nested, stmt.statements).map((outcome) => ({ state: { ...outcome.state, scopes: s.scopes }, value: outcome.value }))
  }
  if (ts.isVariableStatement(stmt)) {
    if (ts.getModifiers(stmt)?.some((modifier) => modifier.kind === ts.SyntaxKind.DeclareKeyword)) return one(s, next)
    return stmt.declarationList.declarations
      .reduce<readonly Outcome<void>[]>((states, decl) => states.flatMap(({ state }) => declaration(rt, state, decl)), one(s, undefined))
      .map(({ state }) => ({ state, value: next }))
  }
  if (ts.isExpressionStatement(stmt)) return rt.evaluate(s, stmt.expression).map(({ state }) => ({ state, value: next }))
  if (ts.isReturnStatement(stmt) || ts.isThrowStatement(stmt)) {
    const value = stmt.expression === undefined ? one(s, empty) : rt.evaluate(s, stmt.expression)
    const kind = ts.isThrowStatement(stmt) ? "throw" : "return"
    return value.map((out) => ({ state: out.state, value: { kind, value: out.value } }))
  }
  if (ts.isIfStatement(stmt)) {
    return rt.evaluate(s, stmt.expression).flatMap(({ state, value }) => {
      const cond = truth(rt, value)
      const yes = choose(state, cond),
        no = choose(state, negate(cond))
      return [
        ...(yes === undefined ? [] : execute(rt, yes, stmt.thenStatement)),
        ...(no === undefined ? [] : stmt.elseStatement === undefined ? one(no, next) : execute(rt, no, stmt.elseStatement)),
      ]
    })
  }
  if (ts.isForStatement(stmt) || ts.isWhileStatement(stmt) || ts.isDoStatement(stmt) || ts.isForOfStatement(stmt)) return executeLoop(rt, s, stmt)
  if (ts.isSwitchStatement(stmt)) return executeSwitch(rt, s, stmt)
  if (ts.isTryStatement(stmt)) return executeTry(rt, s, stmt)
  if (ts.isBreakStatement(stmt) && stmt.label === undefined) return one(s, { kind: "break" })
  if (ts.isContinueStatement(stmt) && stmt.label === undefined) return one(s, { kind: "continue" })
  if (
    ts.isFunctionDeclaration(stmt) ||
    ts.isTypeAliasDeclaration(stmt) ||
    ts.isInterfaceDeclaration(stmt) ||
    ts.isImportDeclaration(stmt) ||
    ts.isExportDeclaration(stmt) ||
    ts.isEmptyStatement(stmt)
  )
    return one(s, next)
  s.issues.push({ node: stmt, reason: `Unsupported statement ${ts.SyntaxKind[stmt.kind]}` })
  return one(s, next)
}

export const executeStatements = (rt: FlowRuntime, s: FlowState, statements: readonly TS.Statement[]): readonly Outcome<Completion>[] => {
  let outcomes: readonly Outcome<Completion>[] = one(s, next)
  for (const statement of statements) {
    if (++s.steps.count > limits.operations) {
      s.issues.push({ node: statement, reason: "Source operation limit reached" })
      return one(s, next)
    }
    outcomes = outcomes.flatMap((out) => (out.value.kind === "normal" ? execute(rt, out.state, statement).map(propagateThrow) : [out]))
    if (outcomes.length > limits.paths) {
      s.issues.push({ node: statement, reason: "Source statement path limit reached" })
      return one(s, next)
    }
  }
  return outcomes
}

export const rootArgs = (rt: FlowRuntime, fn: FunctionNode): Datum[] => fn.parameters.map((parameter) => rt.input(parameter, parameter.name.getText()))

export const runRoot = (rt: FlowRuntime, fn: FunctionNode): readonly Outcome[] => rt.invoke(freshState(), fn, rootArgs(rt, fn))

export const topLevelFunctions = (program: DataflowProgram, sf: TS.SourceFile): readonly FunctionNode[] => {
  const { ts } = program
  return sf.statements.flatMap((stmt): FunctionNode[] => {
    if (ts.isFunctionDeclaration(stmt) && stmt.body !== undefined) return [stmt]
    if (ts.isExportAssignment(stmt) && functionNode(ts, stmt.expression) && stmt.expression.body !== undefined) return [stmt.expression]
    if (!ts.isVariableStatement(stmt)) return []
    return stmt.declarationList.declarations.flatMap((decl) => (decl.initializer !== undefined && functionNode(ts, decl.initializer) ? [decl.initializer] : []))
  })
}
