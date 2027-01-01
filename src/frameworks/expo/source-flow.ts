// Symbol-resolved, bounded execution of source handlers. A path limit returns an
// explicit gap. It does not retain a prefix and treat it as the whole program.
import { flatMapAsync, reduceAsync } from "../../lang/ts/async"
import type * as TS from "../../lang/ts"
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
    async evaluate(state, expression) {
      if (state.pendingThrow !== undefined) return one(state, empty)
      if (++state.steps.count > limits.operations) return opaque(rt, state, expression, "Source operation limit reached")
      const outcomes = await evaluateExpression(rt, state, expression)
      return outcomes.length > limits.paths ? opaque(rt, state, expression, "Source expression path limit reached") : outcomes
    },
    async invoke(state, fn, args) {
      const node = "kind" in fn && fn.kind === "function" ? fn.node : (fn as FunctionNode)
      const enclosing = "kind" in fn && fn.kind === "function" ? fn.scopes : state.scopes
      return await invoke(rt, state, node, args, enclosing)
    },
  }
  return rt
}

const bindDefault = async (rt: FlowRuntime, s: FlowState, pattern: TS.BindingName, initializer: TS.Expression | undefined, value: Datum): Promise<readonly Outcome<void>[]> => {
  if (initializer === undefined) return await bind(rt, s, pattern, value)
  const missing = compare(rt, "===", value, empty)
  const omit = choose(s, missing),
    present = choose(s, negate(missing))
  return [
    ...(present === undefined ? [] : await bind(rt, present, pattern, value)),
    ...(omit === undefined ? [] : await flatMapAsync(await rt.evaluate(omit, initializer), async (parsed) => await bind(rt, parsed.state, pattern, parsed.value))),
  ]
}

export const bind = async (rt: FlowRuntime, s: FlowState, pattern: TS.BindingName, value: Datum): Promise<readonly Outcome<void>[]> => {
  const ts = rt.program.ts
  if (ts.isIdentifier(pattern)) {
    const id = await bindSlot(rt, s, pattern)
    if (id === undefined) s.issues.push({ node: pattern, reason: "Unresolved binding" })
    else s.locals.set(id, value)
    return one(s, undefined)
  }
  if (value.kind === "literal" && value.value == null) {
    s.issues.push({ node: pattern, reason: "Destructuring can read a nullish value" })
    return one(s, undefined)
  }
  return await reduceAsync<(typeof pattern.elements)[number], readonly Outcome<void>[]>(
    pattern.elements,
    async (outcomes, element, index) =>
      await flatMapAsync(outcomes, async ({ state }) => {
        if (!ts.isBindingElement(element)) return one(state, undefined)
        const key = ts.isArrayBindingPattern(pattern)
          ? String(index)
          : element.propertyName !== undefined
            ? staticProperty(ts, element.propertyName)
            : ts.isIdentifier(element.name!)
              ? element.name!.text
              : undefined
        if (element.dotDotDotToken !== undefined || key === undefined) {
          state.issues.push({ node: element, reason: "Computed or rest destructuring" })
          return await bind(rt, state, element.name!, rt.input(element, element.name!.getText()))
        }
        return await bindDefault(rt, state, element.name!, element.initializer, readValue(rt, state, value, key, element))
      }),
    one(s, undefined)
  )
}

const invoke = async (rt: FlowRuntime, s: FlowState, fn: FunctionNode, args: readonly Datum[], enclosing: ReadonlyMap<ScopeNode, number>): Promise<readonly Outcome[]> => {
  const { ts } = rt.program
  const body = fn.body
  if (body === undefined || fn.asteriskToken !== undefined) return opaque(rt, s, fn, "Unmodeled generator or missing function body")
  if (s.depth >= limits.callDepth) return opaque(rt, s, fn, "Source call depth limit reached")
  const start = { ...s, depth: s.depth + 1, scopes: new Map([...enclosing, [fn, rt.activation()]]) }
  const bindings = await reduceAsync<TS.ParameterDeclaration, readonly Outcome<void>[]>(
    fn.parameters,
    async (states, parameter, i) =>
      await flatMapAsync(states, async ({ state }) => {
        if (parameter.dotDotDotToken !== undefined) {
          const rest = args.slice(i)
          return await bind(rt, state, parameter.name, rt.alloc(state, true, [...rest.map((v, j) => [String(j), v] as const), ["length", { kind: "literal", value: rest.length }]]))
        }
        return await bindDefault(rt, state, parameter.name, parameter.initializer, args[i] ?? empty)
      }),
    one(start, undefined)
  )
  const result = await flatMapAsync(bindings, async ({ state }) =>
    ts.isBlock(body)
      ? (await executeStatements(rt, state, body.statements)).flatMap((out) => {
          if (out.value.kind === "throw") {
            return one({ ...out.state, pendingThrow: out.value.value }, empty)
          }
          return one(out.state, out.value.kind === "return" ? out.value.value : empty)
        })
      : await rt.evaluate(state, body)
  )
  return result.map(({ state, value }) => ({ state: { ...state, depth: s.depth, scopes: s.scopes }, value }))
}

const declaration = async (rt: FlowRuntime, state: FlowState, node: TS.VariableDeclaration): Promise<readonly Outcome<void>[]> => {
  if (node.initializer === undefined) return await bind(rt, state, node.name, empty)
  return await flatMapAsync(await rt.evaluate(state, node.initializer), async ({ state: nextState, value }) => await bind(rt, nextState, node.name, value))
}

const executeSwitch = async (rt: FlowRuntime, s: FlowState, stmt: TS.SwitchStatement): Promise<readonly Outcome<Completion>[]> => {
  const { ts } = rt.program
  const clauses = stmt.caseBlock.clauses
  const executeFrom = async (state: FlowState, index: number): Promise<readonly Outcome<Completion>[]> => {
    if (index === -1) return one(state, next)
    return (
      await executeStatements(
        rt,
        state,
        clauses.slice(index).flatMap((clause) => [...clause.statements])
      )
    ).map((out) => (out.value.kind === "break" ? { state: out.state, value: next } : out))
  }

  return await flatMapAsync(await rt.evaluate(s, stmt.expression), async ({ state, value }) => {
    const fallback = clauses.findIndex(ts.isDefaultClause)
    const out: Outcome<Completion>[] = []
    let remaining: readonly FlowState[] = [state]
    for (let index = 0; index < clauses.length; index += 1) {
      const clause = clauses[index]!
      if (!ts.isCaseClause(clause)) continue
      remaining = await flatMapAsync(
        remaining,
        async (cur) =>
          await flatMapAsync(await rt.evaluate(cur, clause.expression), async (test) => {
            const matches = compare(rt, "===", value, test.value)
            const selected = choose(test.state, matches)
            const skip = choose(test.state, negate(matches))
            if (selected !== undefined) out.push(...(await executeFrom(selected, index)))
            return skip === undefined ? [] : [skip]
          })
      )
    }
    out.push(...(await flatMapAsync(remaining, async (otherwise) => await executeFrom(otherwise, fallback))))
    return out
  })
}

const executeTry = async (rt: FlowRuntime, s: FlowState, stmt: TS.TryStatement): Promise<readonly Outcome<Completion>[]> => {
  const caught = await flatMapAsync(await executeStatements(rt, s, stmt.tryBlock.statements), async (start) => {
    if (start.value.kind !== "throw" || stmt.catchClause === undefined) return [start]
    const variable = stmt.catchClause.variableDeclaration
    const locals = variable === undefined ? one(start.state, undefined) : await bind(rt, start.state, variable.name, start.value.value)
    return await flatMapAsync(locals, async ({ state }) => await executeStatements(rt, state, stmt.catchClause!.block.statements))
  })
  if (stmt.finallyBlock === undefined) return caught
  return await flatMapAsync(caught, async (out) =>
    (await executeStatements(rt, out.state, stmt.finallyBlock!.statements)).map((end) => (end.value.kind === "normal" ? { state: end.state, value: out.value } : end))
  )
}

const propagateThrow = (outcome: Outcome<Completion>): Outcome<Completion> => {
  const error = outcome.state.pendingThrow
  return error === undefined ? outcome : { state: { ...outcome.state, pendingThrow: undefined }, value: { kind: "throw", value: error } }
}

type Loop = TS.ForStatement | TS.WhileStatement | TS.DoStatement | TS.ForOfStatement

const executeLoop = async (rt: FlowRuntime, original: FlowState, statement: Loop): Promise<readonly Outcome<Completion>[]> => {
  const ts = rt.program.ts
  const stopOnBudget = (state: FlowState): readonly Outcome<Completion>[] => {
    state.issues.push({ node: statement, reason: "Loop can exceed the 32-iteration source bound" })
    return one(state, next)
  }
  const restore = (outcome: Outcome<Completion>): Outcome<Completion> => ({ ...outcome, state: { ...outcome.state, scopes: original.scopes } })
  const after = async (state: FlowState, resume: (step: FlowState) => readonly Outcome<Completion>[] | Promise<readonly Outcome<Completion>[]>) =>
    await flatMapAsync((await execute(rt, state, statement.statement)).map(propagateThrow), async (outcome) => {
      const completion = outcome.value
      if (completion.kind === "break") return one(outcome.state, next)
      if (completion.kind === "normal" || completion.kind === "continue") return await resume(outcome.state)
      return [outcome]
    })

  if (ts.isForOfStatement(statement)) {
    const initializer = statement.initializer
    if (statement.awaitModifier !== undefined || !ts.isVariableDeclarationList(initializer) || initializer.declarations.length !== 1) {
      original.issues.push({ node: statement, reason: "Unmodeled for-of iterator or assignment" })
      return one(original, next)
    }
    const name = initializer.declarations[0]!.name
    return await flatMapAsync(await rt.evaluate(original, statement.expression), async ({ state, value }): Promise<readonly Outcome<Completion>[]> => {
      if (state.pendingThrow !== undefined) return one(state, next).map(propagateThrow)
      const object = value.kind === "object" ? state.heap.get(value.id) : undefined
      if (object?.array !== true) {
        state.issues.push({ node: statement, reason: "For-of needs a finite concrete array" })
        return one(state, next)
      }
      const ordered = [...object.fields].filter(([key]) => key !== "length").map(([, element]) => element)
      const each = async (current: FlowState, index: number): Promise<readonly Outcome<Completion>[]> => {
        if (index === ordered.length) return one(current, next)
        if (index >= 32) return stopOnBudget(current)
        const frame = { ...current, scopes: new Map([...current.scopes, [statement, rt.activation()]]) }
        return await flatMapAsync(await bind(rt, frame, name, ordered[index]!), async ({ state: bound }) => await after(bound, async (s) => await each(s, index + 1)))
      }
      return (await each(state, 0)).map(restore)
    })
  }

  const initialization = ts.isForStatement(statement) ? statement.initializer : undefined
  const scopedInit = initialization !== undefined && ts.isVariableDeclarationList(initialization) && (initialization.flags & ts.NodeFlags.BlockScoped) !== 0
  const base = ts.isForStatement(statement) ? { ...original, scopes: new Map([...original.scopes, [statement, rt.activation()]]) } : original
  const bindings =
    initialization === undefined
      ? one(base, undefined)
      : ts.isVariableDeclarationList(initialization)
        ? await reduceAsync<TS.VariableDeclaration, readonly Outcome<void>[]>(
            initialization.declarations,
            async (out, decl) => await flatMapAsync(out, async ({ state }) => await declaration(rt, state, decl)),
            one(base, undefined)
          )
        : (await rt.evaluate(base, initialization)).map(({ state }) => ({ state, value: undefined }))
  const condExpr = ts.isForStatement(statement) ? statement.condition : statement.expression
  const run = async (cur: FlowState, index: number, test: boolean): Promise<readonly Outcome<Completion>[]> => {
    const step = async (s: FlowState) =>
      index === 32
        ? stopOnBudget(s)
        : await after(s, async (state) => {
            if (!ts.isForStatement(statement)) return await run(state, index + 1, true)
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
                const old = await bindSlot(rt, state, decl.name),
                  replacement = await bindSlot(rt, incremented, decl.name)
                const value = old === undefined ? undefined : state.locals.get(old)
                if (replacement !== undefined && value !== undefined) incremented.locals.set(replacement, value)
              }
            }
            if (statement.incrementor === undefined) return await run(incremented, index + 1, true)
            return await flatMapAsync(await rt.evaluate(incremented, statement.incrementor), async (value) =>
              value.state.pendingThrow !== undefined ? one(value.state, next).map(propagateThrow) : await run(value.state, index + 1, true)
            )
          })
    if (!test || condExpr === undefined) return await step(cur)
    return await flatMapAsync(await rt.evaluate(cur, condExpr), async ({ state, value }) => {
      if (state.pendingThrow !== undefined) return one(state, next).map(propagateThrow)
      const condition = truth(rt, value)
      const iterate = choose(state, condition),
        stop = choose(state, negate(condition))
      return [...(stop === undefined ? [] : one(stop, next)), ...(iterate === undefined ? [] : await step(iterate))]
    })
  }
  return (await flatMapAsync(bindings, async ({ state }) => await run(state, 0, !ts.isDoStatement(statement)))).map(restore)
}

const execute = async (rt: FlowRuntime, s: FlowState, stmt: TS.Statement): Promise<readonly Outcome<Completion>[]> => {
  const { ts } = rt.program
  if (ts.isBlock(stmt)) {
    const nested = { ...s, scopes: new Map([...s.scopes, [stmt, rt.activation()]]) }
    return (await executeStatements(rt, nested, stmt.statements)).map((outcome) => ({ state: { ...outcome.state, scopes: s.scopes }, value: outcome.value }))
  }
  if (ts.isVariableStatement(stmt)) {
    if (ts.getModifiers(stmt)?.some((modifier) => modifier.kind === ts.SyntaxKind.DeclareKeyword)) return one(s, next)
    return (
      await reduceAsync<TS.VariableDeclaration, readonly Outcome<void>[]>(
        stmt.declarationList.declarations,
        async (states, decl) => await flatMapAsync(states, async ({ state }) => await declaration(rt, state, decl)),
        one(s, undefined)
      )
    ).map(({ state }) => ({ state, value: next }))
  }
  if (ts.isExpressionStatement(stmt)) return (await rt.evaluate(s, stmt.expression)).map(({ state }) => ({ state, value: next }))
  if (ts.isReturnStatement(stmt) || ts.isThrowStatement(stmt)) {
    const value = stmt.expression === undefined ? one(s, empty) : await rt.evaluate(s, stmt.expression)
    const kind = ts.isThrowStatement(stmt) ? "throw" : "return"
    return value.map((out) => ({ state: out.state, value: { kind, value: out.value } }))
  }
  if (ts.isIfStatement(stmt)) {
    return await flatMapAsync(await rt.evaluate(s, stmt.expression), async ({ state, value }) => {
      const cond = truth(rt, value)
      const yes = choose(state, cond),
        no = choose(state, negate(cond))
      return [
        ...(yes === undefined ? [] : await execute(rt, yes, stmt.thenStatement)),
        ...(no === undefined ? [] : stmt.elseStatement === undefined ? one(no, next) : await execute(rt, no, stmt.elseStatement)),
      ]
    })
  }
  if (ts.isForStatement(stmt) || ts.isWhileStatement(stmt) || ts.isDoStatement(stmt) || ts.isForOfStatement(stmt)) return await executeLoop(rt, s, stmt)
  if (ts.isSwitchStatement(stmt)) return await executeSwitch(rt, s, stmt)
  if (ts.isTryStatement(stmt)) return await executeTry(rt, s, stmt)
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

export const executeStatements = async (rt: FlowRuntime, s: FlowState, statements: readonly TS.Statement[]): Promise<readonly Outcome<Completion>[]> => {
  let outcomes: readonly Outcome<Completion>[] = one(s, next)
  for (const statement of statements) {
    if (++s.steps.count > limits.operations) {
      s.issues.push({ node: statement, reason: "Source operation limit reached" })
      return one(s, next)
    }
    outcomes = await flatMapAsync(outcomes, async (out) => (out.value.kind === "normal" ? (await execute(rt, out.state, statement)).map(propagateThrow) : [out]))
    if (outcomes.length > limits.paths) {
      s.issues.push({ node: statement, reason: "Source statement path limit reached" })
      return one(s, next)
    }
  }
  return outcomes
}

export const rootArgs = (rt: FlowRuntime, fn: FunctionNode): Datum[] => fn.parameters.map((parameter) => rt.input(parameter, parameter.name.getText()))

export const runRoot = async (rt: FlowRuntime, fn: FunctionNode): Promise<readonly Outcome[]> => await rt.invoke(freshState(), fn, rootArgs(rt, fn))

export const topLevelFunctions = (program: DataflowProgram, sf: TS.SourceFile): readonly FunctionNode[] => {
  const { ts } = program
  return sf.statements.flatMap((stmt): FunctionNode[] => {
    if (ts.isFunctionDeclaration(stmt) && stmt.body !== undefined) return [stmt]
    if (ts.isExportAssignment(stmt) && functionNode(ts, stmt.expression) && stmt.expression.body !== undefined) return [stmt.expression]
    if (!ts.isVariableStatement(stmt)) return []
    return stmt.declarationList.declarations.flatMap((decl) => (decl.initializer !== undefined && functionNode(ts, decl.initializer) ? [decl.initializer] : []))
  })
}
