import type * as ts from "typescript"
import { allocateBinding, legacyParameter, makeEnum, nearestFunction, resolveIdentifier } from "./i18n-binding"
import { executeLoop, executeSwitch, executeTry } from "./i18n-flow-branches"
import { evaluate } from "./i18n-expressions"
import { bindPattern } from "./i18n-objects"
import { arrayOf, assume, at, budget, cap, fork, markOpen, opaque, type Closure, type Completion, type Context, type State, type Step, type Value } from "./i18n-model"
import { typedInput } from "./i18n-values"

const MAX_CALL_DEPTH = 24

export const completion = (state: State, kind: Completion["kind"] = "next", value?: Value, label?: string): Completion => ({
  state,
  kind,
  value,
  ...(label === undefined ? {} : { label }),
})

export const childScope = (ctx: Context): Context => ({ ...ctx, env: { cells: new Map(), parent: ctx.env, module: ctx.env.module } })

const eachName = (ctx: Context, name: ts.BindingName, run: (identifier: ts.Identifier) => void): void => {
  const { ts: api } = ctx.execution.program
  if (api.isIdentifier(name)) run(name)
  else for (const element of name.elements) if (api.isBindingElement(element)) eachName(ctx, element.name, run)
}

const hoistVars = (ctx: Context, state: State, node: ts.Node): void => {
  const { ts: api } = ctx.execution.program
  const visit = (item: ts.Node): void => {
    if (item !== node && (api.isFunctionLike(item) || api.isClassLike(item))) return
    if (api.isVariableDeclarationList(item) && !(item.flags & api.NodeFlags.BlockScoped)) {
      for (const variable of item.declarations) {
        eachName(ctx, variable.name, (name) => {
          const symbol = resolveIdentifier(ctx, name)
          if (symbol) {
            const cell = allocateBinding(ctx, symbol, nearestFunction(ctx.env))
            if (!state.cells.has(cell)) state.cells.set(cell, undefined)
          }
        })
      }
    }
    api.forEachChild(item, visit)
  }
  visit(node)
}

const prepareScope = (ctx: Context, state: State, statements: readonly ts.Statement[]): void => {
  const { ts: api } = ctx.execution.program
  for (const stmt of statements) {
    if (api.isFunctionDeclaration(stmt) && stmt.body) {
      const symbol = stmt.name ? resolveIdentifier(ctx, stmt.name) : api.getCombinedModifierFlags(stmt) & api.ModifierFlags.Default ? defaultSymbol(ctx) : undefined
      if (symbol) state.cells.set(allocateBinding(ctx, symbol), { kind: "closure", declaration: stmt, env: ctx.env })
    } else if (api.isVariableStatement(stmt) && stmt.declarationList.flags & api.NodeFlags.BlockScoped) {
      for (const declaration of stmt.declarationList.declarations) {
        eachName(ctx, declaration.name, (name) => {
          const symbol = resolveIdentifier(ctx, name)
          if (symbol) allocateBinding(ctx, symbol)
        })
      }
    }
  }
}

const defaultSymbol = (ctx: Context): ts.Symbol | undefined => {
  const { checker } = ctx.execution.program
  const source = checker.getSymbolAtLocation(ctx.env.module)
  return source ? checker.getExportsOfModule(source).find((sym) => sym.getName() === "default") : undefined
}

export const executeList = (ctx: Context, state: State, statements: readonly ts.Statement[], scoped = false): Completion[] => {
  const scope = scoped ? childScope(ctx) : ctx
  prepareScope(scope, state, statements)
  let current = [completion(state)]
  for (const stmt of statements) {
    current = cap(
      scope,
      stmt,
      current.flatMap((row) => (row.kind === "next" ? executeStatement(scope, row.state, stmt) : [row]))
    )
    if (current.every((row) => row.kind !== "next")) break
  }
  return current
}

export const executeSourceFile = (ctx: Context, state: State): Completion[] => {
  const file = ctx.env.module
  hoistVars(ctx, state, file)
  return executeList(ctx, state, file.statements)
}

export const executeDeclarations = (ctx: Context, state: State, list: ts.VariableDeclarationList): Completion[] => {
  const { ts: api, checker } = ctx.execution.program
  const isVar = (list.flags & api.NodeFlags.BlockScoped) === 0
  let paths = [completion(state)]
  for (const decl of list.declarations) {
    paths = cap(
      ctx,
      decl,
      paths.flatMap((entry) => {
        if (entry.kind !== "next") return [entry]
        const declared = api.isVariableStatement(list.parent) && list.parent.modifiers?.some((modifier) => modifier.kind === api.SyntaxKind.DeclareKeyword) === true
        if (!decl.initializer && isVar && !declared) return [entry]
        const evaluated = decl.initializer
          ? evaluate(ctx, entry.state, decl.initializer)
          : declared
            ? typedInput(ctx, entry.state, decl, decl.name.getText(), checker.getTypeAtLocation(decl.name))
            : [{ state: entry.state, value: undefined }]
        return evaluated.flatMap((row) =>
          row.thrown
            ? [completion(row.state, "throw", row.value)]
            : bindPattern(ctx, row.state, decl.name, row.value, isVar).map((result) => completion(result.state, result.thrown ? "throw" : "next", result.value))
        )
      })
    )
  }
  return paths
}

const executeStatement = (ctx: Context, state: State, stmt: ts.Statement): Completion[] => {
  const { ts: api } = ctx.execution.program
  if (!budget(ctx, stmt)) return []
  if (api.isBlock(stmt)) return executeList(ctx, state, stmt.statements, true)
  if (api.isVariableStatement(stmt)) return executeDeclarations(ctx, state, stmt.declarationList)
  if (api.isExpressionStatement(stmt)) return evaluate(ctx, state, stmt.expression).map((row) => completion(row.state, row.thrown ? "throw" : "next", row.value))
  if (api.isReturnStatement(stmt) || api.isThrowStatement(stmt)) {
    const result = stmt.expression ? evaluate(ctx, state, stmt.expression) : [{ state, value: undefined }]
    return result.map((row) => completion(row.state, row.thrown || api.isThrowStatement(stmt) ? "throw" : "return", row.value))
  }
  if (api.isIfStatement(stmt)) {
    return cap(
      ctx,
      stmt,
      evaluate(ctx, state, stmt.expression).flatMap((guard) => {
        if (guard.thrown) return [completion(guard.state, "throw", guard.value)]
        const then = assume(ctx, guard.state, guard.value, true, stmt.expression).flatMap((branch) => executeStatement(ctx, branch, stmt.thenStatement))
        const otherwise = assume(ctx, guard.state, guard.value, false, stmt.expression).flatMap((branch) =>
          stmt.elseStatement ? executeStatement(ctx, branch, stmt.elseStatement) : [completion(branch)]
        )
        return [...then, ...otherwise]
      })
    )
  }
  if (api.isTryStatement(stmt)) return executeTry(ctx, state, stmt, executeStatement)
  if (api.isSwitchStatement(stmt)) return executeSwitch(ctx, state, stmt)
  if (api.isIterationStatement(stmt, false)) return executeLoop(ctx, state, stmt, executeStatement)
  if (api.isBreakStatement(stmt)) return [completion(state, "break", undefined, stmt.label?.text)]
  if (api.isContinueStatement(stmt)) return [completion(state, "continue", undefined, stmt.label?.text)]
  if (api.isLabeledStatement(stmt)) {
    const rows = api.isIterationStatement(stmt.statement, false)
      ? executeLoop(ctx, state, stmt.statement, executeStatement, stmt.label.text)
      : executeStatement(ctx, state, stmt.statement)
    return rows.map((row) => (row.kind === "break" && row.label === stmt.label.text ? completion(row.state) : row))
  }
  if (api.isEnumDeclaration(stmt)) {
    const symbol = resolveIdentifier(ctx, stmt.name)
    if (symbol) state.cells.set(allocateBinding(ctx, symbol), makeEnum(ctx, state, stmt))
    return [completion(state)]
  }
  if (api.isExportAssignment(stmt)) {
    const symbol = defaultSymbol(ctx)
    return evaluate(ctx, state, stmt.expression).map((row) => {
      if (row.thrown) return completion(row.state, "throw", row.value)
      if (symbol) row.state.cells.set(allocateBinding(ctx, symbol), row.value)
      return completion(row.state)
    })
  }
  if (
    api.isImportDeclaration(stmt) ||
    api.isExportDeclaration(stmt) ||
    api.isFunctionDeclaration(stmt) ||
    api.isInterfaceDeclaration(stmt) ||
    api.isTypeAliasDeclaration(stmt) ||
    api.isEmptyStatement(stmt) ||
    api.isDebuggerStatement(stmt)
  )
    return [completion(state)]
  markOpen(ctx, stmt, `Statement ${api.SyntaxKind[stmt.kind]} is outside translation control-flow lowering.`)
  state.provisional = true
  return [completion(state)]
}

const executeFunction = (caller: Context, start: State, row: Step, closure: Closure, ctx: Context): Step[] => {
  const { ts: api } = caller.execution.program
  if (row.thrown) return [row]
  const body = closure.declaration.body
  if (!body) return [{ state: row.state, value: opaque("unavailable helper body") }]
  const async = !!(api.getCombinedModifierFlags(closure.declaration) & api.ModifierFlags.Async)
  const result = api.isBlock(body)
    ? executeList(ctx, row.state, body.statements).map((item) => ({
        state: item.state,
        value: item.kind === "next" ? undefined : item.value,
        ...(item.kind === "throw" ? { thrown: true as const } : {}),
      }))
    : evaluate(ctx, row.state, body)
  if (!async) return result
  return result.map((item): Step => {
    const before = ctx.asyncFrame === undefined ? undefined : item.state.firstAwaits.get(ctx.asyncFrame)
    if (before) {
      const after = item.state
      const cellEffect = [...start.cells.keys()].some((key) => before.cells.get(key) !== after.cells.get(key))
      const heapEffect = [...start.heap.keys()].some((key) => before.heap.get(key) !== after.heap.get(key))
      const configEffect = [...after.configurations].some(([key, value]) => value !== before.configurations.get(key))
      if (cellEffect || heapEffect || configEffect) {
        markOpen(ctx, closure.declaration, "An async helper changes shared translation state after suspension. Other tasks can run before its continuation.")
      }
      return {
        state: fork(before),
        value: { kind: "promise", value: item.value, ...(item.thrown ? { rejected: true } : {}), continuation: { before, after } },
      }
    }
    return {
      state: item.state,
      value:
        !item.thrown && typeof item.value === "object" && item.value?.kind === "promise"
          ? item.value
          : { kind: "promise", value: item.value, ...(item.thrown ? { rejected: true } : {}) },
    }
  })
}

const invoke = (caller: Context, state: State, callSite: ts.Node, closure: Closure, args: readonly Value[] | undefined, receiver?: Value): Step[] => {
  const { ts: api, checker } = caller.execution.program
  const decl = closure.declaration
  if (caller.depth >= MAX_CALL_DEPTH) {
    markOpen(caller, callSite, `Translation analysis exceeded ${MAX_CALL_DEPTH} nested calls.`)
    return [{ state, value: opaque("translation helper recursion bound") }]
  }
  if (decl.asteriskToken) {
    markOpen(caller, callSite, "Generator helpers require an unmodeled generator execution state.")
    return [{ state, value: opaque("generator helper") }]
  }
  const async = !!(api.getCombinedModifierFlags(decl) & api.ModifierFlags.Async)
  const externalInitial = async ? fork(state) : state
  const env = { cells: new Map<ts.Symbol, number>(), parent: closure.env, isFunction: true, module: decl.getSourceFile() }
  const ctx: Context = {
    execution: caller.execution,
    env,
    depth: caller.depth + 1,
    thisValue: api.isArrowFunction(decl) ? closure.thisValue : receiver,
    asyncFrame: async ? caller.execution.nextId++ : caller.asyncFrame,
    asyncEnv: async ? env : caller.asyncEnv,
    ...(caller.catchUnknown ? { catchUnknown: true } : {}),
  }
  if (api.isFunctionExpression(decl) && decl.name) {
    const symbol = resolveIdentifier(ctx, decl.name)
    if (symbol) state.cells.set(allocateBinding(ctx, symbol), closure)
  }
  if (decl.body) hoistVars(ctx, state, decl.body)
  state.path = [...state.path, `${at(ctx, decl)} enter`]
  let rows: Step[] = [{ state, value: undefined }]
  for (const [index, parameter] of decl.parameters.entries()) {
    if (api.isIdentifier(parameter.name) && parameter.name.text === "this") continue
    rows = cap(
      ctx,
      parameter,
      rows.flatMap((row): Step[] => {
        if (row.thrown) return [row]
        let values: Step[]
        if (args) {
          values = [{ state: row.state, value: parameter.dotDotDotToken ? arrayOf(ctx, row.state, args.slice(index)) : args[index] }]
        } else if (legacyParameter(ctx, parameter)) {
          values = [{ state: row.state, value: legacyParameter(ctx, parameter) }]
        } else {
          const type = checker.getTypeAtLocation(parameter.name)
          const name = api.isIdentifier(parameter.name) ? parameter.name.text : `parameter${index + 1}`
          values = typedInput(ctx, row.state, parameter, name, type)
          if (parameter.initializer && values.every((item) => item.value !== undefined)) values.unshift({ state: fork(row.state), value: undefined })
        }
        return values.flatMap((item) => {
          const initialized = item.value === undefined && parameter.initializer ? evaluate(ctx, item.state, parameter.initializer) : [item]
          return initialized.flatMap((input) => (input.thrown ? [input] : bindPattern(ctx, input.state, parameter.name, input.value)))
        })
      })
    )
  }
  return cap(
    ctx,
    callSite,
    rows.flatMap((row) => executeFunction(caller, externalInitial, row, closure, ctx))
  )
}

export const invokeClosure = (ctx: Context, state: State, callSite: ts.Node, closure: Closure, args: readonly Value[], receiver?: Value): Step[] =>
  invoke(ctx, state, callSite, closure, args, receiver)

export const invokeExternalClosure = (ctx: Context, state: State, closure: Closure, receiver?: Value): Step[] =>
  invoke(ctx, state, closure.declaration, closure, undefined, receiver)
