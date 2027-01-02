import type { Statement } from "../../../lang/ts"
import { Unsupported } from "./model"
import { type DomVm, type Eval } from "./vm"
import { Collection, JsError, Scope, normal, truth, type Flow, type Value } from "./values"

export const executeBlock = async function* (vm: DomVm, statements: readonly Statement[], scope: Scope): Eval<Flow> {
  await vm.installFunctions(statements, scope)
  for (const statement of statements) {
    const result = yield* executeStatement(vm, statement, scope)
    if (result.kind !== "normal") return result
  }
  return normal
}

export const executeStatement = async function* (vm: DomVm, statement: Statement, scope: Scope): Eval<Flow> {
  const { ts } = vm
  const site = vm.site(statement)
  vm.step(statement)
  if (ts.isBlock(statement)) return yield* executeBlock(vm, statement.statements, new Scope(scope))
  if (ts.isExpressionStatement(statement)) {
    yield* vm.evaluate(statement.expression, scope)
    return normal
  }
  if (ts.isVariableStatement(statement)) {
    if (ts.getCombinedModifierFlags(statement.declarationList.declarations[0]!) & ts.ModifierFlags.Ambient) return normal
    if ((statement.declarationList.flags & ts.NodeFlags.Using) !== 0) throw new Unsupported(site, "Resource disposal requires a lexical lifetime model.")
    for (const declaration of statement.declarationList.declarations) {
      yield* vm.bind(declaration.name, declaration.initializer === undefined ? undefined : yield* vm.evaluate(declaration.initializer, scope), scope)
    }
    return normal
  }
  if (ts.isIfStatement(statement)) {
    const condition = truth(yield* vm.evaluate(statement.expression, scope), site)
    const chosen = condition ? statement.thenStatement : statement.elseStatement
    return chosen === undefined ? normal : yield* executeStatement(vm, chosen, scope)
  }
  if (ts.isReturnStatement(statement)) return { kind: "return", value: statement.expression === undefined ? undefined : yield* vm.evaluate(statement.expression, scope) }
  if (ts.isThrowStatement(statement)) throw new JsError(yield* vm.evaluate(statement.expression, scope))
  if (ts.isBreakStatement(statement) || ts.isContinueStatement(statement)) {
    if (statement.label !== undefined) throw new Unsupported(site, "A labeled loop exit needs a labeled continuation.")
    return { kind: ts.isBreakStatement(statement) ? "break" : "continue" }
  }
  if (ts.isTryStatement(statement)) {
    let result: Flow = normal
    let thrown: JsError | undefined
    try {
      try {
        result = yield* executeStatement(vm, statement.tryBlock, scope)
      } catch (error) {
        if (!(error instanceof JsError) || statement.catchClause === undefined) throw error
        const frame = new Scope(scope)
        if (statement.catchClause.variableDeclaration !== undefined) yield* vm.bind(statement.catchClause.variableDeclaration.name, error.value, frame)
        result = yield* executeStatement(vm, statement.catchClause.block, frame)
      }
    } catch (error) {
      if (!(error instanceof JsError)) throw error
      thrown = error
    }
    if (statement.finallyBlock !== undefined) {
      const cleanup = yield* executeStatement(vm, statement.finallyBlock, scope)
      if (cleanup.kind !== "normal") return cleanup
    }
    if (thrown !== undefined) throw thrown
    return result
  }
  if (ts.isSwitchStatement(statement)) {
    const input = yield* vm.evaluate(statement.expression, scope)
    const clauses = statement.caseBlock.clauses
    let entry = -1
    let fallback = -1
    for (const [index, clause] of clauses.entries()) {
      if (ts.isDefaultClause(clause)) fallback = index
      if (ts.isCaseClause(clause) && (yield* vm.evaluate(clause.expression, scope)) === input) {
        entry = index
        break
      }
    }
    const chosen = entry < 0 ? fallback : entry
    if (chosen < 0) return normal
    const frame = new Scope(scope)
    for (const clause of clauses.slice(chosen)) {
      const flow = yield* executeBlock(vm, clause.statements, frame)
      if (flow.kind === "break") return normal
      if (flow.kind !== "normal") return flow
    }
    return normal
  }
  if (ts.isForOfStatement(statement)) {
    if (statement.awaitModifier !== undefined) throw new Unsupported(site, "Async iteration needs a producer/consumer scheduling model.")
    const iterable = yield* vm.evaluate(statement.expression, scope)
    const isList = iterable instanceof Collection || Array.isArray(iterable)
    const items = isList ? undefined : vm.iterable(iterable, site)
    const collection = iterable instanceof Collection ? iterable : Array.isArray(iterable) ? vm.live.arrays.get(iterable) : undefined
    const scan = vm.live.enter(statement)
    let exhausted = false
    try {
      for (let index = 0; ; index += 1) {
        vm.step(statement)
        scan.phase = "guard"
        const length = collection !== undefined ? vm.live.collectionLength(collection, statement.expression) : Array.isArray(iterable) ? iterable.length : items!.length
        const next = index < length
        vm.live.compare(statement.expression, "<", index, length, next)
        if (!next) {
          exhausted = true
          return normal
        }
        scan.phase = "body"
        const value: Value = collection !== undefined ? vm.live.index(collection, index) : Array.isArray(iterable) ? iterable[index] : items![index]
        const frame = new Scope(scope)
        if (ts.isVariableDeclarationList(statement.initializer)) {
          const binding = statement.initializer.declarations[0]
          if (binding === undefined) throw new Unsupported(site, "Malformed for-of iteration binding.")
          const owner = (statement.initializer.flags & ts.NodeFlags.BlockScoped) !== 0 ? frame : scope
          yield* vm.bind(binding.name, value, owner)
        } else (yield* vm.reference(statement.initializer, scope)).set(value)
        const result = yield* executeStatement(vm, statement.statement, frame)
        if (result.kind === "return") return result
        if (result.kind === "break") return normal
      }
    } finally {
      vm.live.exit(scan, exhausted)
    }
  }
  if (ts.isForStatement(statement) || ts.isWhileStatement(statement) || ts.isDoStatement(statement)) {
    const forStatement = ts.isForStatement(statement)
    const doWhile = ts.isDoStatement(statement)
    let frame = forStatement ? new Scope(scope) : scope
    let perIteration = false
    if (forStatement && statement.initializer !== undefined) {
      if (ts.isVariableDeclarationList(statement.initializer)) {
        perIteration = (statement.initializer.flags & ts.NodeFlags.BlockScoped) !== 0
        for (const binding of statement.initializer.declarations)
          yield* vm.bind(binding.name, binding.initializer === undefined ? undefined : yield* vm.evaluate(binding.initializer, frame), perIteration ? frame : scope)
      } else yield* vm.evaluate(statement.initializer, frame)
    }
    const condition = forStatement ? statement.condition : statement.expression
    const scan = vm.live.enter(statement)
    let exhausted = false
    let first = true
    try {
      for (;;) {
        vm.step(statement)
        scan.phase = "guard"
        if ((!doWhile || !first) && condition !== undefined && !truth(yield* vm.evaluate(condition, frame), site)) {
          exhausted = true
          return normal
        }
        first = false
        scan.phase = "body"
        const flow = yield* executeStatement(vm, statement.statement, frame)
        if (flow.kind === "break") return normal
        if (flow.kind === "return") return flow
        scan.phase = "increment"
        if (perIteration) {
          const next = new Scope(scope)
          for (const [key, value] of frame.slots) next.slots.set(key, value)
          frame = next
        }
        if (forStatement && statement.incrementor !== undefined) yield* vm.evaluate(statement.incrementor, frame)
      }
    } finally {
      vm.live.exit(scan, exhausted)
    }
  }
  if (ts.isEmptyStatement(statement) || ts.isFunctionDeclaration(statement) || ts.isTypeAliasDeclaration(statement) || ts.isInterfaceDeclaration(statement)) return normal
  throw new Unsupported(site, `Statement '${ts.SyntaxKind[statement.kind]}' is outside the DOM model.`)
}
