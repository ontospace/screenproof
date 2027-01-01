import { forEachChildAsync } from "../../../lang/ts/async"
import type { BindingName, Block, Expression, Node, Statement, VariableDeclarationList } from "../../../lang/ts"
import { Opaque } from "./model"
import { ListValue, LoopControl, RecordValue, Return, Scope, ScriptThrow, isScalar, prop, runAction, scalar, truth, undef, type Run, type Value } from "./values"
import type { Frame, Vm } from "./vm"

export const declarePattern = async (vm: Vm, binding: BindingName, scope: Scope, constant: boolean, initial?: Value): Promise<void> => {
  if (vm.ts.isIdentifier(binding)) scope.declare(await vm.key(binding), constant, initial)
  else for (const entry of binding.elements) if (!vm.ts.isOmittedExpression(entry)) await declarePattern(vm, entry.name!, scope, constant, initial)
}

export const bind = async function* (vm: Vm, name: BindingName, value: Value, frame: Frame, destination = frame.scope): Run<void> {
  const { ts } = vm
  if (ts.isIdentifier(name)) {
    destination.initialize(await vm.key(name), value)
    return
  }
  const object = ts.isObjectBindingPattern(name)
  const used = new Set<string>()
  for (const [index, entry] of name.elements.entries()) {
    if (ts.isOmittedExpression(entry)) continue
    let part: Value
    if (entry.dotDotDotToken !== undefined) {
      if (object && value instanceof RecordValue && value.type === "object") {
        const remaining = new RecordValue()
        for (const [property, element] of value.properties) if (!used.has(property)) remaining.properties.set(property, element)
        part = remaining
      } else if (!object && value instanceof ListValue) part = new ListValue(value.elements.slice(index))
      else throw new Opaque(entry, "Destructuring rest depends on an unresolved iterator or object shape.")
    } else {
      const field = object ? yield* vm.property(entry.propertyName ?? entry.name!, frame) : String(index)
      used.add(field)
      part = yield* vm.get(value, field, entry, frame)
    }
    yield* bind(vm, entry.name!, isScalar(part) && part.raw === undefined && entry.initializer !== undefined ? yield* vm.eval(entry.initializer, frame) : part, frame, destination)
  }
}

export const prepare = async (vm: Vm, statements: readonly Statement[], frame: Frame): Promise<void> => {
  const { ts } = vm
  for (const item of statements) {
    if (ts.isFunctionDeclaration(item) && item.name !== undefined && item.body !== undefined) {
      const name = await vm.key(item.name)
      frame.scope.declare(name, false, await vm.closure(item, frame))
    } else if (ts.isVariableStatement(item) && (item.declarationList.flags & ts.NodeFlags.BlockScoped) !== 0) {
      const constant = (item.declarationList.flags & ts.NodeFlags.Const) !== 0
      for (const binding of item.declarationList.declarations) await declarePattern(vm, binding.name, frame.scope, constant)
    }
  }
}

export const prepareVars = async (vm: Vm, body: Node, frame: Frame): Promise<void> => {
  const { ts } = vm
  const walk = async (node: Node): Promise<void> => {
    if (node !== body && ts.isFunctionLike(node)) return
    if (ts.isVariableDeclarationList(node) && (node.flags & ts.NodeFlags.BlockScoped) === 0) {
      for (const binding of node.declarations) await declarePattern(vm, binding.name, frame.vars, false, undef)
    }
    await forEachChildAsync(node, walk)
  }
  await walk(body)
}

const variables = async function* (vm: Vm, list: VariableDeclarationList, frame: Frame): Run<void> {
  if ((list.flags & vm.ts.NodeFlags.Using) !== 0) throw new Opaque(list, "Resource disposal needs a separate host lifetime.")
  const vars = (list.flags & vm.ts.NodeFlags.BlockScoped) === 0
  for (const decl of list.declarations) {
    if (vars && decl.initializer === undefined) continue
    yield* bind(vm, decl.name, decl.initializer === undefined ? undef : yield* vm.eval(decl.initializer, frame), frame, vars ? frame.vars : frame.scope)
  }
}

export const block = async function* (vm: Vm, body: Block, frame: Frame): Run<void> {
  const inner = vm.scope(frame)
  await prepare(vm, body.statements, inner)
  for (const item of body.statements) yield* statement(vm, item, inner)
}

const loopBody = async function* (vm: Vm, body: Statement, frame: Frame): Run<boolean> {
  try {
    yield* statement(vm, body, frame)
    return true
  } catch (error) {
    if (error instanceof LoopControl) return error.kind === "continue"
    throw error
  }
}

const forLoop = async function* (vm: Vm, item: import("../../../lang/ts").ForStatement, frame: Frame): Run<void> {
  const { ts } = vm
  let local = vm.scope(frame)
  const initialization = item.initializer
  const declared = initialization !== undefined && ts.isVariableDeclarationList(initialization) ? initialization : undefined
  const localBindings = declared !== undefined && (declared.flags & ts.NodeFlags.BlockScoped) !== 0
  if (declared !== undefined) {
    if (localBindings) for (const declaration of declared.declarations) await declarePattern(vm, declaration.name, local.scope, (declared.flags & ts.NodeFlags.Const) !== 0)
    yield* variables(vm, declared, local)
  } else if (initialization !== undefined) yield* vm.eval(initialization as Expression, local)
  while (true) {
    const test = item.condition === undefined ? scalar(true) : yield* vm.eval(item.condition, local)
    if (!truth(test, item.condition ?? item)) return
    if (!(yield* loopBody(vm, item.statement, vm.branch(local, test)))) return
    if (localBindings) {
      const next = vm.scope(frame)
      for (const [key, binding] of local.scope.bindings) next.scope.declare(key, binding.readonly, binding.value)
      local = next
    }
    if (item.incrementor !== undefined) yield* vm.eval(item.incrementor, local)
  }
}

export const statement = async function* (vm: Vm, stmt: Statement, frame: Frame): Run<void> {
  const { ts } = vm
  vm.schedule.tick()
  if (ts.isBlock(stmt)) yield* block(vm, stmt, frame)
  else if (ts.isVariableStatement(stmt)) yield* variables(vm, stmt.declarationList, frame)
  else if (ts.isExpressionStatement(stmt)) yield* vm.eval(stmt.expression, frame)
  else if (ts.isReturnStatement(stmt)) throw new Return(stmt.expression === undefined ? undef : yield* vm.eval(stmt.expression, frame))
  else if (ts.isThrowStatement(stmt)) {
    const value = yield* vm.eval(stmt.expression, frame)
    const name = prop(value, "name")
    throw new ScriptThrow(value, isScalar(name) && typeof name.raw === "string" ? name.raw : "Error")
  } else if (ts.isIfStatement(stmt)) {
    const condition = yield* vm.eval(stmt.expression, frame)
    const branch = truth(condition, stmt.expression) ? stmt.thenStatement : stmt.elseStatement
    if (branch !== undefined) yield* statement(vm, branch, vm.branch(frame, condition))
  } else if (ts.isTryStatement(stmt)) {
    let opaque = false
    try {
      yield* block(vm, stmt.tryBlock, frame)
    } catch (error) {
      if (!(error instanceof ScriptThrow) && !(error instanceof Return) && !(error instanceof LoopControl)) opaque = true
      if (!(error instanceof ScriptThrow) || stmt.catchClause === undefined) throw error
      const inner = vm.scope(frame)
      const binding = stmt.catchClause.variableDeclaration
      if (binding !== undefined) yield* bind(vm, binding.name, error.value, inner)
      yield* block(vm, stmt.catchClause.block, inner)
    } finally {
      // Exploration requests can unwind this prefix. Do not run later
      // author code until a real JavaScript completion reaches it.
      if (!opaque && stmt.finallyBlock !== undefined) yield* block(vm, stmt.finallyBlock, frame)
    }
  } else if (ts.isWhileStatement(stmt) || ts.isDoStatement(stmt)) {
    let first = ts.isDoStatement(stmt)
    while (true) {
      const test = first ? scalar(true) : yield* vm.eval(stmt.expression, frame)
      first = false
      if (!truth(test, stmt.expression) || !(yield* loopBody(vm, stmt.statement, vm.branch(frame, test)))) return
    }
  } else if (ts.isForStatement(stmt)) yield* forLoop(vm, stmt, frame)
  else if (ts.isForOfStatement(stmt)) {
    const source = yield* vm.eval(stmt.expression, frame)
    const iterable = source instanceof ListValue ? source.elements : isScalar(source) && typeof source.raw === "string" ? [...source.raw].map((ch) => scalar(ch)) : undefined
    if (iterable === undefined || stmt.awaitModifier !== undefined) throw new Opaque(stmt, "For-of iteration needs a known synchronous iterator.")
    for (const value of iterable) {
      const inner = vm.scope(frame)
      if (ts.isVariableDeclarationList(stmt.initializer)) {
        const declaration = stmt.initializer.declarations[0]
        if (declaration === undefined) throw new Opaque(stmt, "The loop binding is missing.")
        const destination = (stmt.initializer.flags & ts.NodeFlags.BlockScoped) === 0 ? frame.vars : inner.scope
        yield* bind(vm, declaration.name, value, inner, destination)
      } else yield* runAction((yield* vm.reference(stmt.initializer, inner)).set(value))
      if (!(yield* loopBody(vm, stmt.statement, inner))) return
    }
  } else if (ts.isBreakStatement(stmt) || ts.isContinueStatement(stmt)) {
    if (stmt.label !== undefined) throw new Opaque(stmt, "Labeled control flow is outside this projection.")
    throw new LoopControl(ts.isBreakStatement(stmt) ? "break" : "continue")
  } else if (
    !ts.isFunctionDeclaration(stmt) &&
    !ts.isEmptyStatement(stmt) &&
    !ts.isImportDeclaration(stmt) &&
    !ts.isExportDeclaration(stmt) &&
    !ts.isTypeAliasDeclaration(stmt) &&
    !ts.isInterfaceDeclaration(stmt)
  )
    throw new Opaque(stmt, `Cannot lower ${ts.SyntaxKind[stmt.kind]} in a browser script.`)
}
