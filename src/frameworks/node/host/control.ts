import { forEachChildAsync } from "../../../lang/ts/async"
import type { BindingName, Block, FunctionLikeDeclaration, Node, Statement, VariableDeclarationList } from "../../../lang/ts"
import type { TsModule } from "../../../verify/ast-utils"
import { emit } from "./emitter"
import { Environment, RuntimeThrow, Uninitialized, isRef, isText, textOf, normal, type Code, type Flow, type Value } from "./model"
import { asPromise } from "./scheduler"
import { destroyStream } from "./streams"
import type { Vm } from "./vm"

const names = (vm: Vm, node: BindingName): readonly BindingName[] =>
  vm.runtime.ts.isIdentifier(node) ? [node] : node.elements.flatMap((element) => (vm.runtime.ts.isBindingElement(element) ? names(vm, element.name!) : []))

export const strictDirective = (ts: TsModule, body: readonly Statement[]): boolean => {
  for (const statement of body) {
    if (!ts.isExpressionStatement(statement) || !ts.isStringLiteral(statement.expression)) return false
    const text = statement.expression.getText()
    if (text === "'use strict'" || text === '"use strict"') return true
  }
  return false
}

export const declare = async (vm: Vm, name: BindingName, env: Environment, value: Value | typeof Uninitialized, readOnly = false): Promise<void> => {
  for (const identifier of names(vm, name)) {
    const key = await vm.runtime.sourceBinding(identifier)
    if (!env.values.has(key)) env.values.set(key, { value })
    if (readOnly) env.readOnly.add(key)
  }
}

export const bind = async function* (vm: Vm, node: BindingName, env: Environment, value: Value): Code<void> {
  const r = vm.runtime
  const ts = r.ts
  if (ts.isIdentifier(node)) {
    const key = await r.sourceBinding(node)
    const slot = env.find(key)
    if (slot === undefined) env.values.set(key, { value })
    else slot.value = value
    return
  }
  const array = ts.isArrayBindingPattern(node)
  for (let index = 0; index < node.elements.length; index++) {
    const entry = node.elements[index]!
    if (!ts.isBindingElement(entry)) continue
    let picked: Value
    if (entry.dotDotDotToken !== undefined && array) {
      const items = vm.iterable(value, entry)
      picked = r.alloc("array", { items: items.slice(index) })
    } else if (entry.dotDotDotToken !== undefined) return r.unsupported(entry, "Object rest requires a modeled property enumeration.")
    else {
      const key = array ? String(index) : entry.propertyName === undefined ? entry.name!.getText() : yield* vm.propertyName(entry.propertyName, env)
      picked = vm.get(value, key, entry)
    }
    if (picked === undefined && entry.initializer !== undefined) picked = yield* vm.expr(entry.initializer, env)
    yield* bind(vm, entry.name!, env, picked)
  }
}

const ambient = (vm: Vm, stmt: import("../../../lang/ts").VariableStatement): boolean =>
  stmt.modifiers?.some((token) => token.kind === vm.runtime.ts.SyntaxKind.DeclareKeyword) ?? false

const redeclarable = (vm: Vm, list: VariableDeclarationList): boolean => (list.flags & vm.runtime.ts.NodeFlags.BlockScoped) === 0

export const hoist = async (vm: Vm, stmts: readonly Statement[], env: Environment): Promise<void> => {
  const ts = vm.runtime.ts
  for (const stmt of stmts) {
    if (ts.isFunctionDeclaration(stmt) && stmt.name !== undefined && stmt.body !== undefined) {
      const key = await vm.runtime.sourceBinding(stmt.name)
      const existing = env.values.get(key)
      const fn = vm.runtime.closure(stmt, env)
      if (existing === undefined) env.values.set(key, { value: fn })
      else existing.value = fn
    } else if (ts.isVariableStatement(stmt)) {
      if (ambient(vm, stmt)) continue
      const declarations = stmt.declarationList
      if (!redeclarable(vm, declarations))
        for (const declarator of declarations.declarations) await declare(vm, declarator.name, env, Uninitialized, (declarations.flags & ts.NodeFlags.Const) !== 0)
    } else if (ts.isClassDeclaration(stmt) && stmt.name !== undefined) await declare(vm, stmt.name, env, Uninitialized)
  }
}

const declarations = async function* (vm: Vm, list: VariableDeclarationList, env: Environment): Code<void> {
  const r = vm.runtime
  if ((list.flags & r.ts.NodeFlags.Using) !== 0) return r.unsupported(list, "This resource disposal needs a modeled lifetime.")
  for (const entry of list.declarations) {
    const value = entry.initializer === undefined ? undefined : yield* vm.expr(entry.initializer, env)
    if (entry.initializer !== undefined || !redeclarable(vm, list)) yield* bind(vm, entry.name, env, value)
  }
}

/** Hoist function-scoped var into the function cell even across a branch. */
export const hoistVar = async (vm: Vm, block: Node, env: Environment): Promise<void> => {
  const ts = vm.runtime.ts
  const walk = async (node: Node): Promise<void> => {
    if (node !== block && (ts.isFunctionLike(node) || ts.isClassLike(node))) return
    if (ts.isVariableStatement(node) && ambient(vm, node)) return
    if (ts.isVariableDeclarationList(node) && redeclarable(vm, node)) for (const entry of node.declarations) await declare(vm, entry.name, env, undefined)
    await forEachChildAsync(node, walk)
  }
  await walk(block)
}

export const statements = async function* (vm: Vm, stmts: readonly Statement[], env: Environment): Code<Flow> {
  await hoist(vm, stmts, env)
  for (const statement of stmts) {
    const flow = yield* execute(vm, statement, env)
    if (flow.kind !== "normal") return flow
  }
  return normal
}

export const block = async function* (vm: Vm, node: Block, env: Environment): Code<Flow> {
  return yield* statements(vm, node.statements, new Environment(env, env.receiver))
}

const executeTry = async function* (vm: Vm, stmt: import("../../../lang/ts").TryStatement, env: Environment): Code<Flow> {
  const r = vm.runtime
  let flow: Flow = normal
  let abrupt: RuntimeThrow | undefined
  try {
    flow = yield* block(vm, stmt.tryBlock, env)
  } catch (error) {
    if (!(error instanceof RuntimeThrow)) throw error
    if (stmt.catchClause === undefined) abrupt = error
    else {
      const caught = error.value
      const catcher = new Environment(env, env.receiver)
      try {
        if (stmt.catchClause.variableDeclaration !== undefined) yield* bind(vm, stmt.catchClause.variableDeclaration.name, catcher, caught)
        flow = yield* block(vm, stmt.catchClause.block, catcher)
        if (isRef(caught)) r.handledErrors.add(caught.id)
      } catch (later) {
        if (!(later instanceof RuntimeThrow)) throw later
        abrupt = later
      }
    }
  }
  if (stmt.finallyBlock !== undefined) {
    const cleanup = yield* block(vm, stmt.finallyBlock, env)
    if (cleanup.kind !== "normal") {
      if (isRef(abrupt?.value)) r.handledErrors.add(abrupt.value.id)
      return cleanup
    }
  }
  if (abrupt !== undefined) throw abrupt
  return flow
}

const forOf = async function* (vm: Vm, stmt: import("../../../lang/ts").ForOfStatement, env: Environment): Code<Flow> {
  const r = vm.runtime
  const ts = r.ts
  const iterable = yield* vm.expr(stmt.expression, env)
  const asynchronous = stmt.awaitModifier !== undefined
  const stream = asynchronous && isRef(iterable) ? r.object(iterable).stream : undefined
  if (stream !== undefined && (stream.sourceItems === undefined || stream.flowing))
    return r.unsupported(stmt, "This readable async iterator needs a non-flowing finite source or its awaited read transitions.")
  const items = stream?.sourceItems ?? vm.iterable(iterable, stmt.expression)
  let exhausted = false
  try {
    for (let index = stream?.readIndex ?? 0; index < items.length; index++) {
      r.step(stmt)
      const part = items[index]
      if (stream !== undefined) stream.readIndex = index + 1
      const value = asynchronous ? yield { promise: asPromise(r, part), node: stmt.expression } : part
      const loop = new Environment(env, env.receiver)
      if (ts.isVariableDeclarationList(stmt.initializer)) {
        const decl = stmt.initializer.declarations[0]
        if (decl === undefined) return r.unsupported(stmt, "The iteration binding is missing.")
        if (!redeclarable(vm, stmt.initializer)) await declare(vm, decl.name, loop, Uninitialized, (stmt.initializer.flags & ts.NodeFlags.Const) !== 0)
        yield* bind(vm, decl.name, loop, value)
      } else yield* vm.assign(stmt.initializer, env, value)
      const flow = yield* execute(vm, stmt.statement, loop)
      if (flow.kind === "return") return flow
      if (flow.kind === "break") return normal
    }
    if (asynchronous) yield { promise: asPromise(r, undefined), node: stmt.expression }
    exhausted = true
    if (stream !== undefined && isRef(iterable) && !stream.endEmitted) {
      stream.readDone = true
      stream.endEmitted = true
      yield* emit(vm, iterable, "end", [], stmt.expression)
    }
    return normal
  } finally {
    if (stream !== undefined && isRef(iterable) && !exhausted) destroyStream(vm, iterable, undefined, stmt.expression)
  }
}

const forLoop = async function* (vm: Vm, stmt: import("../../../lang/ts").ForStatement, env: Environment): Code<Flow> {
  const ts = vm.runtime.ts
  let loop = new Environment(env, env.receiver)
  const lexical = stmt.initializer !== undefined && ts.isVariableDeclarationList(stmt.initializer) && !redeclarable(vm, stmt.initializer)
  if (stmt.initializer !== undefined) {
    if (ts.isVariableDeclarationList(stmt.initializer)) {
      if (lexical) for (const entry of stmt.initializer.declarations) await declare(vm, entry.name, loop, Uninitialized, (stmt.initializer.flags & ts.NodeFlags.Const) !== 0)
      yield* declarations(vm, stmt.initializer, loop)
    } else yield* vm.expr(stmt.initializer, loop)
  }
  while (stmt.condition === undefined || vm.runtime.bool(yield* vm.expr(stmt.condition, loop))) {
    vm.runtime.step(stmt)
    const outcome = yield* execute(vm, stmt.statement, loop)
    if (outcome.kind === "return") return outcome
    if (outcome.kind === "break") break
    if (lexical) {
      const post = new Environment(env, env.receiver)
      for (const [key, cell] of loop.values) post.values.set(key, { value: cell.value })
      for (const key of loop.readOnly) post.readOnly.add(key)
      loop = post
    }
    if (stmt.incrementor !== undefined) yield* vm.expr(stmt.incrementor, loop)
  }
  return normal
}

const whileLoop = async function* (vm: Vm, stmt: import("../../../lang/ts").WhileStatement | import("../../../lang/ts").DoStatement, env: Environment): Code<Flow> {
  let first = vm.runtime.ts.isDoStatement(stmt)
  while (first || vm.runtime.bool(yield* vm.expr(stmt.expression, env))) {
    first = false
    vm.runtime.step(stmt)
    const outcome = yield* execute(vm, stmt.statement, env)
    if (outcome.kind === "return") return outcome
    if (outcome.kind === "break") break
  }
  return normal
}

const switchFlow = async function* (vm: Vm, stmt: import("../../../lang/ts").SwitchStatement, env: Environment): Code<Flow> {
  const { ts } = vm.runtime
  const checked = yield* vm.expr(stmt.expression, env)
  const local = new Environment(env, env.receiver)
  const clauses = stmt.caseBlock.clauses
  await hoist(
    vm,
    clauses.flatMap((clause) => [...clause.statements]),
    local
  )
  let selected = clauses.length
  let fallback = clauses.length
  for (let index = 0; index < clauses.length; index++) {
    const clause = clauses[index]!
    if (ts.isDefaultClause(clause)) fallback = index
    else if (vm.equal(checked, yield* vm.expr(clause.expression, local))) {
      selected = index
      break
    }
  }
  for (let index = selected === clauses.length ? fallback : selected; index < clauses.length; index++) {
    for (const statement of clauses[index]!.statements) {
      const flow = yield* execute(vm, statement, local)
      if (flow.kind === "break") return normal
      if (flow.kind !== "normal") return flow
    }
  }
  return normal
}

export const execute = async function* (vm: Vm, stmt: Statement, env: Environment): Code<Flow> {
  const r = vm.runtime
  const ts = r.ts
  r.step(stmt)
  if (ts.isBlock(stmt)) return yield* block(vm, stmt, env)
  if (ts.isVariableStatement(stmt)) {
    if (!ambient(vm, stmt)) yield* declarations(vm, stmt.declarationList, env)
  } else if (ts.isExpressionStatement(stmt)) yield* vm.expr(stmt.expression, env)
  else if (ts.isReturnStatement(stmt)) return { kind: "return", value: stmt.expression === undefined ? undefined : yield* vm.expr(stmt.expression, env) }
  else if (ts.isThrowStatement(stmt)) throw new RuntimeThrow(yield* vm.expr(stmt.expression, env))
  else if (ts.isIfStatement(stmt)) {
    if (r.bool(yield* vm.expr(stmt.expression, env))) return yield* execute(vm, stmt.thenStatement, env)
    if (stmt.elseStatement !== undefined) return yield* execute(vm, stmt.elseStatement, env)
  } else if (ts.isForOfStatement(stmt)) return yield* forOf(vm, stmt, env)
  else if (ts.isForStatement(stmt)) return yield* forLoop(vm, stmt, env)
  else if (ts.isWhileStatement(stmt) || ts.isDoStatement(stmt)) return yield* whileLoop(vm, stmt, env)
  else if (ts.isTryStatement(stmt)) return yield* executeTry(vm, stmt, env)
  else if (ts.isSwitchStatement(stmt)) return yield* switchFlow(vm, stmt, env)
  else if (ts.isBreakStatement(stmt) && stmt.label === undefined) return { kind: "break" }
  else if (ts.isContinueStatement(stmt) && stmt.label === undefined) return { kind: "continue" }
  else if (ts.isExportAssignment(stmt)) vm.defaultExport(stmt, yield* vm.expr(stmt.expression, env))
  else if (
    !ts.isImportDeclaration(stmt) &&
    !ts.isExportDeclaration(stmt) &&
    !ts.isFunctionDeclaration(stmt) &&
    !ts.isInterfaceDeclaration(stmt) &&
    !ts.isTypeAliasDeclaration(stmt) &&
    !ts.isEmptyStatement(stmt)
  )
    return r.unsupported(stmt, "Unsupported Node control statement " + ts.SyntaxKind[stmt.kind] + ".")
  return normal
}

export const functionBody = async function* (vm: Vm, decl: FunctionLikeDeclaration, env: Environment, args: readonly Value[]): Code<Value> {
  const r = vm.runtime
  if (decl.body === undefined) return r.unsupported(decl, "A callable declaration has no executable body.")
  let index = 0
  for (const param of decl.parameters) await declare(vm, param.name, env, Uninitialized)
  for (const param of decl.parameters) {
    if (r.ts.isIdentifier(param.name) && param.name.text === "this") continue
    let value = args[index++]
    if (param.dotDotDotToken !== undefined) value = r.alloc("array", { items: args.slice(index - 1) })
    else if (value === undefined && param.initializer !== undefined) value = yield* vm.expr(param.initializer, env)
    yield* bind(vm, param.name, env, value)
  }
  if (!r.ts.isBlock(decl.body)) return yield* vm.expr(decl.body, env)
  await hoistVar(vm, decl.body, env)
  const outcome = yield* statements(vm, decl.body.statements, env)
  return outcome.kind === "return" ? outcome.value : undefined
}

export const iterationValues = (vm: Vm, value: Value, node: Node): readonly Value[] => {
  if (isRef(value)) {
    const items = vm.runtime.object(value).items
    if (items !== undefined) return items
  }
  const text = textOf(value)
  if (text !== undefined) {
    if (isText(value) && value.open) vm.runtime.issue(node, "Iteration uses a sampled string length.")
    return [...text]
  }
  return vm.runtime.unsupported(node, "The iterable has no modeled iterator.")
}
