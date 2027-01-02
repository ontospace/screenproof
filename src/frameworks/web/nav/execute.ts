import type { Statement, VariableDeclarationList } from "../../../lang/ts"
import { Boundary } from "./model"
import { bindingMode, type Frame, type VM } from "./vm"
import { JavaScriptThrow, Scope, normal, type Evaluation, type Flow } from "./values"

const declarations = async function* (vm: VM, list: VariableDeclarationList, frame: Frame): Evaluation<void> {
  const mode = bindingMode(vm, list.flags)
  if ((list.flags & vm.ts.NodeFlags.Using) !== 0) throw new Boundary("Disposable binding lifetime is outside this browser projection.", list)
  for (const decl of list.declarations) {
    await vm.predeclare(decl.name, frame.scope, mode)
    if (decl.initializer === undefined && mode === "var") continue
    yield* vm.bind(decl.name, decl.initializer === undefined ? undefined : yield* vm.eval(decl.initializer, frame), frame, mode === "var" ? frame.scope.varScope() : frame.scope)
  }
}

export const statements = async function* (vm: VM, lines: readonly Statement[], frame: Frame): Evaluation<Flow> {
  for (const line of lines) {
    if (vm.ts.isVariableStatement(line) && !line.modifiers?.some((modifier) => modifier.kind === vm.ts.SyntaxKind.DeclareKeyword)) {
      const mode = bindingMode(vm, line.declarationList.flags)
      for (const decl of line.declarationList.declarations) await vm.predeclare(decl.name, frame.scope, mode)
    }
  }
  await vm.installFunctions(lines, frame)
  for (const node of lines) {
    const flow = yield* vm.runStatement(node, frame)
    if (flow.kind !== "normal") return flow
  }
  return normal
}

export const execute = async function* (vm: VM, node: Statement, frame: Frame): Evaluation<Flow> {
  const { ts } = vm
  await vm.step(node)
  if (ts.isBlock(node)) return yield* statements(vm, node.statements, { ...frame, scope: new Scope(frame.scope) })
  if (ts.canHaveModifiers(node) && ts.getModifiers(node)?.some((modifier) => modifier.kind === ts.SyntaxKind.DeclareKeyword)) return normal
  if (ts.isExportAssignment(node) && !node.isExportEquals) {
    yield* vm.eval(node.expression, frame)
    return normal
  }
  if (ts.isVariableStatement(node)) {
    yield* declarations(vm, node.declarationList, frame)
    return normal
  }
  if (ts.isExpressionStatement(node)) {
    yield* vm.eval(node.expression, frame)
    return normal
  }
  if (ts.isIfStatement(node)) {
    const branch = vm.truth(yield* vm.eval(node.expression, frame), node) ? node.thenStatement : node.elseStatement
    return branch === undefined ? normal : yield* vm.runStatement(branch, frame)
  }
  if (ts.isReturnStatement(node)) return { kind: "return", value: node.expression === undefined ? undefined : yield* vm.eval(node.expression, frame) }
  if (ts.isThrowStatement(node)) throw new JavaScriptThrow(yield* vm.eval(node.expression, frame))
  if (ts.isTryStatement(node)) {
    let flow: Flow
    let thrown: JavaScriptThrow | undefined
    try {
      flow = yield* vm.runStatement(node.tryBlock, frame)
    } catch (err) {
      if (!(err instanceof JavaScriptThrow)) throw err
      if (node.catchClause === undefined) {
        thrown = err
        flow = normal
      } else {
        const fallback = { ...frame, scope: new Scope(frame.scope) }
        if (node.catchClause.variableDeclaration) yield* vm.bind(node.catchClause.variableDeclaration.name, err.value, fallback)
        try {
          flow = yield* vm.runStatement(node.catchClause.block, fallback)
        } catch (caught) {
          if (!(caught instanceof JavaScriptThrow)) throw caught
          thrown = caught
          flow = normal
        }
      }
    }
    if (node.finallyBlock) {
      const cleanup = yield* vm.runStatement(node.finallyBlock, frame)
      if (cleanup.kind !== "normal") return cleanup
    }
    if (thrown !== undefined) throw thrown
    return flow
  }
  if (ts.isBreakStatement(node) || ts.isContinueStatement(node)) {
    if (node.label) throw new Boundary("Labeled loop control is outside the lowered program.", node)
    return { kind: ts.isBreakStatement(node) ? "break" : "continue" }
  }
  if (ts.isForOfStatement(node)) {
    const collection = yield* vm.eval(node.expression, frame)
    if (node.awaitModifier || (!Array.isArray(collection) && typeof collection !== "string")) throw new Boundary("For-of requires a synchronous array or string iterator.", node)
    if (!ts.isVariableDeclarationList(node.initializer) || node.initializer.declarations.length !== 1) throw new Boundary("The for-of assignment target is not modeled.", node)
    const name = node.initializer.declarations[0]!.name
    const mode = bindingMode(vm, node.initializer.flags)
    for (const item of collection) {
      await vm.step(node)
      const loop = { ...frame, scope: new Scope(frame.scope) }
      await vm.predeclare(name, loop.scope, mode)
      yield* vm.bind(name, item, loop, mode === "var" ? loop.scope.varScope() : loop.scope)
      const flow = yield* vm.runStatement(node.statement, loop)
      if (flow.kind === "break") return normal
      if (flow.kind === "return") return flow
    }
    return normal
  }
  if (ts.isForStatement(node) || ts.isWhileStatement(node) || ts.isDoStatement(node)) {
    let loop = { ...frame, scope: new Scope(frame.scope) }
    const initializer = ts.isForStatement(node) ? node.initializer : undefined
    const loopKeys: string[] = []
    if (initializer !== undefined) {
      if (ts.isVariableDeclarationList(initializer)) {
        yield* declarations(vm, initializer, loop)
        if ((initializer.flags & ts.NodeFlags.BlockScoped) !== 0) {
          for (const decl of initializer.declarations) yield* vm.bindings(decl.name, async (id) => void loopKeys.push(await vm.key(id)))
        }
      } else yield* vm.eval(initializer, loop)
    }
    const condition = ts.isForStatement(node) ? node.condition : node.expression
    let first = true
    while ((first && ts.isDoStatement(node)) || condition === undefined || vm.truth(yield* vm.eval(condition, loop), condition)) {
      first = false
      await vm.step(node)
      const flow = yield* vm.runStatement(node.statement, loop)
      if (flow.kind === "break") return normal
      if (flow.kind === "return") return flow
      if (loopKeys.length !== 0) {
        const iteration = new Scope(frame.scope)
        const constant = initializer !== undefined && ts.isVariableDeclarationList(initializer) && (initializer.flags & ts.NodeFlags.Const) !== 0
        for (const key of loopKeys) {
          iteration.declare(key, constant)
          iteration.initialize(key, loop.scope.get(key))
        }
        loop = { ...frame, scope: iteration }
      }
      if (ts.isForStatement(node) && node.incrementor) yield* vm.eval(node.incrementor, loop)
    }
    return normal
  }
  if (ts.isSwitchStatement(node)) {
    const current = yield* vm.eval(node.expression, frame)
    const clauses = node.caseBlock.clauses
    let selected = -1
    let fallback = -1
    for (const [index, clause] of clauses.entries()) {
      if (ts.isDefaultClause(clause)) fallback = index
      else if (vm.equal(current, yield* vm.eval(clause.expression, frame), clause)) {
        selected = index
        break
      }
    }
    const start = selected === -1 ? fallback : selected
    if (start === -1) return normal
    const flow = yield* statements(
      vm,
      clauses.slice(start).flatMap((clause) => [...clause.statements]),
      { ...frame, scope: new Scope(frame.scope) }
    )
    return flow.kind === "break" ? normal : flow
  }
  if (
    ts.isFunctionDeclaration(node) ||
    ts.isImportDeclaration(node) ||
    ts.isExportDeclaration(node) ||
    ts.isInterfaceDeclaration(node) ||
    ts.isTypeAliasDeclaration(node) ||
    ts.isEmptyStatement(node)
  )
    return normal
  throw new Boundary(`Statement '${ts.SyntaxKind[node.kind]}' has no browser source lowering.`, node)
}
