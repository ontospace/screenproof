import type { TsSourceFile } from "../ast-utils"
import type { ExprHost } from "./float-expr"
import { applyFunction, type Callable } from "./float-functions"
import { cloneFlow, symbolCell, type CallNode, type FloatModel, type FlowState, type Fn, type Frame } from "./float-model"

/** A live module binding is accessible to another activation while a
 * continuation waits. Object aliases are tracked separately by the heap. */
export const moduleWrites = (m: FloatModel, files: readonly TsSourceFile[]): void => {
  const { ts } = m
  const written = new Set([...m.writes.values()].flatMap((s) => [...s]))
  const add = (name: import("typescript").BindingName): void => {
    if (ts.isIdentifier(name)) {
      const key = symbolCell(m, name)
      if (key && written.has(key)) m.sharedBindings.add(key)
    } else for (const item of name.elements) if (ts.isBindingElement(item)) add(item.name)
  }
  for (const sf of files)
    for (const stmt of sf.statements) {
      if (ts.isVariableStatement(stmt) && !(stmt.declarationList.flags & ts.NodeFlags.Const)) for (const d of stmt.declarationList.declarations) add(d.name)
    }
}

export const invalidateShared = (m: FloatModel, s: FlowState): void => {
  for (const key of m.sharedBindings) if (s.cells.has(key)) s.cells.set(key, m.unknown("live module binding after reentry: " + key.split(":").at(-1)))
}

// Direct write exports are candidate concrete interleavings. Run their
// actual bodies, and keep the arbitrary scheduling state for all writers.
const publicWriters = (m: FloatModel, s: FlowState, entry: Fn) => {
  const { ts, prog } = m
  const module = prog.checker.getSymbolAtLocation(entry.getSourceFile())
  if (!module) return []
  const writers: { binding: Callable; name: string }[] = []
  let visible = false
  for (const symbol of prog.checker.getExportsOfModule(module)) {
    const decl = (symbol.flags & ts.SymbolFlags.Alias ? prog.checker.getAliasedSymbol(symbol) : symbol).valueDeclaration
    if (!decl || !(ts.isFunctionDeclaration(decl) || ts.isVariableDeclaration(decl)) || !decl.name || !ts.isIdentifier(decl.name)) continue
    const key = symbolCell(m, decl.name)
    const binding = key ? s.cells.get(key) : undefined
    if (binding?.kind !== "fn" || binding.binding?.head.length) continue
    const fn = binding.fn
    if (fn === entry) {
      visible = true
      continue
    }
    if (!fn.body || ts.getCombinedModifierFlags(fn) & ts.ModifierFlags.Async || ("asteriskToken" in fn && fn.asteriskToken)) continue
    if (fn.parameters.some((p) => !ts.isIdentifier(p.name) || p.initializer || p.dotDotDotToken)) continue
    const stmt = ts.isBlock(fn.body) && fn.body.statements.length === 1 ? fn.body.statements[0] : undefined
    const op = stmt && ts.isExpressionStatement(stmt) ? stmt.expression : fn.body
    const lhs =
      ts.isBinaryExpression(op) && op.operatorToken.kind === ts.SyntaxKind.EqualsToken && (ts.isIdentifier(op.right) || ts.isLiteralExpression(op.right))
        ? op.left
        : (ts.isPostfixUnaryExpression(op) || ts.isPrefixUnaryExpression(op)) && (op.operator === ts.SyntaxKind.PlusPlusToken || op.operator === ts.SyntaxKind.MinusMinusToken)
          ? op.operand
          : undefined
    if (!lhs || !ts.isIdentifier(lhs)) continue
    const target = symbolCell(m, lhs)
    if (!target || !m.sharedBindings.has(target)) continue
    writers.push({ binding, name: symbol.name })
  }
  return visible ? writers : []
}

interface Schedule {
  readonly state: FlowState
  readonly arbitrary: boolean
}

/** The caller can enter a second export before the first queued reaction.
 * Model other interleavings by refreshing writable shared bindings before
 * every job and continuation. Widened schedules cannot supply witnesses. */
export const schedules = (host: ExprHost, s: FlowState, call: CallNode, frame: Frame | undefined, local: boolean): Schedule[] => {
  const m = host.model
  if (!m.sharedBindings.size || m.replayingInput) return [{ state: s, arbitrary: false }]
  const paths: Schedule[] = [{ state: s, arbitrary: true }]
  if (!local || !frame || frame.depth !== 0 || !s.concrete || s.gaps.size || s.effects || m.runtimeCheck) return paths
  paths.unshift({ state: cloneFlow(s), arbitrary: false })
  for (const { binding, name } of publicWriters(m, s, frame.fn)) {
    const { fn } = binding
    const state = cloneFlow(s)
    const args = fn.parameters.map((p) => m.fromAnnotation(state, m.prog.checker.getTypeAtLocation(p), p.type, name + "." + p.name.getText(), true, !!p.questionToken))
    if (args.some((v) => v.kind !== "number" && v.kind !== "bool")) continue
    state.notes.push("before await resumes: " + name + "(" + fn.parameters.map((p) => name + "." + p.name.getText()).join(", ") + ")")
    for (const exit of applyFunction(host, binding, call, args, state, frame)) {
      if (!exit.thrown && exit.state.concrete && !exit.state.gaps.size && !exit.state.effects) paths.unshift({ state: exit.state, arbitrary: false })
    }
  }
  return paths
}
