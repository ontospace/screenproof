import { unwrapExpr, type TsExpression, type TsSourceFile } from "../ast-utils"
import { SYNTHETIC_LIB_PATH } from "../ts-dataflow/lib-source"
import { hoistNamespaces, moduleNamespace } from "./float-class-exports"
import { moduleDefaultCell } from "./float-classes"
import { evaluate, type ExprHost } from "./float-expr"
import { emptyFlow, symbolCell, type FloatModel, type FlowState, type Value } from "./float-model"

export const missingStartupBinding = (m: FloatModel, s: FlowState, name: string): Value => {
  s.gaps.add(`module initialization is unresolved for ${name}`)
  return m.unknown(`module binding ${name}`)
}

/** If startup is incomplete, reason about calls after successful startup
 * with no facts from its partial execution. Module const declarations bind
 * immutable primitives and function bodies once. Their actual bodies still
 * read the live environment and can therefore discover missing dependencies. */
export const projectStartup = async (host: ExprHost, files: readonly TsSourceFile[], snapshots: readonly FlowState[]): Promise<FlowState> => {
  const m = host.model
  const { ts } = m
  const mutableGlobals = new Set<string>()
  for (const snapshot of snapshots) for (const cell of snapshot.cells.keys()) if (cell.startsWith(SYNTHETIC_LIB_PATH + ":")) mutableGlobals.add(cell)
  const state: FlowState = { ...emptyFlow(), startupProjection: mutableGlobals, concrete: false }
  await hoistNamespaces(m, state, files)
  const mutable = new Set([...m.writes.values()].flatMap((keys) => [...keys]))
  for (const sf of files)
    for (const stmt of sf.statements) {
      if (!ts.isFunctionDeclaration(stmt) || !stmt.name || !stmt.body || !ts.isExternalModule(sf)) continue
      const id = await symbolCell(m, stmt.name)
      if (!id || mutable.has(id)) continue
      const binding = snapshots[0]?.cells.get(id)
      if (binding?.kind === "fn" && binding.fn === stmt && snapshots.every((s) => s.cells.get(id) === binding)) state.cells.set(id, binding)
    }
  const bind = async (key: string | undefined, initializer: TsExpression): Promise<void> => {
    if (key === undefined) return
    const expr = unwrapExpr(ts, initializer)
    if (ts.isIdentifier(expr)) {
      const id = await symbolCell(m, expr)
      const item = (id !== undefined ? state.cells.get(id) : undefined) ?? (await moduleNamespace(m, state, expr))
      if (item !== undefined) state.cells.set(key, item)
      return
    }
    if (
      !ts.isArrowFunction(expr) &&
      !ts.isFunctionExpression(expr) &&
      !ts.isNumericLiteral(expr) &&
      !ts.isStringLiteralLike(expr) &&
      expr.kind !== ts.SyntaxKind.TrueKeyword &&
      expr.kind !== ts.SyntaxKind.FalseKeyword &&
      expr.kind !== ts.SyntaxKind.NullKeyword
    )
      return
    const result = (await evaluate(host, expr, state))[0]
    if (result && !result.thrown) state.cells.set(key, result.value)
  }
  for (const sf of files) {
    if (!ts.isExternalModule(sf) || sf.isDeclarationFile || m.opts.signal?.aborted) continue
    m.steps = 0
    for (const stmt of sf.statements) {
      if (ts.isExportAssignment(stmt) && !stmt.isExportEquals) await bind(moduleDefaultCell(stmt), stmt.expression)
      if (!ts.isVariableStatement(stmt) || (stmt.declarationList.flags & ts.NodeFlags.Const) === 0) continue
      for (const declaration of stmt.declarationList.declarations) {
        if (ts.isIdentifier(declaration.name) && declaration.initializer) await bind(await symbolCell(m, declaration.name), declaration.initializer)
      }
    }
  }
  return state
}
