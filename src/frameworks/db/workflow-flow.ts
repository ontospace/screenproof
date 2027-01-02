// Bounded structured CFG interpreter for database workflows. Models supply
// expression and branch transfer functions; this core preserves normal,
// return and throw completions through catch, finally and continuations.
import { flatMapAsync, mapAsync } from "../../lang/ts/async"
import type { TsExpression, TsModule, TsNode } from "../../verify/ast-utils"

export type FlowCompletion<V> = { readonly kind: "normal" } | { readonly kind: "return" | "throw"; readonly value: V } | { readonly kind: "unsupported"; readonly reason: string }

export interface FlowState<V, S> {
  readonly store: S
  readonly completion: FlowCompletion<V>
}

export interface FlowEvaluation<V, S> {
  readonly state: FlowState<V, S>
  readonly value: V
}

type Statement = import("../../lang/ts").Statement
type BindingName = import("../../lang/ts").BindingName
type FlowStmt =
  | { readonly kind: "eval"; readonly expr: TsExpression }
  | { readonly kind: "bind"; readonly name: BindingName; readonly init?: TsExpression }
  | { readonly kind: "return" | "throw"; readonly expr?: TsExpression }
  | { readonly kind: "branch"; readonly cond: TsExpression; readonly yes: readonly FlowStmt[]; readonly no: readonly FlowStmt[] }
  | {
      readonly kind: "try"
      readonly body: readonly FlowStmt[]
      readonly catching?: { readonly name?: BindingName; readonly body: readonly FlowStmt[] }
      readonly cleanup: readonly FlowStmt[]
    }
  | { readonly kind: "unsupported"; readonly reason: string }

export interface WorkflowModel<V, S> {
  readonly empty: V
  readonly eval: (expr: TsExpression, state: FlowState<V, S>, awaited: boolean) => Promise<readonly FlowEvaluation<V, S>[]>
  readonly branch: (state: FlowState<V, S>, value: V, truthy: boolean) => FlowState<V, S> | undefined
  readonly bind: (state: FlowState<V, S>, name: BindingName, value: V) => Promise<FlowState<V, S>>
}

const lowerStatement = (ts: TsModule, stmt: Statement): readonly FlowStmt[] => {
  if (ts.isBlock(stmt)) return stmt.statements.flatMap((s) => lowerStatement(ts, s))
  if (ts.isExpressionStatement(stmt)) return [{ kind: "eval", expr: stmt.expression }]
  if (ts.isVariableStatement(stmt))
    return stmt.declarationList.declarations.map((d) => ({ kind: "bind", name: d.name, ...(d.initializer !== undefined ? { init: d.initializer } : {}) }))
  if (ts.isReturnStatement(stmt)) return [{ kind: "return", ...(stmt.expression !== undefined ? { expr: stmt.expression } : {}) }]
  if (ts.isThrowStatement(stmt)) return [{ kind: "throw", expr: stmt.expression }]
  if (ts.isIfStatement(stmt))
    return [
      {
        kind: "branch",
        cond: stmt.expression,
        yes: lowerStatement(ts, stmt.thenStatement),
        no: stmt.elseStatement !== undefined ? lowerStatement(ts, stmt.elseStatement) : [],
      },
    ]
  if (ts.isTryStatement(stmt)) {
    const catching =
      stmt.catchClause !== undefined
        ? {
            ...(stmt.catchClause.variableDeclaration !== undefined ? { name: stmt.catchClause.variableDeclaration.name } : {}),
            body: lowerStatement(ts, stmt.catchClause.block),
          }
        : undefined
    return [
      {
        kind: "try",
        body: lowerStatement(ts, stmt.tryBlock),
        ...(catching !== undefined ? { catching } : {}),
        cleanup: stmt.finallyBlock !== undefined ? lowerStatement(ts, stmt.finallyBlock) : [],
      },
    ]
  }
  if (ts.isEmptyStatement(stmt) || ts.isFunctionDeclaration(stmt) || ts.isTypeAliasDeclaration(stmt) || ts.isInterfaceDeclaration(stmt)) return []
  const sf = stmt.getSourceFile()
  const loc = sf !== undefined ? sf.getLineAndCharacterOfPosition(stmt.getStart(sf)).line + 1 : stmt.getStart()
  return [{ kind: "unsupported", reason: `unsupported control flow: ${ts.SyntaxKind[stmt.kind]} at line ${loc}` }]
}

const PATH_LIMIT = 64

export const runWorkflow = async <V, S>(ts: TsModule, model: WorkflowModel<V, S>, body: TsNode, initial: S): Promise<readonly FlowState<V, S>[]> => {
  const entry: FlowState<V, S> = { store: initial, completion: { kind: "normal" } }
  const evaluate = async (state: FlowState<V, S>, expr: TsExpression | undefined): Promise<readonly FlowEvaluation<V, S>[]> =>
    expr !== undefined ? await model.eval(expr, state, false) : [{ state, value: model.empty }]
  const normal = (state: FlowState<V, S>): FlowState<V, S> => ({ ...state, completion: { kind: "normal" } })
  const sequence = async (stmts: readonly FlowStmt[], start: readonly FlowState<V, S>[]): Promise<readonly FlowState<V, S>[]> => {
    let paths = start
    for (const stmt of stmts) {
      paths = await flatMapAsync(paths, async (sp) => await step(stmt, sp))
      if (paths.length > PATH_LIMIT) return [{ ...entry, completion: { kind: "unsupported", reason: "workflow path limit exceeded" } }]
    }
    return paths
  }
  const step = async (stmt: FlowStmt, state: FlowState<V, S>): Promise<readonly FlowState<V, S>[]> => {
    if (state.completion.kind !== "normal") return [state]
    switch (stmt.kind) {
      case "eval":
        return (await evaluate(state, stmt.expr)).map((out) => out.state)
      case "bind":
        return await mapAsync(await evaluate(state, stmt.init), async ({ state: next, value }) =>
          next.completion.kind === "normal" ? await model.bind(next, stmt.name, value) : next
        )
      case "return":
      case "throw":
        return (await evaluate(state, stmt.expr)).map(({ state: next, value }) => (next.completion.kind !== "normal" ? next : { ...next, completion: { kind: stmt.kind, value } }))
      case "branch":
        return await flatMapAsync(await evaluate(state, stmt.cond), async ({ state: next, value }) => {
          if (next.completion.kind !== "normal") return [next]
          const yes = model.branch(next, value, true)
          const no = model.branch(next, value, false)
          return [...(yes !== undefined ? await sequence(stmt.yes, [yes]) : []), ...(no !== undefined ? await sequence(stmt.no, [no]) : [])]
        })
      case "try": {
        const afterTry = await flatMapAsync(await sequence(stmt.body, [state]), async (next) => {
          const catching = stmt.catching
          if (catching === undefined || next.completion.kind !== "throw") return [next]
          const caught = catching.name === undefined ? normal(next) : await model.bind(normal(next), catching.name, next.completion.value)
          return await sequence(catching.body, [caught])
        })
        return await flatMapAsync(afterTry, async (next) =>
          next.completion.kind === "unsupported"
            ? [next]
            : (await sequence(stmt.cleanup, [normal(next)])).map((after) => (after.completion.kind === "normal" ? { ...after, completion: next.completion } : after))
        )
      }
      case "unsupported":
        return [{ ...state, completion: { kind: "unsupported", reason: stmt.reason } }]
    }
  }
  if (ts.isBlock(body)) return await sequence(lowerStatement(ts, body), [entry])
  return ts.isExpression(body) ? await step({ kind: "return", expr: body }, entry) : [{ ...entry, completion: { kind: "unsupported", reason: "workflow body is unavailable" } }]
}
