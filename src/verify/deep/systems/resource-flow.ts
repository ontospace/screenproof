import { lineOf, unwrapExpr, type TsExpression, type TsNode, type TsStatement } from "../../ast-utils"
import type { DataflowProgram } from "../../ts-dataflow"

export type Exit = "normal" | "return" | "throw"
export type Node =
  | { readonly kind: "exit"; readonly mode: Exit; readonly line: number }
  | {
      readonly kind: "iterate"
      readonly expr: TsExpression
      readonly binding: import("../../../lang/ts").BindingName
      readonly loop: number
      readonly done: number
      readonly line: number
    }
  | { readonly kind: "branch"; readonly expr: TsExpression; readonly yes: number; readonly no: number; readonly line: number }
  | {
      readonly kind: "step"
      readonly next: number
      readonly rejected?: number
      readonly expr: TsExpression
      readonly mode: "exec" | "return" | "throw" | "assign"
      readonly binding?: import("../../../lang/ts").BindingName
      readonly line: number
    }
  | { readonly kind: "opaque"; readonly next: number; readonly syntax: string; readonly line: number }

export interface Graph {
  readonly nodes: readonly Node[]
  readonly entry: number
}

interface Targets {
  readonly return: number
  readonly throw: number
  readonly break?: number
  readonly continue?: number
}

/** Compile normal and abrupt exits separately, including through each finally block. */
export const lowerResourceFlow = (prog: DataflowProgram, fn: import("../../../lang/ts").FunctionLikeDeclaration): Graph | undefined => {
  const { ts } = prog
  if (!fn.body) return undefined
  const nodes: Node[] = []
  const add = (node: Node): number => nodes.push(node) - 1
  const line = (node: TsNode): number => lineOf(fn.getSourceFile(), node)
  const targets: Targets = { return: add({ kind: "exit", mode: "return", line: line(fn) }), throw: add({ kind: "exit", mode: "throw", line: line(fn) }) }
  const normalExit = add({ kind: "exit", mode: "normal", line: line(fn) })
  const opaque = (syntax: TsNode, next: number): number => add({ kind: "opaque", syntax: ts.SyntaxKind[syntax.kind], line: line(syntax), next })
  const sequence = (stmts: readonly TsStatement[], next: number, env: Targets): number => stmts.reduceRight((out, stmt) => lower(stmt, out, env), next)
  const step = (expr: TsExpression, mode: "exec" | "return" | "throw" | "assign", next: number, env: Targets, binding?: import("../../../lang/ts").BindingName): number => {
    const raw = unwrapExpr(ts, expr)
    const awaited = ts.isAwaitExpression(raw)
    return add({
      kind: "step",
      expr: awaited ? raw.expression : raw,
      mode,
      next,
      line: line(expr),
      ...(binding ? { binding } : {}),
      ...(awaited ? { rejected: env.throw } : {}),
    })
  }
  const lower = (stmt: TsStatement, next: number, env: Targets): number => {
    if (ts.isBlock(stmt)) return sequence(stmt.statements, next, env)
    if (ts.isVariableStatement(stmt)) {
      return stmt.declarationList.declarations.reduceRight((out, decl) => (decl.initializer ? step(decl.initializer, "assign", out, env, decl.name) : out), next)
    }
    if (ts.isExpressionStatement(stmt)) return step(stmt.expression, "exec", next, env)
    if (ts.isReturnStatement(stmt)) return stmt.expression ? step(stmt.expression, "return", env.return, env) : env.return
    if (ts.isThrowStatement(stmt)) return step(stmt.expression, "throw", env.throw, env)
    if (ts.isIfStatement(stmt))
      return add({
        kind: "branch",
        line: line(stmt),
        expr: stmt.expression,
        yes: lower(stmt.thenStatement, next, env),
        no: stmt.elseStatement ? lower(stmt.elseStatement, next, env) : next,
      })
    if (ts.isBreakStatement(stmt)) return !stmt.label && env.break !== undefined ? env.break : opaque(stmt, next)
    if (ts.isContinueStatement(stmt)) return !stmt.label && env.continue !== undefined ? env.continue : opaque(stmt, next)
    if (ts.isForOfStatement(stmt) && !stmt.awaitModifier && ts.isVariableDeclarationList(stmt.initializer) && stmt.initializer.declarations.length === 1) {
      const header = add({ kind: "opaque", syntax: "iteration placeholder", line: line(stmt), next })
      const loop = lower(stmt.statement, header, { ...env, continue: header, break: next })
      nodes[header] = { kind: "iterate", expr: stmt.expression, binding: stmt.initializer.declarations[0]!.name, loop, done: next, line: line(stmt) }
      return header
    }
    if (ts.isWhileStatement(stmt) || ts.isDoStatement(stmt) || ts.isForStatement(stmt)) {
      const idx = add({ kind: "opaque", syntax: "loop placeholder", line: line(stmt), next })
      const update = ts.isForStatement(stmt) && stmt.incrementor ? step(stmt.incrementor, "exec", idx, env) : idx
      const body = lower(stmt.statement, update, { ...env, break: next, continue: update })
      const check = ts.isForStatement(stmt) ? stmt.condition : stmt.expression
      const expr = check ?? ts.factory.createKeywordExpression(ts.SyntaxKind.TrueKeyword)
      nodes[idx] = { kind: "branch", expr, yes: body, no: next, line: line(stmt) }
      if (ts.isDoStatement(stmt)) return body
      if (!ts.isForStatement(stmt) || !stmt.initializer) return idx
      const init = stmt.initializer
      if (!ts.isVariableDeclarationList(init)) return step(init, "exec", idx, env)
      return init.declarations.reduceRight((out, decl) => (decl.initializer ? step(decl.initializer, "assign", out, env, decl.name) : out), idx)
    }
    if (ts.isTryStatement(stmt)) {
      const finallyTo = (dest: number): number => (stmt.finallyBlock ? sequence(stmt.finallyBlock.statements, dest, env) : dest)
      const finEnv: Targets = {
        return: finallyTo(env.return),
        throw: finallyTo(env.throw),
        ...(env.break !== undefined ? { break: finallyTo(env.break) } : {}),
        ...(env.continue !== undefined ? { continue: finallyTo(env.continue) } : {}),
      }
      const out = finallyTo(next)
      const caught = stmt.catchClause ? sequence(stmt.catchClause.block.statements, out, finEnv) : finEnv.throw
      return sequence(stmt.tryBlock.statements, out, { ...finEnv, throw: caught })
    }
    if (ts.isEmptyStatement(stmt) || ts.isFunctionDeclaration(stmt) || ts.isTypeAliasDeclaration(stmt) || ts.isInterfaceDeclaration(stmt)) return next
    return opaque(stmt, next)
  }
  const entry = ts.isBlock(fn.body) ? sequence(fn.body.statements, normalExit, targets) : step(fn.body, "return", targets.return, targets)
  return { nodes, entry }
}
