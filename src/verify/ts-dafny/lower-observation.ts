// One terminal callback can have an arbitrary Boolean result. Its key is
// evaluated once. Its closure can change shared state, so only pre-call
// snapshots and immutable scalar locals may contribute after the call.
// There is no determinism assumption and no callback is run at proof time.
import type { TsModule, TsNode } from "../ast-utils"
import { childrenOf } from "./ir-children"
import type { ExprLowerCtx } from "./lower-expr"
import { inferExprType } from "./lower-expr-types"
import { substExprDeep } from "./lower-soundness-helpers"
import type { FnNode } from "./lower-stmt-decls"
import { recordDecl } from "./lower-type-members"
import { internRecord } from "./lower-type-shapes"
import { PRIM_BOOL, resolveTypeAlias, type TypeEnv } from "./lower-types"
import { mapOperands } from "./reference-call-ir"
import { observeOption } from "./source-evaluation"
import type { IrExpr, IrStmt, IrType } from "./types"

type Call = import("../../lang/ts").CallExpression
type Parameter = import("../../lang/ts").ParameterDeclaration
export interface Observation {
  readonly callback: string
  readonly call: Call
  readonly captured?: string
  bound?: true
}

const terminalCall = (ts: TsModule, expr: import("../../lang/ts").Expression): Call | undefined => {
  if (ts.isParenthesizedExpression(expr)) return terminalCall(ts, expr.expression)
  if (ts.isPrefixUnaryExpression(expr) && expr.operator === ts.SyntaxKind.ExclamationToken) return terminalCall(ts, expr.operand)
  if (ts.isCallExpression(expr) && !expr.questionDotToken && ts.isIdentifier(expr.expression) && expr.arguments.length === 1 && !expr.typeArguments) return expr
}

export const observationSite = (ts: TsModule, fn: FnNode): Observation | undefined => {
  if (
    !fn.body ||
    !ts.isBlock(fn.body) ||
    fn.parameters.some(
      (p) =>
        p.dotDotDotToken ||
        p.initializer ||
        p.questionToken ||
        (!ts.isIdentifier(p.name) && (!ts.isObjectBindingPattern(p.name) || p.name.elements.some((e) => e.initializer || e.dotDotDotToken || !ts.isIdentifier(e.name!))))
    )
  )
    return
  const terminal = fn.body.statements.at(-1)
  if (!terminal || !ts.isReturnStatement(terminal) || !terminal.expression) return
  const result = terminal.expression
  const combined =
    ts.isBinaryExpression(result) && (result.operatorToken.kind === ts.SyntaxKind.BarBarToken || result.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken)
      ? result
      : undefined
  if (combined && !ts.isIdentifier(combined.right)) return
  const call = terminalCall(ts, combined?.left ?? result)
  if (!call || !ts.isIdentifier(call.expression)) return
  const callback = call.expression.text
  const captured = combined && ts.isIdentifier(combined.right) ? combined.right.text : undefined
  // Restrict to guards with immediate exits followed by a direct call.
  // In particular, reject assignments even to a primitive parameter.
  const prior = fn.body.statements.slice(0, -1)
  if (
    prior.some(
      (s) =>
        !(ts.isIfStatement(s) && ts.isReturnStatement(s.thenStatement) && !s.elseStatement) &&
        !(
          ts.isVariableStatement(s) &&
          (s.declarationList.flags & ts.NodeFlags.Const) !== 0 &&
          s.declarationList.declarations.every((d) => ts.isIdentifier(d.name) && !!d.initializer)
        )
    )
  )
    return
  const safe = (n: TsNode): boolean => {
    if (ts.isIdentifier(n) && n.text === callback && n !== call.expression) return false
    if (ts.isCallExpression(n) && n !== call && !(ts.isPropertyAccessExpression(n.expression) && n.expression.name.text === "includes" && n.arguments.length === 1)) return false
    if (ts.isBinaryExpression(n) && n.operatorToken.kind >= ts.SyntaxKind.FirstAssignment && n.operatorToken.kind <= ts.SyntaxKind.LastAssignment) return false
    if (ts.isPrefixUnaryExpression(n) && n.operator !== ts.SyntaxKind.ExclamationToken) return false
    if (
      ts.isPostfixUnaryExpression(n) ||
      ts.isFunctionLike(n) ||
      ts.isNewExpression(n) ||
      ts.isAwaitExpression(n) ||
      ts.isYieldExpression(n) ||
      ts.isDeleteExpression(n) ||
      ts.isTaggedTemplateExpression(n)
    )
      return false
    return !ts.forEachChild(n, (c) => (safe(c) ? undefined : true))
  }
  if (!safe(fn.body)) return
  return { callback, call, captured }
}

export const observationParam = async (ts: TsModule, p: Parameter, t: IrType, site: Observation | undefined, env: TypeEnv): Promise<IrType> => {
  if (!site) return t
  const isPredicate = (type: IrType) => type.kind === "unknown" && type.observation === "text-boolean"
  if (ts.isIdentifier(p.name) && p.name.text === site.callback && isPredicate(t)) {
    site.bound = true
    return PRIM_BOOL
  }
  if (!ts.isObjectBindingPattern(p.name)) return t
  const selected = p.name.elements.find((e) => ts.isIdentifier(e.name!) && e.name!.text === site.callback)
  if (!selected || (selected.propertyName && !ts.isIdentifier(selected.propertyName))) return t
  const field = selected.propertyName?.text ?? site.callback
  const d = await recordDecl(t, env)
  if (!d?.fields.some((f) => f.name === field && isPredicate(f.type))) return t
  site.bound = true
  return internRecord(
    d.fields.map((f) => (f.name === field ? { ...f, type: PRIM_BOOL } : f)),
    env
  )
}

const option = (value: IrExpr, ctx: ExprLowerCtx): IrExpr => observeOption(value, resolveTypeAlias(inferExprType(value, ctx), ctx.typeDecls), ctx)
const applied = (ctx: ExprLowerCtx, name: string, ...args: IrExpr[]): IrExpr => {
  ctx.usePrelude(name)
  return { kind: "call", name, args, returnType: PRIM_BOOL }
}

export const invokeObservation = (ctx: ExprLowerCtx, arg: IrExpr): IrExpr => {
  const name = ctx.observation!.callback
  return applied(ctx, "SpInvokedAnswer", { kind: "var", name: ctx.localNameMap?.get(name) ?? name }, option(arg, ctx))
}

const bad: IrExpr = { kind: "raw", code: "/* invalid observation */ __Unlowerable__" }
const findInvocation = (value: IrExpr): IrExpr | undefined => {
  if (value.kind === "call" && value.name === "SpInvokedAnswer") return value
  for (const part of childrenOf(value)) {
    const found = findInvocation(part)
    if (found) return found
  }
}

/** Resolve the observation using the actual lowered early returns. The
 * precondition is a VC at every use, including uses inside implications. */
export const bindObservation = (ctx: ExprLowerCtx, body: readonly IrStmt[], rewrite: (expr: IrExpr) => IrExpr | Promise<IrExpr>): ((expr: IrExpr) => IrExpr | Promise<IrExpr>) => {
  const site = ctx.observation
  if (!site?.bound) return rewrite
  const reject = (reason: string) => {
    ctx.addTrustNote({ name: site.callback, filePath: ctx.filePath, line: ctx.lineOfPos(site.call.getStart()), kind: "unlowerable-call", reason })
    return () => bad
  }
  const valueOf = (name: string) => ctx.localNameMap?.get(name) ?? name
  const callback = valueOf(site.callback)
  const locals = new Map<string, IrExpr>()
  const snapshot = (expr: IrExpr) => substExprDeep(expr, locals)
  let reached: IrExpr = { kind: "bool", value: true }
  for (const s of body.slice(0, -1)) {
    if (s.kind === "varDecl" && !s.mutable && s.init) locals.set(s.name, snapshot(s.init))
    else if (s.kind === "if" && !s.elseBranch && s.thenBranch.length === 1 && s.thenBranch[0]?.kind === "return") {
      reached = { kind: "binop", op: "&&", left: reached, right: { kind: "unop", op: "!", expr: snapshot(s.cond) } }
    } else return reject("The path to the observed call is not a sequence of snapshots and guards.")
  }
  const tail = body.at(-1)
  const call = tail?.kind === "return" && tail.value && findInvocation(tail.value)
  if (!call || call.kind !== "call" || !call.args[1]) return reject("There is no terminal invocation to observe.")
  if (site.captured) {
    const captured = locals.get(valueOf(site.captured)) ?? { kind: "var" as const, name: valueOf(site.captured) }
    const t = resolveTypeAlias(inferExprType(captured, ctx), ctx.typeDecls)
    if (t.kind !== "prim" || t.name !== "bool") return reject("The post-call expression must use a Boolean snapshot.")
  }
  const key = snapshot(call.args[1])
  const reply = snapshot(call.args[0]!)
  const visit = async (e: IrExpr): Promise<IrExpr> => {
    if (e.kind === "call" && e.name === "observed" && e.args.length === 2) {
      const [fn, arg] = e.args
      if (fn?.kind !== "var" || valueOf(fn.name) !== callback || !arg || (await ctx.resolveContractValue?.("observed"))) return bad
      return applied(ctx, "SpObservedAnswer", reply, reached, key, option(await rewrite(arg), ctx))
    }
    if (e.kind === "var" && valueOf(e.name) === callback) return bad
    if (e.kind === "quant" || e.kind === "let") return bad
    return await mapOperands(e, visit)
  }
  return async (expr) => await rewrite(await visit(expr))
}
