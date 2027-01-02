// Resolve Next.js HOF route wrappers (e.g. withAuth(handler)) and action builders
// (e.g. client.inputSchema(s).action(handler)) through the TS checker without
// trusting wrapper variable names as proof of authentication.
import type * as ts from "../../lang/ts"
import { unwrapExpr } from "../../verify/ast-utils"
import type { DataflowProgram } from "../../verify/ts-dataflow"
import { summarizeAuthFlow, type AuthFlowEvidence } from "../server-flow/auth-flow"
import { executeServerFunction } from "../server-flow/execute"
import { constInitializer, declarationOf, resolveSourceFn } from "../server-flow/source"
import { asEval, event, type FlowFunction, type ServerFlowSpec, type Value } from "../server-flow/types"

const ACTION_METHODS = new Set(["action", "serverAction"])
const BUILDER_PASS_METHODS = new Set(["schema", "inputSchema", "outputSchema", "metadata", "bindArgsSchemas"])

export interface WrappedAuthTarget {
  readonly kind: "action-builder" | "route-wrapper"
  readonly handler: FlowFunction
  readonly guards: readonly FlowFunction[]
  readonly unresolvedGuard?: string
  readonly isHandlerArg: boolean
}

const resolveIdInitializer = async (prog: DataflowProgram, id: ts.Identifier): Promise<ts.Expression | undefined> => {
  const decl = await declarationOf(prog, id)
  if (decl === undefined) return undefined
  if (prog.ts.isVariableDeclaration(decl) && decl.initializer !== undefined) return decl.initializer
  return constInitializer(prog, decl)
}

const collectMiddlewareChain = async (
  prog: DataflowProgram,
  expr: ts.Expression,
  guards: FlowFunction[],
  seen: Set<ts.Node>
): Promise<{ readonly resolved: boolean; readonly unresolved?: string }> => {
  const { ts } = prog
  let cur: ts.Expression = unwrapExpr(ts, expr)
  while (true) {
    if (seen.has(cur)) return { resolved: false, unresolved: cur.getText() }
    seen.add(cur)
    if (ts.isCallExpression(cur)) {
      const callee = unwrapExpr(ts, cur.expression)
      if (ts.isPropertyAccessExpression(callee)) {
        const method = callee.name.text
        if (method === "use" && cur.arguments[0] !== undefined) {
          const mw = await resolveSourceFn(prog, cur.arguments[0])
          if (mw?.body === undefined) return { resolved: false, unresolved: cur.arguments[0].getText() }
          guards.unshift(mw)
          cur = unwrapExpr(ts, callee.expression)
          continue
        }
        if (BUILDER_PASS_METHODS.has(method)) {
          cur = unwrapExpr(ts, callee.expression)
          continue
        }
        return { resolved: false, unresolved: cur.expression.getText() }
      }
      if (ts.isIdentifier(callee)) {
        // Reaching the root builder factory (e.g. createSafeActionClient()) ends the chain cleanly.
        return { resolved: true }
      }
      return { resolved: false, unresolved: callee.getText() }
    }
    if (ts.isIdentifier(cur)) {
      const init = await resolveIdInitializer(prog, cur)
      if (init === undefined) return { resolved: false, unresolved: cur.text }
      cur = unwrapExpr(ts, init)
      continue
    }
    return { resolved: false, unresolved: cur.getText() }
  }
}

/** Extract a wrapped Server Action builder chain or mutating Route Handler HOF wrapper from an exported initializer. */
export const matchWrappedExport = async (prog: DataflowProgram, expr: ts.Expression, isRoute: boolean): Promise<WrappedAuthTarget | undefined> => {
  const { ts } = prog
  const call = unwrapExpr(ts, expr)
  if (!ts.isCallExpression(call)) return undefined
  const callee = unwrapExpr(ts, call.expression)

  if (!isRoute && ts.isPropertyAccessExpression(callee) && ACTION_METHODS.has(callee.name.text)) {
    const handlerArg = call.arguments[0]
    if (handlerArg === undefined) return undefined
    const handler = await resolveSourceFn(prog, handlerArg)
    if (handler?.body === undefined) return undefined
    const guards: FlowFunction[] = []
    const chain = await collectMiddlewareChain(prog, callee.expression, guards, new Set())
    return {
      kind: "action-builder",
      handler,
      guards,
      ...(chain.resolved ? {} : { unresolvedGuard: chain.unresolved ?? callee.expression.getText() }),
      isHandlerArg: false,
    }
  }

  if (isRoute && call.arguments[0] !== undefined) {
    const handler = await resolveSourceFn(prog, call.arguments[0])
    if (handler?.body === undefined) return undefined
    const wrapper = await resolveSourceFn(prog, callee)
    if (wrapper?.body !== undefined) {
      return { kind: "route-wrapper", handler, guards: [wrapper], isHandlerArg: true }
    }
    return { kind: "route-wrapper", handler, guards: [], unresolvedGuard: callee.getText(), isHandlerArg: true }
  }

  return undefined
}

const nextParamIds = async (prog: DataflowProgram, fn: FlowFunction, isHandlerArg: boolean): Promise<ReadonlySet<string>> => {
  const { ts } = prog
  const ids = new Set<string>()
  const param = fn.parameters[0]
  if (param === undefined) return ids
  if (isHandlerArg) {
    const id = await prog.symbolId(param.name)
    if (id !== undefined) ids.add(id)
    return ids
  }
  if (ts.isObjectBindingPattern(param.name)) {
    for (const el of param.name.elements) {
      const prop = el.propertyName ?? el.name
      if (prop !== undefined && ts.isIdentifier(prop) && prop.text === "next" && el.name !== undefined) {
        const id = await prog.symbolId(el.name)
        if (id !== undefined) ids.add(id)
      }
    }
  }
  return ids
}

const unwrapReturnedHandler = async (prog: DataflowProgram, fn: FlowFunction, depth = 0): Promise<FlowFunction> => {
  const { ts } = prog
  if (depth >= 3 || fn.body === undefined) return fn
  const expr = ts.isBlock(fn.body) ? (fn.body.statements.length === 1 && ts.isReturnStatement(fn.body.statements[0]!) ? fn.body.statements[0]!.expression : undefined) : fn.body
  if (expr === undefined) return fn
  const unwrapped = unwrapExpr(ts, expr)
  const direct = await resolveSourceFn(prog, unwrapped)
  if (direct?.body !== undefined) return await unwrapReturnedHandler(prog, direct, depth + 1)
  if (ts.isCallExpression(unwrapped) && unwrapped.arguments[0] !== undefined) {
    const inner = await resolveSourceFn(prog, unwrapped.arguments[0])
    if (inner?.body !== undefined) return await unwrapReturnedHandler(prog, inner, depth + 1)
  }
  return fn
}

/** Verify whether a middleware or HOF wrapper authenticates on every path before invoking `next` / `handler`. */
export const evaluateGuardAuth = async (
  prog: DataflowProgram,
  guard: FlowFunction,
  args: readonly Value[],
  baseSpec: ServerFlowSpec,
  isHandlerArg: boolean
): Promise<AuthFlowEvidence | undefined> => {
  const targets = await nextParamIds(prog, guard, isHandlerArg)
  if (targets.size === 0) return undefined
  const bodyFn = isHandlerArg ? await unwrapReturnedHandler(prog, guard) : guard
  const ctxHostId = !isHandlerArg && bodyFn.parameters[0] !== undefined ? `mw-ctx:${bodyFn.parameters[0].pos}` : undefined
  const runArgs: readonly Value[] =
    bodyFn === guard
      ? args.map((arg, index) => (index === 0 && ctxHostId !== undefined ? { kind: "host" as const, id: ctxHostId, role: "middleware-ctx" } : arg))
      : bodyFn.parameters.map((param, index) =>
          index === 0 ? { kind: "host" as const, id: `${param.pos}`, role: "next-request" } : { kind: "input" as const, id: `${param.pos}`, label: param.name.getText() }
        )
  const guardSpec: ServerFlowSpec = {
    unknownIdentity: baseSpec.unknownIdentity,
    binding: baseSpec.binding,
    member: async (receiver, name, state, node) => {
      if (ctxHostId !== undefined && receiver.kind === "host" && receiver.id === ctxHostId) {
        if (name === "next") return { kind: "host", id: `${ctxHostId}.next`, role: "middleware-next" }
        return { kind: "input", id: `${ctxHostId}.${name}`, label: node.getText() }
      }
      return await baseSpec.member?.(receiver, name, state, node)
    },
    call: async (call, state, ctx) => {
      if (call.callee.kind === "host" && call.callee.role === "middleware-next") {
        return [asEval(event(state, "persistent-write", call.node, "next()"), { kind: "literal", value: undefined })]
      }
      const expr = unwrapExpr(prog.ts, call.node.expression)
      if (prog.ts.isIdentifier(expr)) {
        const id = await prog.symbolId(expr)
        if (id !== undefined && targets.has(id)) {
          return [asEval(event(state, "persistent-write", call.node, `${expr.text}()`), { kind: "literal", value: undefined })]
        }
      }
      return await baseSpec.call?.(call, state, ctx)
    },
  }
  const flow = await executeServerFunction(prog, bodyFn, runArgs, guardSpec)
  return summarizeAuthFlow(flow, true)
}
