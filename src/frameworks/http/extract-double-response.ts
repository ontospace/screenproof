// Lower registered response receivers and middleware continuations into the HTTP kernel protocol.
import { flatMapAsync } from "../../lang/ts/async"
import type * as ts from "../../lang/ts"
import type { DataflowProgram } from "../../verify/ts-dataflow"
import { describePath, emitServerFlowMethod } from "../server-flow/evidence"
import { executeServerEntry, invokeFunction } from "../server-flow/execute"
import { freshInput } from "../server-flow/expressions"
import { isTrue, truth } from "../server-flow/conditions"
import {
  asEval,
  event,
  isFunction,
  lineOfNode,
  lit,
  siteOf,
  setBinding,
  stop,
  UNDEFINED,
  type Call,
  type Evaluation,
  type FlowContext,
  type FlowFunction,
  type FlowState,
  type ServerFlow,
  type ServerFlowSpec,
  type Value,
} from "../server-flow/types"
import type { HttpDialect, RegisteredRoute } from "./registrations"
import { combineServerSpecs, declaredMemberIdentity } from "../server-flow/auth-flow"

export interface DoubleResponseResult {
  readonly safe: boolean
  readonly line: number
  readonly flow: ServerFlow
  readonly evidenceSite: string
  readonly message: string
  readonly counterexample?: string
  readonly responseDialect: HttpDialect
  readonly incompleteReason?: string
}

const EXPRESS_SENDS = new Set(["send", "json", "jsonp", "end", "redirect", "sendStatus", "sendFile"])
const EXPRESS_CHAIN = new Set(["status", "set", "setHeader", "type", "header", "cookie", "clearCookie", "append", "vary", "links", "location", "attachment"])
const FASTIFY_SENDS = new Set(["send", "redirect"])
const FASTIFY_CHAIN = new Set(["code", "status", "headers", "header", "removeHeader", "type", "serializer"])
const HONO_CONSTRUCT = new Set(["json", "text", "html", "redirect", "body", "newResponse", "notFound"])
const HONO_CONFIG = new Set(["header", "status", "set"])
const REQUEST_FIELDS = new Set(["params", "query", "headers", "cookies", "body", "req", "request"])
const REQUEST_READS = new Set(["get", "header", "param", "query", "queries"])
const ALL_RESPONSE_CUES = new Set([...EXPRESS_SENDS, ...FASTIFY_SENDS, ...HONO_CONSTRUCT])

const host = (role: string, id: string): Value => ({ kind: "host", id, role })
const input = (id: string, label = id): Value => ({ kind: "input", id, label })

const hostRead = (receiver: Extract<Value, { kind: "host" }>, prop: string): Value | undefined => {
  const { id, role } = receiver
  if (role === "hono-request" && REQUEST_READS.has(prop)) return { kind: "member", receiver, name: prop }
  if (role === "request" || role === "hono-request") {
    if (REQUEST_FIELDS.has(prop)) return host("request-data", `${id}.${prop}`)
    if (REQUEST_READS.has(prop)) return { kind: "member", receiver, name: prop }
    return input(`${id}.${prop}`)
  }
  if (role === "request-data") {
    if (REQUEST_READS.has(prop)) return { kind: "member", receiver, name: prop }
    return input(`${id}.${prop}`)
  }
  if (role === "hono-context" || role === "koa-context") {
    if (prop === "req" || prop === "request") return host(role === "hono-context" ? "hono-request" : "request", "request")
    if (prop === "body" && role === "koa-context") return input(`${id}.${prop}`)
  }
  return undefined
}

interface PipelinePolicy {
  readonly spec: ServerFlowSpec
  readonly verifiesMiddleware: (expr: ts.Expression) => Promise<boolean>
}

const tailContinuation = (mod: typeof import("../../lang/ts"), call: ts.Node): boolean => {
  let node = call
  while (node.parent !== undefined) {
    const parent = node.parent
    if (isFunction(mod, parent)) return true
    if (mod.isTryStatement(parent) || mod.isIterationStatement(parent, false) || mod.isSwitchStatement(parent)) return false
    if (mod.isBlock(parent) && parent.statements.at(-1) !== node) return false
    if (!(mod.isReturnStatement(parent) || mod.isExpressionStatement(parent) || mod.isBlock(parent) || mod.isIfStatement(parent) || mod.isAwaitExpression(parent))) return false
    node = parent
  }
  return false
}

export const runHttpPipeline = async (prog: DataflowProgram, route: RegisteredRoute, policy?: PipelinePolicy): Promise<ServerFlow> => {
  const handlers = [...route.middleware, route.handler]
  const request = host("request", "request")
  const response = host("response", "response")
  const context = host(`${route.dialect}-context`, "context")
  const args = (index: number): readonly Value[] => {
    const next = host("next", String(index))
    if (route.dialect === "trpc") return [host("trpc-options", String(index))]
    if (route.dialect === "hono" || route.dialect === "koa") return [context, next]
    return [request, response, next]
  }
  const responseCall = (call: Call, state: FlowState, receiver: Value, method: string) => {
    if (route.dialect === "express" && EXPRESS_SENDS.has(method))
      return [asEval(event(state, "response-attempt", call.node), method === "redirect" || method === "sendFile" ? undefined : receiver)]
    if (route.dialect === "fastify" && FASTIFY_SENDS.has(method)) return [asEval(event(state, "response-attempt", call.node), receiver)]
    if (route.dialect === "express" && EXPRESS_CHAIN.has(method)) return [asEval(state, receiver)]
    if (route.dialect === "fastify" && FASTIFY_CHAIN.has(method)) return [asEval(state, receiver)]
    return undefined
  }
  const stage = async (ctx: FlowContext, state: FlowState, index: number, site: ts.Node, awaitStage: boolean): Promise<readonly Evaluation[]> => {
    const target = handlers[index]
    if (target === undefined) return [asEval(stop(state, site, "next() escapes the modeled handler pipeline"))]
    if (target.fn === undefined) {
      if (index === handlers.length - 1 || (await policy?.verifiesMiddleware(target.expression)) !== true) {
        return [asEval(stop(state, site, "registered middleware or handler cannot be resolved"))]
      }
      const choice = freshInput(target.expression, state, `${target.expression.getText()} accepts the caller`, true)
      return await flatMapAsync(truth(choice, state, target.expression), async (choiceResult) => {
        if (!isTrue(choiceResult.value)) return [asEval(choiceResult.state)]
        const verified = event(choiceResult.state, "identity-verified", target.expression, "declared middleware verifies caller identity before dispatch")
        return await stage(ctx, verified, index + 1, site, awaitStage)
      })
    }
    const calls = await invokeFunction(ctx, state, target.fn, args(index), site, awaitStage)
    const autoNext = route.dialect === "fastify" && index < handlers.length - 1 && target.fn.parameters.length < 3
    if (!autoNext) return calls
    return await flatMapAsync(calls, async (out) => {
      if (out.state.completion.kind !== "normal" || out.state.events.some((e) => e.kind === "response-attempt")) return [out]
      if (out.value.kind === "promise" && out.value.rejected) return [out]
      return await stage(ctx, out.state, index + 1, site, true)
    })
  }
  const continuePipeline = async (ctx: FlowContext, call: Call, state: FlowState, index: number): Promise<readonly Evaluation[]> => {
    if (call.args.length !== 0 || !ctx.prog.ts.isCallExpression(call.node)) return [asEval(stop(state, call.node, "route/error continuation is outside the modeled pipeline"))]
    const continued = event(state, "http-next", call.node, "dispatch the next registered handler")
    const nested = await stage(ctx, continued, index + 1, call.node, call.awaited || tailContinuation(ctx.prog.ts, call.node))
    if (route.dialect !== "express") return nested
    return nested.map((result) => {
      if (result.state.completion.kind === "incomplete") return result
      // Express catches downstream errors in its dispatcher instead of throwing them from next().
      return asEval({ ...result.state, completion: { kind: "normal" } })
    })
  }
  const spec: ServerFlowSpec = {
    member: async (receiver, name, state, node) => {
      if (receiver.kind !== "host") return undefined
      if (receiver.role === "trpc-options") {
        if (name === "next") return host("next", receiver.id)
        if (name === "ctx") return host("request", "rpc.context")
        if (name === "input") return host("request-data", "rpc.input")
      }
      if (receiver.role === "response" && (name === "headersSent" || (name === "sent" && route.dialect === "fastify"))) {
        return lit(state.events.some((e) => e.kind === "response-attempt" || (name === "headersSent" && e.kind === "headers-started")))
      }
      const value = hostRead(receiver, name)
      return value === undefined || policy === undefined ? value : ((await declaredMemberIdentity(prog, node, value)) ?? value)
    },
    call: async (call, state, ctx) => {
      const callee = call.callee
      if (callee.kind === "host" && callee.role === "next") return await continuePipeline(ctx, call, state, Number(callee.id))
      if (callee.kind !== "member" || callee.receiver.kind !== "host") return undefined
      const receiver = callee.receiver
      if (receiver.role === "response") {
        const action = responseCall(call, state, receiver, callee.name)
        if (action !== undefined) return action
        if (route.dialect === "express" && ["write", "writeHead", "flushHeaders"].includes(callee.name)) {
          return [
            asEval(
              event(state, "headers-started", call.node),
              callee.name === "writeHead" ? receiver : callee.name === "write" ? freshInput(call.node, state, "response backpressure", true) : undefined
            ),
          ]
        }
        return undefined
      }
      if (receiver.role === "hono-context") {
        if (callee.name === "set") {
          const name = call.args[0]
          if (name?.kind !== "literal" || typeof name.value !== "string") return [asEval(stop(state, call.node, "dynamic Hono context assignment"))]
          return [asEval(setBinding(state, `hono-context:${name.value}`, call.args[1] ?? UNDEFINED))]
        }
        if (HONO_CONFIG.has(callee.name)) return [asEval(state)]
        if (HONO_CONSTRUCT.has(callee.name)) {
          return [asEval(event(state, "response-constructed", call.node), host("hono-response", `${siteOf(call.node)}@${state.steps}`))]
        }
        if (callee.name === "get") {
          const selector = call.args[0]
          if (selector?.kind !== "literal" || typeof selector.value !== "string") return [asEval(stop(state, call.node, "dynamic Hono context lookup"))]
          const key = `hono-context:${selector.value}`
          const existing = state.bindings.get(key)
          if (existing !== undefined) return [asEval(state, existing)]
          const candidate = { kind: "input" as const, id: key, label: selector.value }
          return [asEval(state, ["user", "auth", "session"].includes(selector.value) ? { ...candidate, unknownIdentity: call.node.getText() } : candidate)]
        }
      }
      if ((receiver.role === "request" || receiver.role === "request-data" || receiver.role === "hono-request") && REQUEST_READS.has(callee.name)) {
        const selector = call.args[0]
        if (selector?.kind !== "literal" || typeof selector.value !== "string") return [asEval(stop(state, call.node, "request accessor needs a fixed field name"))]
        return [asEval(state, input(`${receiver.id}.${callee.name}(${JSON.stringify(selector.value)})`))]
      }
      return undefined
    },
  }
  const model = policy === undefined ? spec : combineServerSpecs(spec, policy.spec)
  return await executeServerEntry(prog, model, async (ctx, start) =>
    (await stage(ctx, start, 0, route.call, true)).map((out) =>
      out.state.completion.kind === "normal" ? { ...out.state, completion: { kind: "return", value: out.value } } : out.state
    )
  )
}

const attemptEvents = (path: FlowState) => path.events.filter((item) => item.kind === "response-attempt")

const responseLocations = (flow: ServerFlow): ReadonlySet<string> =>
  new Set(flow.paths.flatMap((path) => path.events.filter((e) => e.kind === "response-attempt" || e.kind === "response-constructed").map((e) => e.site)))

const countResponseCues = (prog: DataflowProgram, fns: readonly FlowFunction[]): number => {
  const { ts } = prog
  let count = 0
  for (const fn of fns) {
    if (fn.body === undefined) continue
    const visit = (n: ts.Node): void => {
      if (ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression) && ALL_RESPONSE_CUES.has(n.expression.name.text)) count++
      ts.forEachChild(n, visit)
    }
    visit(fn.body)
  }
  return count
}

/** Compose every response attempt, in source order, with the HTTP response state machine. */
export const emitDoubleResponseMethod = (name: string, flow: ServerFlow): string =>
  emitServerFlowMethod(name, flow, (path) => {
    const actions = attemptEvents(path)
    const value = path.completion.kind === "return" ? path.completion.value : undefined
    const returned = value?.kind === "promise" && !value.rejected ? value.value : value
    const commitsConstructed = returned?.kind === "host" && returned.role === "hono-response"
    if (actions.length === 0 && !commitsConstructed) return undefined
    return [
      "var state := InitResp();",
      ...actions.map(() => "state := StepResp(state, SendAndEnd);"),
      ...(commitsConstructed ? ["state := StepResp(state, SendAndEnd);"] : []),
      "assert SingleResponseSafe(state);",
    ]
  })

export const analyzeDoubleResponse = async (prog: DataflowProgram, label: string, route: RegisteredRoute): Promise<DoubleResponseResult | undefined> => {
  const handler = route.handler.fn
  if (handler === undefined || handler.body === undefined) return undefined
  const chain = [...route.middleware, route.handler]
  const fns = chain.flatMap(({ fn }) => (fn === undefined ? [] : [fn]))
  const flow = await runHttpPipeline(prog, route)
  const violating = flow.paths.find((p) => attemptEvents(p).length >= 2)
  const locations = responseLocations(flow)
  const uncertain = [...flow.reasons, ...(route.registrationUncertainty === undefined ? [] : [route.registrationUncertainty])]
  const directCues = countResponseCues(prog, fns)
  if (violating === undefined && locations.size < 2 && (uncertain.length === 0 || directCues < 2)) return undefined
  const firstLine = lineOfNode(handler)
  const message = `Handler "${label}" invokes at most one response-terminating write on each execution path.`
  if (violating !== undefined && route.registrationUncertainty === undefined) {
    const attempts = attemptEvents(violating)
    const line = attempts[1]!.line
    return {
      line,
      safe: false,
      flow,
      responseDialect: route.dialect,
      evidenceSite: attempts[1]!.site,
      message: `Handler "${label}" may invoke a response-terminating write twice on the same execution path.`,
      counterexample: describePath(
        { ...violating, tests: violating.tests.slice(0, attempts[1]!.testsAt) },
        `line ${attempts[0]!.line} ${attempts[0]!.label} sends the first response; line ${line} ${attempts[1]!.label} attempts the second response`
      ),
    }
  }
  return {
    line: firstLine,
    safe: uncertain.length === 0,
    flow,
    responseDialect: route.dialect,
    evidenceSite: siteOf(handler),
    message,
    ...(uncertain.length === 0 ? {} : { incompleteReason: [...new Set(uncertain)].join("; ") }),
  }
}
