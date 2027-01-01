import type ts from "typescript"
import type { DataflowProgram } from "../../verify/ts-dataflow"
import { authSourceSpec, summarizeAuthFlow, type AuthFlowEvidence } from "../server-flow/auth-flow"
import { configuredAuth, writeContract } from "../server-flow/auth-policy"
import { executeServerFunction } from "../server-flow/execute"
import { walkExecutable } from "../server-flow/source"
import { siteOf, type FlowFunction, type ServerFlow, type Value } from "../server-flow/types"
import { runHttpPipeline } from "./extract-double-response"
import type { RegisteredRoute } from "./registrations"

const candidateWrites = (prog: DataflowProgram, fns: readonly (FlowFunction | undefined)[]): boolean => {
  const { ts } = prog
  let found = false
  for (const fn of fns) {
    if (fn?.body === undefined || found) continue
    walkExecutable(ts, fn.body, (node) => {
      if (ts.isCallExpression(node) && writeContract(prog, node.expression) !== undefined) found = true
    })
  }
  return found
}

export const analyzeHttpAuth = (prog: DataflowProgram, route: RegisteredRoute, auth: ReadonlySet<string>): AuthFlowEvidence | undefined => {
  const candidates = candidateWrites(prog, [...route.middleware.map((m) => m.fn), route.handler.fn])
  const flow = runHttpPipeline(prog, route, {
    spec: authSourceSpec(prog, auth),
    verifiesMiddleware: (expr) => configuredAuth(prog, expr, auth),
  })
  if (route.registrationUncertainty === undefined) return summarizeAuthFlow(flow, candidates)
  const partial: ServerFlow = { paths: [], reasons: [route.registrationUncertainty, ...flow.reasons] }
  return summarizeAuthFlow(partial, candidates)
}

export const analyzeStandaloneHttpAuth = (prog: DataflowProgram, fn: FlowFunction, auth: ReadonlySet<string>): AuthFlowEvidence | undefined => {
  const args: readonly Value[] = fn.parameters.map((p: ts.ParameterDeclaration) => ({ kind: "input", id: siteOf(p), label: p.name.getText() }))
  const flow = executeServerFunction(prog, fn, args, authSourceSpec(prog, auth))
  return summarizeAuthFlow(flow, candidateWrites(prog, [fn]))
}
