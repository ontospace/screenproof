import type * as ts from "../../lang/ts"
import type { DataflowProgram } from "../../verify/ts-dataflow"
import { authSourceSpec, summarizeAuthFlow, type AuthFlowEvidence } from "../server-flow/auth-flow"
import { configuredAuth, writeContract } from "../server-flow/auth-policy"
import { executeServerFunction } from "../server-flow/execute"
import { walkExecutable } from "../server-flow/source"
import { siteOf, type FlowFunction, type ServerFlow, type Value } from "../server-flow/types"
import { runHttpPipeline } from "./extract-double-response"
import type { RegisteredRoute } from "./registrations"

const candidateWrites = async (prog: DataflowProgram, fns: readonly (FlowFunction | undefined)[]): Promise<boolean> => {
  const { ts } = prog
  let found = false
  for (const fn of fns) {
    if (fn?.body === undefined || found) continue
    await walkExecutable(ts, fn.body, async (node) => {
      if (ts.isCallExpression(node) && (await writeContract(prog, node.expression)) !== undefined) found = true
    })
  }
  return found
}

export const analyzeHttpAuth = async (prog: DataflowProgram, route: RegisteredRoute, auth: ReadonlySet<string>): Promise<AuthFlowEvidence | undefined> => {
  const candidates = await candidateWrites(prog, [...route.middleware.map((m) => m.fn), route.handler.fn])
  const flow = await runHttpPipeline(prog, route, {
    spec: authSourceSpec(prog, auth),
    verifiesMiddleware: async (expr) => await configuredAuth(prog, expr, auth),
  })
  if (route.registrationUncertainty === undefined) return summarizeAuthFlow(flow, candidates)
  const partial: ServerFlow = { paths: [], reasons: [route.registrationUncertainty, ...flow.reasons] }
  return summarizeAuthFlow(partial, candidates)
}

export const analyzeStandaloneHttpAuth = async (prog: DataflowProgram, fn: FlowFunction, auth: ReadonlySet<string>): Promise<AuthFlowEvidence | undefined> => {
  const args: readonly Value[] = fn.parameters.map((p: ts.ParameterDeclaration) => ({ kind: "input", id: siteOf(p), label: p.name.getText() }))
  const flow = await executeServerFunction(prog, fn, args, authSourceSpec(prog, auth))
  return summarizeAuthFlow(flow, await candidateWrites(prog, [fn]))
}
