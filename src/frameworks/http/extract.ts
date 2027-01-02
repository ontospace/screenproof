// Lower actual HTTP registrations into response, caller identity, and middleware order obligations.
import { lineOf, type TsModule, type TsSourceFile } from "../../verify/ast-utils"
import { dataflowNodeFor } from "../../verify/auth-guard-dataflow"
import { createDataflowProgram, type DataflowFile } from "../../verify/ts-dataflow"
import type { AuthFlowEvidence } from "../server-flow/auth-flow"
import { hasContractTag } from "../server-flow/source"
import { fileOfSite, isFunction, lineOfNode, type ServerFlow } from "../server-flow/types"
import { analyzeDoubleResponse } from "./extract-double-response"
import { analyzeHttpAuth, analyzeStandaloneHttpAuth } from "./http-auth-flow"
import { collectRegisteredRoutes, type HttpDialect } from "./registrations"
import { collectTrpcRoutes } from "./trpc-registrations"
import { collectImportedProjectFiles } from "../../verify/auth-guard-imports"

export type HttpAstRuleId = "http/double-response" | "http/unauthenticated-mutation"
export type HttpVerb = "GET" | "HEAD" | "OPTIONS" | "POST" | "PUT" | "PATCH" | "DELETE"

export interface HttpAstObligation {
  readonly ruleId: HttpAstRuleId | "http/error-middleware-order"
  readonly file: string
  readonly line: number
  readonly symbol: string
  readonly safe: boolean
  readonly inconclusive?: boolean
  readonly message: string
  readonly method?: HttpVerb
  readonly errOrder?: number
  readonly lastRouteOrder?: number
  readonly counterexample?: string
  readonly authFlow?: AuthFlowEvidence
  readonly responseFlow?: ServerFlow
  readonly responseDialect?: HttpDialect
  readonly incompleteReason?: string
}

const HTTP_IMPORT_RE =
  /["'](?:express|fastify|fastify-plugin|@fastify\/type-provider-typebox|hono|@hono\/zod-openapi|@hono\/trpc-server|koa|koa-router|@koa\/router|@trpc\/server)(?:\/[^"']*)?["']/
const MUTATING_METHODS = new Set(["post", "put", "patch", "delete", "all"])
const VERB_MAP: Readonly<Record<string, HttpVerb>> = { get: "GET", head: "HEAD", options: "OPTIONS", post: "POST", put: "PUT", patch: "PATCH", delete: "DELETE" }

export const hasHttpImportCue = (code: string): boolean => HTTP_IMPORT_RE.test(code)

const authObligation = (file: string, line: number, method: HttpVerb, symbol: string, evidence: AuthFlowEvidence): HttpAstObligation => {
  const safe = evidence.status === "proved"
  const message = safe
    ? `Mutating route "${symbol}" verifies caller identity before every modeled persistent write.`
    : evidence.status === "refuted"
      ? `Mutating route "${symbol}" can write persistent state before caller identity is verified.`
      : `Caller identity before persistent writes in "${symbol}" could not be verified.`
  return {
    ruleId: "http/unauthenticated-mutation",
    file: evidence.site === undefined ? file : fileOfSite(file, evidence.site),
    line: evidence.line ?? line,
    method,
    symbol,
    safe,
    message,
    authFlow: evidence,
    ...(evidence.counterexample === undefined ? {} : { counterexample: evidence.counterexample }),
    ...(evidence.reason === undefined ? {} : { inconclusive: true, incompleteReason: evidence.reason }),
  }
}

export const extractHttpAstObligations = async (
  ts: TsModule,
  sf: TsSourceFile,
  filePath: string,
  opts?: { readonly authFunctions?: readonly string[]; readonly projectFiles?: readonly DataflowFile[] }
): Promise<readonly HttpAstObligation[]> => {
  const out: HttpAstObligation[] = []
  const files = await collectImportedProjectFiles(ts, filePath, sf.text, opts?.projectFiles)
  const prog = files.length > 1 ? await createDataflowProgram(ts, files) : (await dataflowNodeFor(ts, sf, sf)).prog
  const psf = prog.getSourceFile(filePath) ?? sf
  const config = new Set(opts?.authFunctions)
  const registry = await collectRegisteredRoutes(prog, psf)
  for (const route of [...registry.routes, ...(await collectTrpcRoutes(prog, psf))]) {
    const label = route.dialect === "trpc" ? (route.path ?? "tRPC.mutation") : `${route.method.toUpperCase()} ${route.path ?? "<dynamic path>"}`
    if (route.handler.fn === undefined) {
      const at = lineOf(psf, route.call)
      const reason = "the registered handler cannot be resolved to a source implementation"
      if (route.dialect !== "trpc")
        out.push({
          ruleId: "http/double-response",
          file: filePath,
          line: at,
          symbol: label,
          safe: false,
          incompleteReason: reason,
          message: `Response delivery in "${label}" could not be verified.`,
        })
      if (MUTATING_METHODS.has(route.method))
        out.push({
          ruleId: "http/unauthenticated-mutation",
          file: filePath,
          line: at,
          symbol: label,
          safe: false,
          incompleteReason: reason,
          message: `Caller identity in "${label}" could not be verified.`,
        })
      continue
    }
    const response = route.dialect === "trpc" ? undefined : await analyzeDoubleResponse(prog, label, route)
    if (response !== undefined) {
      const { flow, evidenceSite, ...details } = response
      out.push({ ruleId: "http/double-response", file: fileOfSite(filePath, evidenceSite), symbol: label, responseFlow: flow, ...details })
    }
    if (!MUTATING_METHODS.has(route.method)) continue
    const auth = await analyzeHttpAuth(prog, route, config)
    if (auth !== undefined) out.push(authObligation(filePath, lineOf(psf, route.call), VERB_MAP[route.method] ?? "POST", label, auth))
  }
  for (const node of psf.statements) {
    if (!(ts.isFunctionDeclaration(node) && isFunction(ts, node)) || node.body === undefined || !hasContractTag(prog, node, "screenproof-mutation-route")) continue
    const auth = await analyzeStandaloneHttpAuth(prog, node, config)
    if (auth !== undefined) out.push(authObligation(filePath, lineOfNode(node), "POST", node.name?.text ?? "handler", auth))
  }
  for (const error of registry.expressErrors) {
    const matching = registry.routes.filter((route) => route.routerId === error.routerId)
    if (matching.length === 0) continue
    const last = Math.max(...matching.map((route) => route.call.getStart()))
    const index = error.call.getStart()
    const safe = index > last
    out.push({
      ruleId: "http/error-middleware-order",
      file: filePath,
      line: lineOf(psf, error.call),
      symbol: "errorMiddleware",
      safe,
      errOrder: index,
      lastRouteOrder: last,
      message: safe ? "Error middleware is registered after the routes on this router." : "Error middleware is registered before a route on this router.",
    })
  }
  return out
}
