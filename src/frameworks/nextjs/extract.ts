// Bind App Router handlers and Server Actions, then lower guarded persistent writes, cache keys,
// and Next.js signal completions using the same checker-backed source program.
import { flatMapAsync, forEachChildAsync } from "../../lang/ts/async"
import type * as ts from "../../lang/ts"
import { getCachedAst, type SharedAstCache, type TsModule, type TsSourceFile } from "../../verify/ast-utils"
import { dataflowNodeFor } from "../../verify/auth-guard-dataflow"
import { createDataflowProgram, type DataflowProgram } from "../../verify/ts-dataflow"
import { authSourceSpec, combineServerSpecs, declaredMemberIdentity, summarizeAuthFlow } from "../server-flow/auth-flow"
import { writeContract } from "../server-flow/auth-policy"
import { executeServerFunction } from "../server-flow/execute"
import { resolveSourceFn } from "../server-flow/source"
import { fileOfSite, isFunction, lineOfNode, siteOf, type FlowFunction, type ServerFlowSpec, type Value } from "../server-flow/types"
import { collectNextCache } from "./cache-flow"
import { NEXTJS_RULE_IDS, type NextjsAuthOptions, type NextjsObligation, type NextjsRuleId, type NextjsSignalKind } from "./extract-helpers"
import { collectNextSignals, signalServerSpec } from "./signal-flow"
import { evaluateGuardAuth, matchWrappedExport, type WrappedAuthTarget } from "./wrapped-auth"
import { collectImportedProjectFiles } from "../../verify/auth-guard-imports"

export { NEXTJS_RULE_IDS, type NextjsAuthOptions, type NextjsObligation, type NextjsRuleId, type NextjsSignalKind }

export const NEXTJS_IMPORT_CUE = /\b(?:from|require)\s*\(?\s*["']\./
const NEXTJS_CUE_RE = /["']use (?:server|cache(?:: remote)?)["']|["']next\/(?:cache|navigation|headers|server)["']/
const ROUTE_FILE_RE = /(?:^|\/)app\/(?:[^/]+\/)*route\.[cm]?[jt]sx?$/i
const MUTATING_HTTP_METHODS = new Set(["POST", "PUT", "PATCH", "DELETE"])

export const hasNextjsCue = (filePath: string, code: string): boolean => ROUTE_FILE_RE.test(filePath.replaceAll("\\", "/")) || NEXTJS_CUE_RE.test(code)

const directive = (ts: TsModule, stmts: readonly ts.Statement[], text: string): boolean => {
  for (const s of stmts) {
    if (!ts.isExpressionStatement(s) || !ts.isStringLiteral(s.expression)) break
    if (s.expression.text === text) return true
  }
  return false
}

interface ExportBinding {
  readonly name: string
  readonly fn?: FlowFunction
  readonly initializer?: ts.Expression
}

const exportBindings = async (prog: DataflowProgram, sf: TsSourceFile): Promise<readonly ExportBinding[]> => {
  const { ts } = prog
  const symbol = await prog.checker.getSymbolAtLocation(sf)
  if (symbol === undefined) return []
  return await flatMapAsync(await prog.checker.getExportsOfModule(symbol), async (binding): Promise<readonly ExportBinding[]> => {
    const resolved = (binding.flags & ts.SymbolFlags.Alias) === 0 ? binding : await prog.checker.getAliasedSymbol(binding)
    const declaration = resolved.valueDeclaration ?? resolved.declarations?.[0]
    if (declaration === undefined) return []
    let source: FlowFunction | undefined
    let initializer: ts.Expression | undefined
    if (isFunction(ts, declaration)) source = declaration
    else if (ts.isVariableDeclaration(declaration) && declaration.initializer !== undefined) {
      initializer = declaration.initializer
      source = await resolveSourceFn(prog, declaration.initializer)
    } else if (ts.isExportAssignment(declaration)) {
      initializer = declaration.expression
      source = await resolveSourceFn(prog, declaration.expression)
    }
    if (source?.body !== undefined) return [{ name: binding.name, fn: source }]
    return initializer !== undefined ? [{ name: binding.name, initializer }] : []
  })
}

const ownName = (ts: TsModule, fn: FlowFunction): string => fn.name?.getText() ?? (ts.isVariableDeclaration(fn.parent) ? fn.parent.name.getText() : "anonymous")

const argsFor = (prog: DataflowProgram, fn: FlowFunction, handler: boolean): readonly Value[] =>
  fn.parameters.map((param, index) => {
    if (handler && index === 0) return { kind: "host", id: siteOf(param), role: "next-request" }
    return {
      kind: "input",
      id: siteOf(param),
      label: param.name.getText(),
      ...(param.type?.kind === prog.ts.SyntaxKind.BooleanKeyword ? { boolean: true } : {}),
      ...(param.type?.kind === prog.ts.SyntaxKind.StringKeyword ? { string: true } : {}),
    }
  })

const nextRequestSpec = (prog: DataflowProgram): ServerFlowSpec => ({
  member: async (receiver, name, _state, node) => {
    if (receiver.kind !== "host" || receiver.role !== "next-request") return undefined
    if (["json", "text", "formData", "arrayBuffer", "blob", "headers", "nextUrl", "cookies"].includes(name)) {
      return { kind: "member", receiver: { kind: "host", role: "opaque", id: receiver.id }, name }
    }
    const value = { kind: "input" as const, id: `${receiver.id}.${name}`, label: node.getText() }
    return (await declaredMemberIdentity(prog, node, value)) ?? value
  },
})

const writeCandidate = async (prog: DataflowProgram, fn: FlowFunction): Promise<boolean> => {
  const { ts } = prog
  let candidate = false
  const visit = async (n: ts.Node): Promise<void> => {
    if (candidate) return
    if (ts.isCallExpression(n) && (await writeContract(prog, n.expression)) !== undefined) candidate = true
    else await forEachChildAsync(n, visit)
  }
  if (fn.body !== undefined) await visit(fn.body)
  return candidate
}

export const extractNextjsObligations = async (
  ts: TsModule,
  astCache: SharedAstCache | undefined,
  filePath: string,
  code: string,
  existingSf?: TsSourceFile,
  authOpts?: NextjsAuthOptions,
  sharedProg?: DataflowProgram
): Promise<readonly NextjsObligation[]> => {
  if (!hasNextjsCue(filePath, code) && (authOpts?.projectFiles === undefined || !NEXTJS_IMPORT_CUE.test(code))) return []
  const progSf = sharedProg?.getSourceFile(filePath)
  let prog: DataflowProgram
  let sf: TsSourceFile
  if (sharedProg !== undefined && progSf !== undefined && progSf.text === code) {
    prog = sharedProg
    sf = progSf
  } else {
    const ast = existingSf ?? (await getCachedAst(ts, astCache, filePath, code))
    const files = await collectImportedProjectFiles(ts, filePath, ast.text, authOpts?.projectFiles, 4, astCache)
    prog = files.length > 1 ? await createDataflowProgram(ts, files) : (await dataflowNodeFor(ts, ast, ast)).prog
    sf = prog.getSourceFile(filePath) ?? ast
  }
  const obs: NextjsObligation[] = []
  const exports = await exportBindings(prog, sf)
  const fileServer = directive(ts, sf.statements, "use server")
  const config = new Set(authOpts?.authFunctions)
  const spec = combineServerSpecs(authSourceSpec(prog, config), signalServerSpec(prog), nextRequestSpec(prog))
  const actionFns = new Set<FlowFunction>()

  const analyze = async (fn: FlowFunction, name: string, ruleId: "nextjs/server-action-auth" | "nextjs/route-handler-auth"): Promise<void> => {
    const route = ruleId === "nextjs/route-handler-auth"
    const kind = route ? "Route Handler" : "Server Action"
    const flow = await executeServerFunction(prog, fn, argsFor(prog, fn, route), spec)
    const evidence = summarizeAuthFlow(flow, await writeCandidate(prog, fn))
    if (evidence === undefined) return
    const verdict = evidence.status === "proved" ? "safe" : evidence.status === "refuted" ? "error" : "inconclusive"
    const message =
      verdict === "safe"
        ? `${kind} "${name}" verifies caller identity before every modeled persistent write.`
        : verdict === "error"
          ? `${kind} "${name}" can write persistent state before caller identity is verified.`
          : `Caller identity before persistent writes in ${kind} "${name}" could not be verified.`
    obs.push({
      ruleId,
      file: fileOfSite(filePath, evidence.site ?? siteOf(fn)),
      line: evidence.line ?? lineOfNode(fn),
      subject: name,
      safe: verdict === "safe",
      authVerdict: verdict,
      authFlow: evidence,
      message,
      ...(evidence.reason === undefined ? {} : { incompleteReason: evidence.reason }),
      ...(evidence.counterexample === undefined ? {} : { counterexample: evidence.counterexample }),
    })
  }
  const analyzeWrapped = async (target: WrappedAuthTarget, name: string, ruleId: "nextjs/server-action-auth" | "nextjs/route-handler-auth"): Promise<void> => {
    const route = ruleId === "nextjs/route-handler-auth"
    const kind = route ? "Route Handler" : "Server Action"
    const hasWrite = await writeCandidate(prog, target.handler)
    if (!hasWrite) return
    for (const guard of target.guards) {
      const guardEvidence = await evaluateGuardAuth(prog, guard, argsFor(prog, guard, route), spec, target.isHandlerArg)
      if (guardEvidence?.status === "proved") {
        obs.push({
          ruleId,
          file: fileOfSite(filePath, guardEvidence.site ?? siteOf(guard)),
          line: guardEvidence.line ?? lineOfNode(guard),
          subject: name,
          safe: true,
          authVerdict: "safe",
          authFlow: guardEvidence,
          message: `${kind} "${name}" verifies caller identity in its wrapper before every modeled persistent write.`,
        })
        return
      }
    }
    const actionCtxId = target.kind === "action-builder" && target.handler.parameters[0] !== undefined ? `action-ctx:${target.handler.parameters[0].pos}` : undefined
    const handlerArgs: readonly Value[] =
      actionCtxId !== undefined ? [{ kind: "host", id: actionCtxId, role: "action-ctx" }, ...argsFor(prog, target.handler, route).slice(1)] : argsFor(prog, target.handler, route)
    const handlerSpec: ServerFlowSpec =
      actionCtxId !== undefined
        ? {
            unknownIdentity: spec.unknownIdentity,
            binding: spec.binding,
            call: spec.call,
            member: async (receiver, prop, state, node) => {
              if (receiver.kind === "host" && receiver.id === actionCtxId) {
                return { kind: "input", id: `${actionCtxId}.${prop}`, label: node.getText() }
              }
              return await spec.member?.(receiver, prop, state, node)
            },
          }
        : spec
    const flow = await executeServerFunction(prog, target.handler, handlerArgs, handlerSpec)
    const evidence = summarizeAuthFlow(flow, true)
    if (evidence === undefined) return
    if (evidence.status === "proved") {
      obs.push({
        ruleId,
        file: fileOfSite(filePath, evidence.site ?? siteOf(target.handler)),
        line: evidence.line ?? lineOfNode(target.handler),
        subject: name,
        safe: true,
        authVerdict: "safe",
        authFlow: evidence,
        message: `${kind} "${name}" verifies caller identity before every modeled persistent write.`,
      })
      return
    }
    if (target.unresolvedGuard !== undefined) {
      const reason = `wrapper "${target.unresolvedGuard}" cannot be resolved locally`
      obs.push({
        ruleId,
        file: fileOfSite(filePath, evidence.site ?? siteOf(target.handler)),
        line: evidence.line ?? lineOfNode(target.handler),
        subject: name,
        safe: false,
        authVerdict: "inconclusive",
        authFlow: { ...evidence, status: "inconclusive", reason },
        incompleteReason: reason,
        message: `Caller identity before persistent writes in ${kind} "${name}" could not be verified.`,
      })
      return
    }
    const verdict = evidence.status === "refuted" ? "error" : "inconclusive"
    obs.push({
      ruleId,
      file: fileOfSite(filePath, evidence.site ?? siteOf(target.handler)),
      line: evidence.line ?? lineOfNode(target.handler),
      subject: name,
      safe: false,
      authVerdict: verdict,
      authFlow: evidence,
      message:
        verdict === "error"
          ? `${kind} "${name}" can write persistent state before caller identity is verified.`
          : `Caller identity before persistent writes in ${kind} "${name}" could not be verified.`,
      ...(evidence.reason === undefined ? {} : { incompleteReason: evidence.reason }),
      ...(evidence.counterexample === undefined ? {} : { counterexample: evidence.counterexample }),
    })
  }
  const isRouteFile = ROUTE_FILE_RE.test(filePath.replaceAll("\\", "/"))
  for (const { name, fn, initializer } of exports) {
    if (fn !== undefined) {
      if (fileServer) {
        await analyze(fn, name, "nextjs/server-action-auth")
        actionFns.add(fn)
      }
      if (isRouteFile && MUTATING_HTTP_METHODS.has(name)) await analyze(fn, name, "nextjs/route-handler-auth")
      continue
    }
    if (initializer === undefined) continue
    if (fileServer) {
      const wrapped = await matchWrappedExport(prog, initializer, false)
      if (wrapped !== undefined) {
        await analyzeWrapped(wrapped, name, "nextjs/server-action-auth")
        actionFns.add(wrapped.handler)
      }
    }
    if (isRouteFile && MUTATING_HTTP_METHODS.has(name)) {
      const wrapped = await matchWrappedExport(prog, initializer, true)
      if (wrapped !== undefined) await analyzeWrapped(wrapped, name, "nextjs/route-handler-auth")
    }
  }
  const visit = async (node: ts.Node): Promise<void> => {
    if (isFunction(ts, node) && node.body !== undefined && ts.isBlock(node.body) && directive(ts, node.body.statements, "use server") && !actionFns.has(node)) {
      await analyze(node, ownName(ts, node), "nextjs/server-action-auth")
      actionFns.add(node)
    }
    await forEachChildAsync(node, visit)
  }
  await visit(sf)
  obs.push(...(await collectNextCache(prog, sf, filePath)), ...(await collectNextSignals(prog, sf, filePath)))
  return obs
}
