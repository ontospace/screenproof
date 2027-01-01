// Bind App Router handlers and Server Actions, then lower guarded persistent writes, cache keys,
// and Next.js signal completions using the same checker-backed source program.
import type ts from "typescript"
import { getCachedAst, type SharedAstCache, type TsModule, type TsSourceFile } from "../../verify/ast-utils"
import { collectImportedProjectFiles } from "../../verify/auth-guard-analysis"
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

const exportBindings = (prog: DataflowProgram, sf: TsSourceFile): readonly { readonly name: string; readonly fn: FlowFunction }[] => {
  const { ts } = prog
  const symbol = prog.checker.getSymbolAtLocation(sf)
  if (symbol === undefined) return []
  return prog.checker.getExportsOfModule(symbol).flatMap((binding) => {
    const resolved = (binding.flags & ts.SymbolFlags.Alias) === 0 ? binding : prog.checker.getAliasedSymbol(binding)
    const declaration = resolved.valueDeclaration ?? resolved.declarations?.[0]
    if (declaration === undefined) return []
    let source: FlowFunction | undefined
    if (isFunction(ts, declaration)) source = declaration
    else if (ts.isVariableDeclaration(declaration) && declaration.initializer !== undefined) source = resolveSourceFn(prog, declaration.initializer)
    else if (ts.isExportAssignment(declaration)) source = resolveSourceFn(prog, declaration.expression)
    return source?.body === undefined ? [] : [{ name: binding.name, fn: source }]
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
  member: (receiver, name, _state, node) => {
    if (receiver.kind !== "host" || receiver.role !== "next-request") return undefined
    if (["json", "text", "formData", "arrayBuffer", "blob", "headers", "nextUrl", "cookies"].includes(name)) {
      return { kind: "member", receiver: { kind: "host", role: "opaque", id: receiver.id }, name }
    }
    const value = { kind: "input" as const, id: `${receiver.id}.${name}`, label: node.getText() }
    return declaredMemberIdentity(prog, node, value) ?? value
  },
})

const writeCandidate = (prog: DataflowProgram, fn: FlowFunction): boolean => {
  const { ts } = prog
  let candidate = false
  const visit = (n: ts.Node): void => {
    if (candidate) return
    if (ts.isCallExpression(n) && writeContract(prog, n.expression) !== undefined) candidate = true
    else ts.forEachChild(n, visit)
  }
  if (fn.body !== undefined) visit(fn.body)
  return candidate
}

export const extractNextjsObligations = (
  ts: TsModule,
  astCache: SharedAstCache | undefined,
  filePath: string,
  code: string,
  existingSf?: TsSourceFile,
  authOpts?: NextjsAuthOptions
): readonly NextjsObligation[] => {
  if (!hasNextjsCue(filePath, code) && (authOpts?.projectFiles === undefined || !NEXTJS_IMPORT_CUE.test(code))) return []
  const ast = existingSf ?? getCachedAst(ts, astCache, filePath, code)
  const files = collectImportedProjectFiles(ts, filePath, ast.text, authOpts?.projectFiles)
  const prog = files.length > 1 ? createDataflowProgram(ts, files) : dataflowNodeFor(ts, ast, ast).prog
  const sf = prog.getSourceFile(filePath) ?? ast
  const obs: NextjsObligation[] = []
  const exports = exportBindings(prog, sf)
  const fileServer = directive(ts, sf.statements, "use server")
  const config = new Set(authOpts?.authFunctions)
  const spec = combineServerSpecs(authSourceSpec(prog, config), signalServerSpec(prog), nextRequestSpec(prog))
  const actionFns = new Set<FlowFunction>()

  const analyze = (fn: FlowFunction, name: string, ruleId: "nextjs/server-action-auth" | "nextjs/route-handler-auth"): void => {
    const route = ruleId === "nextjs/route-handler-auth"
    const kind = route ? "Route Handler" : "Server Action"
    const flow = executeServerFunction(prog, fn, argsFor(prog, fn, route), spec)
    const evidence = summarizeAuthFlow(flow, writeCandidate(prog, fn))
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
  for (const { name, fn } of exports) {
    if (fileServer) {
      analyze(fn, name, "nextjs/server-action-auth")
      actionFns.add(fn)
    }
    if (ROUTE_FILE_RE.test(filePath.replaceAll("\\", "/")) && MUTATING_HTTP_METHODS.has(name)) analyze(fn, name, "nextjs/route-handler-auth")
  }
  const visit = (node: ts.Node): void => {
    if (isFunction(ts, node) && node.body !== undefined && ts.isBlock(node.body) && directive(ts, node.body.statements, "use server") && !actionFns.has(node)) {
      analyze(node, ownName(ts, node), "nextjs/server-action-auth")
      actionFns.add(node)
    }
    ts.forEachChild(node, visit)
  }
  visit(sf)
  obs.push(...collectNextCache(prog, sf, filePath), ...collectNextSignals(prog, sf, filePath))
  return obs
}
