// Lower cache key expressions and the tenant inputs that can reach a cached result.
import { forEachChildAsync, mapAsync, someAsync } from "../../lang/ts/async"
import type * as ts from "../../lang/ts"
import { unwrapExpr } from "../../verify/ast-utils"
import type { DataflowProgram } from "../../verify/ts-dataflow"
import { executeServerFunction } from "../server-flow/execute"
import { freshInput } from "../server-flow/expressions"
import { constInitializer, declarationOf, hasContractTag, moduleExportOf, resolveSourceFn, walkExecutable } from "../server-flow/source"
import { asEval, isFunction, lineOfNode, siteOf, stop, type FlowFunction, type FlowState, type Input, type ServerFlowSpec, type StringPart, type Value } from "../server-flow/types"
import type { NextjsObligation } from "./extract-helpers"

const TENANT_TAG = "screenproof-tenant"
const CONVENTIONAL_FIELDS = new Set(["tenantId", "tenant_id", "userId", "user_id", "orgId", "org_id", "organizationId", "accountId", "workspaceId", "teamId"])
const RUNTIME_HEADERS = new Set(["headers", "cookies", "draftMode"])

export interface SourceCacheModel {
  readonly mode: "unstable_cache" | "use cache"
  readonly dependencyInputs: readonly Input[]
  readonly argumentInputs: readonly Input[]
  readonly capturedInputs: readonly Input[]
  readonly keyParts: readonly StringPart[]
}

const nativeString = async (prog: DataflowProgram, node: ts.Node): Promise<boolean> => ((await prog.checker.getTypeAtLocation(node)).flags & prog.ts.TypeFlags.String) !== 0

const nameOf = (prog: DataflowProgram, decl: ts.Declaration): string | undefined => {
  const { ts } = prog
  if (
    (ts.isParameter(decl) || ts.isVariableDeclaration(decl) || ts.isFunctionDeclaration(decl) || ts.isBindingElement(decl)) &&
    decl.name !== undefined &&
    ts.isIdentifier(decl.name)
  )
    return decl.name.text
  return undefined
}

const declarationInput = async (prog: DataflowProgram, node: ts.Declaration): Promise<Input | undefined> => {
  const { ts } = prog
  const name = nameOf(prog, node)
  if (name === undefined) return undefined
  const declared = hasContractTag(prog, node, TENANT_TAG)
  if (!ts.isParameter(node) && !ts.isBindingElement(node) && !declared) return undefined
  if (!declared && !(await nativeString(prog, node))) return undefined
  return {
    kind: "input",
    id: siteOf(node),
    label: name,
    string: true,
    ...(declared || CONVENTIONAL_FIELDS.has(name) ? { tenant: true } : {}),
  }
}

const within = (inner: ts.Node, outer: ts.Node): boolean => inner.getSourceFile() === outer.getSourceFile() && inner.getStart() >= outer.getStart() && inner.end <= outer.end

const enclosingFn = (prog: DataflowProgram, node: ts.Node): FlowFunction | undefined => {
  for (let n: ts.Node | undefined = node.parent; n !== undefined; n = n.parent) if (isFunction(prog.ts, n)) return n
  return undefined
}

const sourcesOf = (v: Value, state: FlowState, seen = new Set<string>()): readonly Input[] => {
  if (v.kind === "input") return [...(v.tenant ? [v] : []), ...(v.tenantSources ?? [])]
  if (v.kind === "string-expr") return v.parts.flatMap((p) => (typeof p === "string" ? [] : [...(p.tenant ? [p] : []), ...(p.tenantSources ?? [])]))
  if (v.kind === "promise") return sourcesOf(v.value, state, seen)
  if (v.kind !== "object" || seen.has(v.id)) return []
  seen.add(v.id)
  return [...(state.heap.get(v.id)?.props.values() ?? [])].flatMap((prop) => sourcesOf(prop, state, seen))
}

const dedup = (input: readonly Input[]): readonly Input[] => [...new Map(input.map((value) => [value.id, value])).values()]

const tenantCall = async (prog: DataflowProgram, node: ts.CallExpression | ts.NewExpression): Promise<Input | undefined> => {
  const decl = await declarationOf(prog, node.expression)
  if (!hasContractTag(prog, decl, TENANT_TAG)) return undefined
  return { kind: "input", id: siteOf(node), label: node.expression.getText(), string: true, tenant: true }
}

const cacheSpec = (prog: DataflowProgram, fn: FlowFunction, captured: Map<string, Input>): ServerFlowSpec => ({
  binding: async (id) => {
    const source = await declarationOf(prog, id)
    if (source === undefined || within(source, fn)) return undefined
    const input = await declarationInput(prog, source)
    if (input !== undefined && enclosingFn(prog, source) !== undefined) captured.set(input.id, input)
    return input
  },
  call: async ({ node, callee, args, awaited }, state) => {
    const declared = await tenantCall(prog, node)
    if (declared !== undefined) {
      if (awaited || !prog.ts.isCallExpression(node) || !(await prog.isPromiseType(node))) return [asEval(state, declared)]
      return [asEval(state, { kind: "promise", value: declared, rejected: false })]
    }
    const api = await moduleExportOf(prog, node.expression)
    if (api?.module === "next/headers" && RUNTIME_HEADERS.has(api.name)) {
      return [asEval(stop(state, node, `${api.name}() depends on the current request and cannot be read inside a shared cache`))]
    }
    if (callee.kind === "function") return undefined
    const dependencies = dedup(args.flatMap((v) => sourcesOf(v, state)))
    if (dependencies.length === 0) return undefined
    if (api?.module === "next/cache") return undefined
    const result = freshInput(node, state, `${node.expression.getText()} result`)
    return [asEval(state, { ...result, tenantSources: dependencies })]
  },
})

const keyExpression = async (prog: DataflowProgram, expr: ts.Expression, seen = new Set<ts.Node>()): Promise<readonly StringPart[] | undefined> => {
  const { ts } = prog
  const e = unwrapExpr(ts, expr)
  if (seen.size >= 20 || seen.has(e)) return undefined
  const nextSeen = new Set(seen).add(e)
  if (ts.isStringLiteralLike(e)) return [e.text]
  if (ts.isIdentifier(e)) {
    const decl = await declarationOf(prog, e)
    const init = constInitializer(prog, decl)
    if (init !== undefined) {
      const inner = await keyExpression(prog, init, nextSeen)
      if (inner !== undefined) return inner
    }
    const input = decl === undefined ? undefined : await declarationInput(prog, decl)
    return input === undefined ? undefined : [input]
  }
  if (ts.isTemplateExpression(e)) {
    const parts: StringPart[] = [e.head.text]
    for (const span of e.templateSpans) {
      const inner = await keyExpression(prog, span.expression, nextSeen)
      if (inner === undefined) return undefined
      parts.push(...inner, span.literal.text)
    }
    return parts
  }
  if (ts.isBinaryExpression(e) && e.operatorToken.kind === ts.SyntaxKind.PlusToken) {
    const l = await keyExpression(prog, e.left, nextSeen)
    const r = await keyExpression(prog, e.right, nextSeen)
    return l === undefined || r === undefined ? undefined : [...l, ...r]
  }
  if (ts.isCallExpression(e)) {
    const source = await tenantCall(prog, e)
    return source === undefined ? undefined : [source]
  }
  if (ts.isAwaitExpression(e)) return await keyExpression(prog, e.expression, nextSeen)
  return undefined
}

const storedKeyArrayIsUnmutated = async (prog: DataflowProgram, id: ts.Identifier, seen = new Set<string>()): Promise<boolean> => {
  const { ts } = prog
  const symbol = await prog.symbolId(id)
  if (symbol === undefined || seen.size >= 12) return false
  if (seen.has(symbol)) return true
  seen.add(symbol)
  let unmutated = true
  const visit = async (node: ts.Node): Promise<void> => {
    if (!unmutated) return
    if (ts.isIdentifier(node) && (await prog.symbolId(node)) === symbol) {
      let value: ts.Node = node
      while (value.parent !== undefined && (ts.isParenthesizedExpression(value.parent) || ts.isSatisfiesExpression(value.parent) || ts.isAsExpression(value.parent)))
        value = value.parent
      const parent = value.parent
      if (ts.isVariableDeclaration(parent) && parent.name === node) return
      if (ts.isVariableDeclaration(parent) && parent.initializer === value && ts.isIdentifier(parent.name) && constInitializer(prog, parent) !== undefined) {
        unmutated = await storedKeyArrayIsUnmutated(prog, parent.name, seen)
        return
      }
      if (ts.isCallExpression(parent) && parent.arguments[1] === value) {
        const api = await moduleExportOf(prog, parent.expression)
        if (api?.module === "next/cache" && api.name === "unstable_cache") return
      }
      unmutated = false
      return
    }
    await forEachChildAsync(node, visit)
  }
  await visit(id.getSourceFile())
  return unmutated
}

const readKeyParts = async (prog: DataflowProgram, expr: ts.Expression | undefined, seen = new Set<ts.Node>()): Promise<readonly StringPart[] | undefined> => {
  if (expr === undefined) return []
  const { ts } = prog
  const arg = unwrapExpr(ts, expr)
  if (seen.size >= 12 || seen.has(arg)) return undefined
  if (ts.isIdentifier(arg)) {
    const init = constInitializer(prog, await declarationOf(prog, arg))
    return init === undefined || !(await storedKeyArrayIsUnmutated(prog, arg)) ? undefined : await readKeyParts(prog, init, new Set(seen).add(arg))
  }
  if (!ts.isArrayLiteralExpression(arg)) return undefined
  const parts: StringPart[] = []
  for (const [index, element] of arg.elements.entries()) {
    const next = await keyExpression(prog, element)
    if (next === undefined) return undefined
    if (index > 0) parts.push(",")
    parts.push(...next)
  }
  return parts
}

const directive = (prog: DataflowProgram, statements: readonly ts.Statement[]): boolean => {
  const { ts } = prog
  for (const stmt of statements) {
    if (!ts.isExpressionStatement(stmt) || !ts.isStringLiteral(stmt.expression)) break
    if (stmt.expression.text === "use cache" || stmt.expression.text === "use cache: remote") return true
  }
  return false
}

const exported = (prog: DataflowProgram, fn: FlowFunction): boolean => {
  const { ts } = prog
  const node = ts.isVariableDeclaration(fn.parent) && ts.isVariableDeclarationList(fn.parent.parent) ? fn.parent.parent.parent : fn
  return ts.canHaveModifiers(node) && ts.getModifiers(node)?.some((m) => m.kind === ts.SyntaxKind.ExportKeyword) === true
}

const looksScoped = async (prog: DataflowProgram, fn: FlowFunction): Promise<boolean> => {
  if (fn.body === undefined) return false
  const { ts } = prog
  let seen = false
  await walkExecutable(ts, fn.body, async (node) => {
    if (ts.isIdentifier(node) && CONVENTIONAL_FIELDS.has(node.text)) seen = true
    if (ts.isCallExpression(node)) {
      const api = await moduleExportOf(prog, node.expression)
      if ((api?.module === "next/headers" && RUNTIME_HEADERS.has(api.name)) || (await tenantCall(prog, node)) !== undefined) seen = true
    }
  })
  return seen || fn.parameters.some((param) => hasContractTag(prog, param, TENANT_TAG))
}

const analyzeCache = async (
  prog: DataflowProgram,
  file: string,
  node: ts.Node,
  fn: FlowFunction | undefined,
  label: string,
  mode: SourceCacheModel["mode"],
  keys?: ts.Expression
): Promise<NextjsObligation | undefined> => {
  const base = { ruleId: "nextjs/cache-tenant-isolation" as const, file, line: lineOfNode(node), subject: label }
  const incomplete = (reason: string): NextjsObligation => ({
    ...base,
    safe: false,
    incompleteReason: reason,
    message: `The tenant key dependencies of "${label}" could not be verified.`,
  })
  if (fn?.body === undefined) return incomplete("cache callback does not resolve to a source function")
  const captured = new Map<string, Input>()
  const args = await mapAsync(
    fn.parameters,
    async (param) => (await declarationInput(prog, param)) ?? ({ kind: "input", id: siteOf(param), label: param.name.getText() } satisfies Input)
  )
  const flow = await executeServerFunction(prog, fn, args, cacheSpec(prog, fn, captured))
  const dependencies = dedup(
    flow.paths.flatMap((path) => {
      if (path.completion.kind !== "return") return []
      const value = path.completion.value
      if (value.kind === "promise" && value.rejected) return []
      return [...sourcesOf(value, path), ...path.tests.flatMap(({ input }) => [...(input.tenant ? [input] : []), ...(input.tenantSources ?? [])])]
    })
  )
  if (dependencies.length === 0) {
    if (!(await looksScoped(prog, fn))) return undefined
    if (flow.reasons.length > 0) return incomplete(flow.reasons.join("; "))
    // Convention-shaped expressions without a known declaration are candidates, not facts.
    const declared = (await someAsync(fn.parameters, async (p) => (await declarationInput(prog, p))?.tenant === true)) || [...captured.values()].some((p) => p.tenant === true)
    return declared ? undefined : incomplete("the tenant-shaped value does not resolve to a modeled string input or declared tenant source")
  }
  if (flow.reasons.length > 0) return incomplete(flow.reasons.join("; "))
  const keyParts = await readKeyParts(prog, keys)
  if (keyParts === undefined) return incomplete("keyParts is not a fixed array of supported string expressions")
  if (mode === "unstable_cache" && fn.parameters.length > 0 && keyParts.some((term) => typeof term !== "string")) {
    return incomplete("mixed dynamic keyParts and invocation arguments require a common serialization model")
  }
  const argIds = new Set(args.map((i) => i.id))
  const argumentInputs = dependencies.filter((input) => argIds.has(input.id))
  const capturedInputs = mode === "use cache" ? dependencies.filter((input) => captured.has(input.id)) : []
  const model = { mode, dependencyInputs: dependencies, argumentInputs, capturedInputs, keyParts }
  const missing = omittedDependencies(model)
  const safe = missing.length === 0
  return {
    ...base,
    safe,
    cacheModel: model,
    message: safe
      ? `Cached function "${label}" accounts for its modeled tenant inputs in the cache key.`
      : `Cached function "${label}" has a returned tenant dependency outside its cache key.`,
    ...(safe ? {} : { counterexample: `Two modeled calls can differ in ${missing.map((input) => input.label).join(", ")} while the cache key remains the same.` }),
  }
}

export const collectNextCache = async (prog: DataflowProgram, sf: ts.SourceFile, file: string): Promise<readonly NextjsObligation[]> => {
  const { ts } = prog
  const fileDirective = directive(prog, sf.statements)
  const out: NextjsObligation[] = []
  const visit = async (node: ts.Node): Promise<void> => {
    if (ts.isCallExpression(node)) {
      const api = await moduleExportOf(prog, node.expression)
      if (api?.module === "next/cache" && api.name === "unstable_cache") {
        const candidate = node.arguments[0]
        const fn = candidate === undefined ? undefined : await resolveSourceFn(prog, candidate)
        const item = await analyzeCache(prog, file, node, fn, fn?.name?.getText() ?? "unstable_cache", "unstable_cache", node.arguments[1])
        if (item !== undefined) out.push(item)
      }
    }
    if (isFunction(ts, node) && node.body !== undefined && ((ts.isBlock(node.body) && directive(prog, node.body.statements)) || (fileDirective && exported(prog, node)))) {
      const name = node.name?.getText() ?? (ts.isVariableDeclaration(node.parent) ? node.parent.name.getText() : "anonymous")
      const item = await analyzeCache(prog, file, node, node, name, "use cache")
      if (item !== undefined) out.push(item)
    }
    await forEachChildAsync(node, visit)
  }
  await visit(sf)
  return out
}

const omittedDependencies = (model: SourceCacheModel): readonly Input[] => {
  const keyVariables = new Set([...model.argumentInputs, ...model.capturedInputs, ...model.keyParts.filter((p): p is Input => typeof p !== "string")].map((i) => i.id))
  return model.dependencyInputs.filter((p) => !keyVariables.has(p.id))
}

const codeUnits = (text: string): string =>
  `[${text
    .split("")
    .map((unit) => unit.charCodeAt(0))
    .join(", ")}]`

export const emitSourceCacheMethod = (name: string, model: SourceCacheModel): string => {
  const inputs = dedup([...model.dependencyInputs, ...model.keyParts.filter((part): part is Input => typeof part !== "string")])
  const variables = new Map(inputs.map((input, i) => [input.id, i]))
  const v = (input: Input, side: "a" | "b"): string => `${side}${variables.get(input.id)}`
  const vector = (inputs: readonly Input[], side: "a" | "b"): string => `[${inputs.map((i) => v(i, side)).join(", ")}]`
  const normalized: StringPart[] = []
  for (const term of model.keyParts) {
    const prev = normalized.at(-1)
    if (typeof term === "string" && typeof prev === "string") normalized[normalized.length - 1] = prev + term
    else if (term !== "") normalized.push(term)
  }
  const parts = (side: "a" | "b"): string => normalized.map((term) => (typeof term === "string" ? codeUnits(term) : v(term, side))).join(" + ") || "[]"
  const dynamic = normalized.flatMap((part, index) => (typeof part === "string" ? [] : [{ part, index }]))
  const single = dynamic.length === 1 ? dynamic[0] : undefined
  const fixedPrefix = single === undefined ? [] : normalized.slice(0, single.index)
  const fixedSuffix = single === undefined ? [] : normalized.slice(single.index + 1)
  const preserve =
    single === undefined
      ? []
      : [
          "    if first == second {",
          "      assert first.extra == second.extra;",
          `      SameFixedFrameImpliesSameSegment(${codeUnits(fixedPrefix.join(""))}, ${v(single.part, "a")}, ${v(single.part, "b")}, ${codeUnits(fixedSuffix.join(""))});`,
          "    }",
        ]
  const args = (["a", "b"] as const).flatMap((side) => inputs.map((i) => `${v(i, side)}: seq<int>`))
  return [
    `  method ${name}(${args.join(", ")})`,
    "  {",
    `    var first := SourceCacheKey(${vector(model.argumentInputs, "a")}, ${vector(model.capturedInputs, "a")}, ${parts("a")});`,
    `    var second := SourceCacheKey(${vector(model.argumentInputs, "b")}, ${vector(model.capturedInputs, "b")}, ${parts("b")});`,
    ...preserve,
    `    assert CacheKeyPreservesTenant(first, second, ${vector(model.dependencyInputs, "a")}, ${vector(model.dependencyInputs, "b")});`,
    "  }",
  ].join("\n")
}
