// Typed HTTP request source detection and inter-procedural SSRF guard helper lowering.
import { everyAsync } from "../../lang/ts/async"
import type * as tsM from "../../lang/ts"
import { unwrapExpr, type TsExpression, type TsNode } from "../../verify/ast-utils"
import { isUnmutatedAlias, mayAliases, queryFactDominates, stateAtOp, type CfgEdge, type CfgOp, type DataflowProgram, type DataflowState } from "../../verify/ts-dataflow"
import { declarationOf, moduleExportOf, resolveSourceFn } from "../server-flow/source"
import { standardConstructor } from "./guard-identity"
import { extractAllowlistInit, matchSafeOriginAllowlistCall, matchSafeOriginTarget, type GuardResolver, type WeakStringGuard } from "./guards-smt"
import { verifyUrlIpGuardHelper } from "./ssrf-ip-guard"

const SYNTHETIC_LIB = "/__sp_dataflow_lib/lib.sp-dataflow.d.ts"
const HTTP_TYPE_IMPORTS: Readonly<Record<string, ReadonlySet<string>>> = {
  express: new Set(["Request"]),
  fastify: new Set(["FastifyRequest"]),
  hono: new Set(["Context"]),
  koa: new Set(["Context", "ParameterizedContext"]),
  "@koa/router": new Set(["RouterContext"]),
  "koa-router": new Set(["RouterContext"]),
  "next/server": new Set(["NextRequest"]),
  http: new Set(["IncomingMessage"]),
  "node:http": new Set(["IncomingMessage"]),
}
const WEAK_STR_METHODS = new Set(["startsWith", "includes", "endsWith"])
const SEP = "\u0001"
const KEY_SEP = "\u0002"

const unwrapTypeRef = (ts: DataflowProgram["ts"], typeNode: tsM.TypeNode): tsM.TypeReferenceNode | undefined => {
  if (ts.isParenthesizedTypeNode(typeNode)) return unwrapTypeRef(ts, typeNode.type)
  if (ts.isUnionTypeNode(typeNode)) return undefined
  return ts.isTypeReferenceNode(typeNode) ? typeNode : undefined
}

const isAmbientWebRequestType = async (prog: DataflowProgram, id: tsM.Identifier): Promise<boolean> => {
  if (id.text !== "Request") return false
  const decl = await declarationOf(prog, id)
  if (decl === undefined) return true
  const file = decl.getSourceFile().fileName
  return file === SYNTHETIC_LIB || /lib\.dom(?:\..+)?\.d\.ts$/.test(file)
}

const moduleOfDecl = (ts: DataflowProgram["ts"], node: TsNode): string | undefined => {
  for (let cur: TsNode | undefined = node; cur !== undefined; cur = cur.parent) {
    if (ts.isImportDeclaration(cur)) return ts.isStringLiteral(cur.moduleSpecifier) ? cur.moduleSpecifier.text : undefined
    if (ts.isSourceFile(cur)) return undefined
  }
  return undefined
}

/** Resolve the module and exported name of a type reference identifier, including `import type` declarations. */
export const importedTypeOf = async (prog: DataflowProgram, id: tsM.Identifier): Promise<{ readonly module: string; readonly name: string } | undefined> => {
  const { ts } = prog
  const decl = (await prog.checker.getSymbolAtLocation(id))?.declarations?.[0]
  if (decl === undefined) return undefined
  const module = moduleOfDecl(ts, decl)
  if (module === undefined) return undefined
  if (ts.isImportSpecifier(decl)) return { module, name: decl.propertyName?.text ?? decl.name.text }
  if (ts.isImportClause(decl)) return { module, name: "default" }
  if (ts.isNamespaceImport(decl)) return { module, name: "*" }
  return undefined
}

/** Return true iff `param` carries a recognized HTTP framework or Web Fetch request type annotation. */
export const isHttpRequestParam = async (prog: DataflowProgram, param: tsM.ParameterDeclaration): Promise<boolean> => {
  const { ts } = prog
  if (param.type === undefined) return false
  const ref = unwrapTypeRef(ts, param.type)
  if (ref === undefined || !ts.isIdentifier(ref.typeName)) return false
  const api = (await moduleExportOf(prog, ref.typeName)) ?? (await importedTypeOf(prog, ref.typeName))
  if (api !== undefined && HTTP_TYPE_IMPORTS[api.module]?.has(api.name) === true) return true
  return await isAmbientWebRequestType(prog, ref.typeName)
}

const PURE_STR_METHODS = new Set([
  "startsWith",
  "includes",
  "endsWith",
  "trim",
  "trimStart",
  "trimEnd",
  "toLowerCase",
  "toUpperCase",
  "slice",
  "substring",
  "replace",
  "replaceAll",
  "toString",
  "valueOf",
])

/** Return true for read-only allowlist checks, string methods, or console logging that cannot act as an external guard helper. */
export const isReadOnlyGuardArgCall = (ts: DataflowProgram["ts"], call: tsM.CallExpression): boolean => {
  if (!ts.isPropertyAccessExpression(call.expression)) return false
  const recv = unwrapExpr(ts, call.expression.expression)
  const m = call.expression.name.text
  if (ts.isIdentifier(recv) && recv.text === "console" && (m === "log" || m === "info" || m === "warn" || m === "error" || m === "debug")) return true
  return m === "has" || m === "includes"
}

export type ArgCallEffect =
  | { readonly kind: "ignore" }
  | { readonly kind: "safe-origin"; readonly allowlistKeys: readonly string[] }
  | { readonly kind: "weak"; readonly guards: readonly WeakStringGuard[] }
  | { readonly kind: "unmodeled"; readonly reason: string }

interface HelperFact {
  readonly must: ReadonlySet<string>
  readonly esc: ReadonlySet<string>
}

const helperIntersect = (a: HelperFact, b: HelperFact): HelperFact => ({
  must: new Set([...a.must].filter((f) => b.must.has(f))),
  esc: new Set([...a.esc, ...b.esc]),
})

const helperFactEq = (a: HelperFact, b: HelperFact): boolean =>
  a.must.size === b.must.size && a.esc.size === b.esc.size && [...a.must].every((f) => b.must.has(f)) && [...a.esc].every((e) => b.esc.has(e))

const isNotExpr = (ts: DataflowProgram["ts"], e: TsExpression): e is tsM.PrefixUnaryExpression => ts.isPrefixUnaryExpression(e) && e.operator === ts.SyntaxKind.ExclamationToken

const unwrapNeg = (ts: DataflowProgram["ts"], raw: TsExpression): readonly [TsExpression, boolean] => {
  let [cur, neg] = [unwrapExpr(ts, raw), false]
  while (isNotExpr(ts, cur)) {
    neg = !neg
    cur = unwrapExpr(ts, cur.operand)
  }
  return [cur, neg]
}

const collectHelperCondFacts = async (prog: DataflowProgram, resolver: GuardResolver, cond: TsExpression, invert: boolean, out: Set<string>): Promise<void> => {
  const { ts } = prog
  const [inner, wasNot] = unwrapNeg(ts, cond)
  const effInv = wasNot ? !invert : invert
  if (ts.isBinaryExpression(inner)) {
    const op = inner.operatorToken.kind
    const isAnd = op === ts.SyntaxKind.AmpersandAmpersandToken
    const isOr = op === ts.SyntaxKind.BarBarToken
    if ((!effInv && isAnd) || (effInv && isOr)) {
      await collectHelperCondFacts(prog, resolver, inner.left, effInv, out)
      await collectHelperCondFacts(prog, resolver, inner.right, effInv, out)
      return
    }
    if (!isAnd && !isOr) {
      const target = await matchSafeOriginTarget(ts, inner, effInv, resolver)
      if (target !== undefined) out.add(["o", target, ""].join(SEP))
    }
    return
  }
  if (!ts.isCallExpression(inner) || !ts.isPropertyAccessExpression(inner.expression)) return
  const allow = await matchSafeOriginAllowlistCall(ts, inner, effInv, resolver)
  if (allow !== undefined) out.add(["o", allow.target, allow.info.keys.join(KEY_SEP)].join(SEP))
  const [method, arg] = [inner.expression.name.text, inner.arguments[0]]
  const subj = await resolver.keyOf(inner.expression.expression)
  if (!WEAK_STR_METHODS.has(method) || arg === undefined || subj === undefined) return
  const lit = await resolver.constStr(arg)
  if (lit === undefined || (effInv && method !== "includes")) return
  out.add(["w", subj, effInv ? "notIncludes" : method, lit].join(SEP))
}

const isParsedFromParam = async (prog: DataflowProgram, state: DataflowState, subj: string, paramAliases: ReadonlySet<string>): Promise<boolean> => {
  if (paramAliases.has(subj)) return true
  const defs = state.defs.get(subj) ?? []
  if (defs.length === 0) return false
  for (const d of defs) {
    if (d.expr === undefined) return false
    const e = unwrapExpr(prog.ts, d.expr)
    if (prog.ts.isIdentifier(e)) {
      const id = await prog.symbolId(e)
      if (id === undefined || !paramAliases.has(id)) return false
      continue
    }
    if (!prog.ts.isNewExpression(e) || !(await standardConstructor(prog, e.expression, "URL")) || e.arguments?.[0] === undefined) return false
    const arg0 = unwrapExpr(prog.ts, e.arguments[0])
    const argId = prog.ts.isIdentifier(arg0) ? await prog.symbolId(arg0) : undefined
    if (argId === undefined || !paramAliases.has(argId)) return false
  }
  return true
}

const extractLabel = (ts: DataflowProgram["ts"], callee: TsExpression): string => {
  const e = unwrapExpr(ts, callee)
  if (ts.isIdentifier(e)) return e.text
  if (ts.isPropertyAccessExpression(e)) return e.name.text
  return e.getText()
}

const findUnmodeledHelperCall = async (prog: DataflowProgram, body: TsNode, paramKey: string): Promise<string | undefined> => {
  const { ts } = prog
  const derived = new Set<string>([paramKey])
  const flows: (readonly [TsNode, TsExpression])[] = []
  const collectFlows = (n: TsNode): void => {
    if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name) && n.initializer !== undefined) flows.push([n.name, n.initializer])
    ts.forEachChild(n, collectFlows)
  }
  collectFlows(body)
  const exprUsesDerived = async (raw: TsNode): Promise<boolean> => {
    let hit = false
    const stack: TsNode[] = [raw]
    while (stack.length > 0 && !hit) {
      const cur = stack.pop()!
      if (ts.isIdentifier(cur)) {
        const id = await prog.symbolId(cur)
        if (id !== undefined && derived.has(id)) hit = true
      }
      ts.forEachChild(cur, (child) => {
        stack.push(child)
      })
    }
    return hit
  }
  for (let changed = true, round = 0; changed && round < 8; round++) {
    changed = false
    for (const [lhs, rhs] of flows) {
      const id = await prog.symbolId(lhs)
      if (id !== undefined && !derived.has(id) && (await exprUsesDerived(rhs))) {
        derived.add(id)
        changed = true
      }
    }
  }
  const calls: tsM.CallExpression[] = []
  const collectCalls = (n: TsNode): void => {
    if (ts.isCallExpression(n)) calls.push(n)
    ts.forEachChild(n, collectCalls)
  }
  collectCalls(body)
  for (const call of calls) {
    if (isReadOnlyGuardArgCall(ts, call)) continue
    if (ts.isPropertyAccessExpression(call.expression) && PURE_STR_METHODS.has(call.expression.name.text)) continue
    let usesParam = false
    for (const arg of call.arguments) {
      if (await exprUsesDerived(arg)) {
        usesParam = true
        break
      }
    }
    if (!usesParam) continue
    return extractLabel(ts, call.expression)
  }
  return undefined
}

export interface HelperAnalysisEnv {
  readonly prog: DataflowProgram
  readonly resolver: GuardResolver
  readonly analyzeFlow: (fn: tsM.FunctionLikeDeclaration) => Promise<{
    readonly graph: import("../../verify/ts-dataflow").CfgGraph
    readonly df: import("../../verify/ts-dataflow").DataflowResult
  }>
  readonly trustedCollection: (sf: tsM.SourceFile, key: string) => Promise<boolean>
  readonly isBenignCall: (n: TsNode) => Promise<boolean>
  readonly visiting: Set<tsM.FunctionLikeDeclaration>
}

const isHelperSafeAtExit = async (
  env: HelperAnalysisEnv,
  sf: tsM.SourceFile,
  state: DataflowState,
  fact: HelperFact,
  paramAliases: ReadonlySet<string>
): Promise<readonly string[] | undefined> => {
  for (const f of fact.must) {
    const [tag, subj, extra] = f.split(SEP)
    if (tag !== "o" || subj === undefined || extra === undefined) continue
    if (!(await isParsedFromParam(env.prog, state, subj, paramAliases))) continue
    const keys = extra.length > 0 ? extra.split(KEY_SEP) : []
    const ok = await everyAsync(keys, async (k) => (await env.trustedCollection(sf, k)) && isUnmutatedAlias(state, k))
    if (ok) return keys
  }
  return undefined
}

/** Lower a call `fn(..., url, ...)` before an outbound sink to determine its actual effect on the URL argument. */
export const analyzeGuardHelperCall = async (env: HelperAnalysisEnv, call: tsM.CallExpression, argIndex: number): Promise<ArgCallEffect> => {
  const { prog } = env
  const { ts } = prog
  if (await env.isBenignCall(call)) return { kind: "ignore" }
  if (isReadOnlyGuardArgCall(ts, call)) return { kind: "ignore" }
  const label = extractLabel(ts, call.expression)
  const resolved = await resolveSourceFn(prog, call.expression)
  if (resolved === undefined || resolved.body === undefined) {
    return { kind: "unmodeled", reason: `unmodeled call "${label}" receives URL before outbound sink` }
  }
  const fn = resolved as tsM.FunctionLikeDeclaration
  if (env.visiting.has(fn)) {
    return { kind: "unmodeled", reason: `recursive helper "${label}" receives URL before outbound sink` }
  }
  const param = fn.parameters[argIndex]
  if (param === undefined || !ts.isIdentifier(param.name)) {
    return { kind: "unmodeled", reason: `helper "${label}" parameter cannot be matched to URL argument` }
  }
  const paramKey = await prog.symbolId(param.name)
  if (paramKey === undefined) return { kind: "unmodeled", reason: `helper "${label}" parameter symbol is unresolved` }
  env.visiting.add(fn)
  try {
    if (argIndex === 0 && (await verifyUrlIpGuardHelper(prog, fn, paramKey, call.arguments[1]))) {
      return { kind: "safe-origin", allowlistKeys: [] }
    }
    const { graph, df } = await env.analyzeFlow(fn)
    const normalExits = graph.exitIds.filter((id) => df.reachable.has(id))
    if (normalExits.length === 0) return { kind: "safe-origin", allowlistKeys: [] }
    const helperSf = fn.getSourceFile()
    let allSafe = true
    const allowlistKeys = new Set<string>()
    let commonWeak: WeakStringGuard[] | undefined
    const condMemo = new Map<string, ReadonlySet<string>>()
    for (const exitId of normalExits) {
      const exitBlock = graph.blocks[exitId]!
      const exitState = await stateAtOp(prog, df, graph, exitId, exitBlock.ops.length)
      const aliases = mayAliases(exitState, paramKey)
      let exitFact: HelperFact | undefined
      const transferEdge = async (fact: HelperFact, edge: CfgEdge): Promise<HelperFact> => {
        if (edge.assume === undefined) return fact
        const key = `${edge.assume.condExpr.pos}:${edge.assume.negated}`
        let add = condMemo.get(key)
        if (add === undefined) {
          const out = new Set<string>()
          await collectHelperCondFacts(prog, env.resolver, edge.assume.condExpr, edge.assume.negated, out)
          condMemo.set(key, (add = out))
        }
        return add.size === 0 ? fact : { must: new Set([...fact.must, ...add]), esc: fact.esc }
      }
      const transferOp = async (fact: HelperFact, op: CfgOp): Promise<HelperFact> => {
        if (op.kind === "def" && op.symbolId !== "") {
          return { must: new Set([...fact.must].filter((f) => f.split(SEP)[1] !== op.symbolId)), esc: fact.esc }
        }
        return fact
      }
      const dom = await queryFactDominates<HelperFact>({
        graph,
        sinkBlockId: exitId,
        sinkOpIndex: exitBlock.ops.length,
        initialFact: { must: new Set(), esc: new Set() },
        transferOp,
        transferEdge,
        join: helperIntersect,
        equals: helperFactEq,
        factHolds: async (f) => {
          exitFact = f
          return (await isHelperSafeAtExit(env, helperSf, exitState, f, aliases)) !== undefined
        },
      })
      if (dom.status === "inconclusive") {
        return { kind: "unmodeled", reason: `helper "${label}" has unmodeled guard logic (${dom.unmodeledReasons.join("; ")})` }
      }
      if (dom.status === "proved" && exitFact !== undefined) {
        const keys = await isHelperSafeAtExit(env, helperSf, exitState, exitFact, aliases)
        if (keys !== undefined) {
          for (const k of keys) allowlistKeys.add(k)
          continue
        }
      }
      allSafe = false
      const exitWeak: WeakStringGuard[] = []
      for (const f of exitFact?.must ?? []) {
        const [tag, subj, gk, value] = f.split(SEP)
        if (tag === "w" && subj !== undefined && value !== undefined && (await isParsedFromParam(prog, exitState, subj, aliases))) {
          exitWeak.push({ kind: gk as WeakStringGuard["kind"], value })
        }
      }
      commonWeak = commonWeak === undefined ? exitWeak : commonWeak.filter((g) => exitWeak.some((e) => e.kind === g.kind && e.value === g.value))
    }
    if (allSafe) return { kind: "safe-origin", allowlistKeys: [...allowlistKeys] }
    const unmodCall = await findUnmodeledHelperCall(prog, fn.body!, paramKey)
    if (unmodCall !== undefined && (commonWeak === undefined || commonWeak.length === 0)) {
      return { kind: "unmodeled", reason: `helper "${label}" calls unmodeled "${unmodCall}" before returning` }
    }
    return { kind: "weak", guards: commonWeak ?? [] }
  } finally {
    env.visiting.delete(fn)
  }
}

export const findArgCalls = (ts: DataflowProgram["ts"], op: CfgOp, sinkNode: TsNode): readonly tsM.CallExpression[] => {
  if (op.kind === "assume") return []
  const root: TsNode | undefined = op.kind === "def" ? op.expr : op.node
  if (root === undefined) return []
  const out: tsM.CallExpression[] = []
  const visit = (n: TsNode): void => {
    if (n === sinkNode || (n.pos <= sinkNode.pos && sinkNode.end <= n.end)) return
    if (ts.isFunctionLike(n)) return
    if (ts.isCallExpression(n)) out.push(n)
    ts.forEachChild(n, visit)
  }
  visit(root)
  return out
}

export const applyArgCallEffect = (
  fact: { readonly must: ReadonlySet<string>; readonly esc: ReadonlyMap<string, string> },
  subjKey: string,
  effect: ArgCallEffect
): { readonly must: ReadonlySet<string>; readonly esc: ReadonlyMap<string, string> } => {
  if (effect.kind === "ignore") return fact
  if (effect.kind === "safe-origin") return { must: new Set([...fact.must, ["o", subjKey, effect.allowlistKeys.join(KEY_SEP)].join(SEP)]), esc: fact.esc }
  if (effect.kind === "weak") {
    if (effect.guards.length === 0) return fact
    const must = new Set(fact.must)
    for (const g of effect.guards) must.add(["w", subjKey, g.kind, g.value].join(SEP))
    return { must, esc: fact.esc }
  }
  const esc = new Map(fact.esc)
  if (!esc.has(subjKey)) esc.set(subjKey, effect.reason)
  return { must: fact.must, esc }
}

export { extractAllowlistInit }
