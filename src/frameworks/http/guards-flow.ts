// Flow-sensitive SSRF/path guard facts on the shared ts-dataflow CFG: dominance, alias mutation kills, and allowlist trust.
import { everyAsync, filterAsync, forEachChildAsync, someAsync } from "../../lang/ts/async"
import path from "node:path"
import type * as tsM from "../../lang/ts"
import { unwrapExpr, type TsExpression, type TsNode } from "../../verify/ast-utils"
import {
  buildCfg,
  isUnmutatedAlias,
  mayAliases,
  queryFactDominates,
  runDataflow,
  stateAtOp,
  type CfgEdge,
  type CfgGraph,
  type CfgOp,
  type DataflowProgram,
  type DataflowResult,
  type DataflowState,
  type MutationKill,
} from "../../verify/ts-dataflow"
import { immutableParsedUrl, matchIdentities, pathModuleBinding, standardConstructor } from "./guard-identity"
import { applyArgCallEffect, findArgCalls, type ArgCallEffect } from "./guard-helpers"
import { extractAllowlistInit, matchSafeOriginAllowlistCall, matchSafeOriginTarget, type AllowlistInfo, type GuardResolver, type WeakStringGuard } from "./guards-smt"

const SEP = "\u0001"
const KEY_SEP = "\u0002"
const ESCAPE_REASON = "passed mutable collection to unknown function"
const WEAK_STR_METHODS = new Set(["startsWith", "includes", "endsWith"])
const READ_MEMBERS = new Set(["has", "includes", "get", "indexOf", "size", "length", "at", "keys", "values", "entries", "join", "slice", "concat"])

/** Must-hold guard facts plus may-escape reasons for validated objects. */
export interface FlowFact {
  readonly must: ReadonlySet<string>
  readonly esc: ReadonlyMap<string, string>
}

export interface GuardFlowCtx {
  readonly prog: DataflowProgram
  readonly sf: tsM.SourceFile
  readonly resolver: GuardResolver
  readonly trustedCollection: (key: string) => Promise<boolean>
}

const subjOf = (fact: string): string => fact.split(SEP)[1] ?? ""
const isNotExpr = (ts: DataflowProgram["ts"], e: TsExpression): e is tsM.PrefixUnaryExpression => ts.isPrefixUnaryExpression(e) && e.operator === ts.SyntaxKind.ExclamationToken

const unwrapNeg = (ts: DataflowProgram["ts"], raw: TsExpression): readonly [TsExpression, boolean] => {
  let [cur, neg] = [unwrapExpr(ts, raw), false]
  while (isNotExpr(ts, cur)) {
    neg = !neg
    cur = unwrapExpr(ts, cur.operand)
  }
  return [cur, neg]
}

const constDeclInit = async (prog: DataflowProgram, e: TsExpression): Promise<TsExpression | undefined> => {
  const { ts } = prog
  if (!ts.isIdentifier(e)) return undefined
  const d = (await prog.symbolOf(e))?.valueDeclaration
  if (d === undefined || !ts.isVariableDeclaration(d) || d.initializer === undefined || !ts.isVariableDeclarationList(d.parent)) return undefined
  return (d.parent.flags & ts.NodeFlags.Const) !== 0 ? d.initializer : undefined
}

/** Classify `path.join(...)` / `path.resolve(...)` calls on the Node path module. */
export const pathCallKind = async (prog: DataflowProgram, raw: TsExpression): Promise<"join" | "resolve" | undefined> => {
  const { ts } = prog
  const e = unwrapExpr(ts, raw)
  if (!ts.isCallExpression(e) || !ts.isPropertyAccessExpression(e.expression)) return undefined
  const name = e.expression.name.text
  return (name === "join" || name === "resolve") && (await pathModuleBinding(prog, unwrapExpr(ts, e.expression.expression))) ? name : undefined
}

/** Build a symbol-keyed resolver: strings and allowlists resolve only through `const` bindings and pure constant path calls. */
export const makeGuardResolver = (prog: DataflowProgram): GuardResolver => {
  const { ts } = prog
  const visiting = new Set<string>()
  const keyOf = async (n: TsExpression): Promise<string | undefined> => {
    const e = unwrapExpr(ts, n)
    return ts.isIdentifier(e) ? await prog.symbolId(e) : undefined
  }
  const foldConstPathCall = async (e: TsExpression, depth: number): Promise<string | undefined> => {
    const kind = await pathCallKind(prog, e)
    if (kind === undefined || !ts.isCallExpression(e) || e.arguments.length === 0) return undefined
    const parts: string[] = []
    for (const arg of e.arguments) {
      const s = await constStr(arg, depth + 1)
      if (s === undefined) return undefined
      parts.push(s)
    }
    if (kind === "resolve") {
      // Only fold path.resolve(...) when at least one segment is absolute so result is independent of process.cwd().
      if (!parts.some((p) => p.startsWith("/"))) return undefined
      return path.posix.resolve(...parts)
    }
    return path.posix.join(...parts)
  }
  const constStr = async (n: TsExpression, depth = 0): Promise<string | undefined> => {
    if (depth >= 8) return undefined
    const e = unwrapExpr(ts, n)
    if (ts.isStringLiteral(e) || ts.isNoSubstitutionTemplateLiteral(e)) return e.text
    const folded = await foldConstPathCall(e, depth)
    if (folded !== undefined) return folded
    const init = await constDeclInit(prog, e)
    return init !== undefined ? await constStr(init, depth + 1) : undefined
  }
  const resolver: GuardResolver = {
    keyOf,
    constStr: async (n) => await constStr(n),
    isStandard: async (n, kind) => await standardConstructor(prog, n, kind),
    isParsedUrl: async (n) => await immutableParsedUrl(prog, n),
    allowlist: async (n) => {
      const e = unwrapExpr(ts, n)
      const key = await keyOf(e)
      const init = await constDeclInit(prog, e)
      if (key === undefined || init === undefined || visiting.has(key)) return undefined
      visiting.add(key)
      const info = await extractAllowlistInit(ts, init, resolver)
      visiting.delete(key)
      return info !== undefined ? { ...info, keys: [key, ...info.keys] } : undefined
    },
  }
  return resolver
}

const isValidBase = (lit: string | undefined): lit is string =>
  lit !== undefined && lit.startsWith("/") && lit.length > 1 && !lit.endsWith("/") && !lit.includes("\0") && path.posix.normalize(lit) === lit

const isSepExpr = async (prog: DataflowProgram, raw: TsExpression, r: GuardResolver): Promise<boolean> => {
  const e = unwrapExpr(prog.ts, raw)
  if (prog.ts.isPropertyAccessExpression(e) && e.name.text === "sep") return await pathModuleBinding(prog, unwrapExpr(prog.ts, e.expression))
  return (await r.constStr(e)) === "/"
}

/** Return the constant base of `BASE + path.sep`, `BASE + "/"`, or `${BASE}/...` when it is a valid non-root directory. */
const sepAppendBase = async (prog: DataflowProgram, raw: TsExpression, r: GuardResolver): Promise<string | undefined> => {
  const { ts } = prog
  const e = unwrapExpr(ts, raw)
  if (ts.isTemplateExpression(e)) {
    const span = e.templateSpans[0]
    const ok = e.head.text.length === 0 && e.templateSpans.length === 1 && span !== undefined && span.literal.text.startsWith("/")
    const base = ok ? await r.constStr(span.expression) : undefined
    return isValidBase(base) ? base : undefined
  }
  if (!ts.isBinaryExpression(e) || e.operatorToken.kind !== ts.SyntaxKind.PlusToken || !(await isSepExpr(prog, e.right, r))) return undefined
  const base = await r.constStr(e.left)
  return isValidBase(base) ? base : undefined
}

const trailingSlashBase = (lit: string): string | undefined => {
  const base = lit.endsWith("/") ? lit.slice(0, -1) : undefined
  return isValidBase(base) ? base : undefined
}

const matchEqBase = async (ctx: GuardFlowCtx, raw: TsExpression, invert: boolean): Promise<string | undefined> => {
  const { ts } = ctx.prog
  const [inner, wasNot] = unwrapNeg(ts, raw)
  if (!ts.isBinaryExpression(inner)) return undefined
  const op = inner.operatorToken.kind
  const isEq = op === ts.SyntaxKind.EqualsEqualsEqualsToken || op === ts.SyntaxKind.EqualsEqualsToken
  const isNeq = op === ts.SyntaxKind.ExclamationEqualsEqualsToken || op === ts.SyntaxKind.ExclamationEqualsToken
  if ((!isEq && !isNeq) || isEq === (wasNot ? !invert : invert)) return undefined
  const [l, r] = [inner.left, inner.right]
  const [kl, kr, bl, br] = [await ctx.resolver.keyOf(l), await ctx.resolver.keyOf(r), await ctx.resolver.constStr(l), await ctx.resolver.constStr(r)]
  if (kl !== undefined && isValidBase(br)) return `${kl}${SEP}${br}`
  return kr !== undefined && isValidBase(bl) ? `${kr}${SEP}${bl}` : undefined
}

const matchSepStart = async (ctx: GuardFlowCtx, raw: TsExpression, invert: boolean): Promise<string | undefined> => {
  const { ts } = ctx.prog
  const [inner, wasNot] = unwrapNeg(ts, raw)
  if ((wasNot ? !invert : invert) || !ts.isCallExpression(inner) || !ts.isPropertyAccessExpression(inner.expression) || inner.expression.name.text !== "startsWith")
    return undefined
  const arg = inner.arguments[0]
  const subj = await ctx.resolver.keyOf(inner.expression.expression)
  const base = arg !== undefined ? await sepAppendBase(ctx.prog, arg, ctx.resolver) : undefined
  return subj !== undefined && base !== undefined ? `${subj}${SEP}${base}` : undefined
}

const addStrCallFacts = async (ctx: GuardFlowCtx, call: tsM.CallExpression, neg: boolean, out: Set<string>): Promise<void> => {
  const { ts } = ctx.prog
  if (!ts.isPropertyAccessExpression(call.expression)) return
  const allow = await matchSafeOriginAllowlistCall(ts, call, neg, ctx.resolver)
  if (allow !== undefined) out.add(["o", allow.target, allow.info.keys.join(KEY_SEP)].join(SEP))
  const [method, arg] = [call.expression.name.text, call.arguments[0]]
  const subj = await ctx.resolver.keyOf(call.expression.expression)
  if (!WEAK_STR_METHODS.has(method) || arg === undefined || subj === undefined) return
  const sepBase = !neg && method === "startsWith" ? await sepAppendBase(ctx.prog, arg, ctx.resolver) : undefined
  if (sepBase !== undefined) out.add(["p", subj, sepBase].join(SEP))
  const lit = await ctx.resolver.constStr(arg)
  if (lit === undefined || (neg && method !== "includes")) return
  out.add(["w", subj, neg ? "notIncludes" : method, lit].join(SEP))
  const litBase = !neg && method === "startsWith" ? trailingSlashBase(lit) : undefined
  if (litBase !== undefined) out.add(["p", subj, litBase].join(SEP))
}

/** Collect guard facts implied by `cond` holding (or failing when `invert`). */
export const collectCondFacts = async (ctx: GuardFlowCtx, cond: TsExpression, invert: boolean, out: Set<string>): Promise<void> => {
  const { ts } = ctx.prog
  const [inner, wasNot] = unwrapNeg(ts, cond)
  const effInv = wasNot ? !invert : invert
  if (ts.isBinaryExpression(inner)) {
    const op = inner.operatorToken.kind
    const isAnd = op === ts.SyntaxKind.AmpersandAmpersandToken
    const isOr = op === ts.SyntaxKind.BarBarToken
    if ((!effInv && isAnd) || (effInv && isOr)) {
      await collectCondFacts(ctx, inner.left, effInv, out)
      await collectCondFacts(ctx, inner.right, effInv, out)
      return
    }
    if (isAnd || isOr) {
      const eq = (await matchEqBase(ctx, inner.left, effInv)) ?? (await matchEqBase(ctx, inner.right, effInv))
      const sw = (await matchSepStart(ctx, inner.left, effInv)) ?? (await matchSepStart(ctx, inner.right, effInv))
      if (eq !== undefined && eq === sw) out.add(`p${SEP}${sw}`)
      return
    }
    const target = await matchSafeOriginTarget(ts, inner, effInv, ctx.resolver)
    if (target !== undefined) out.add(["o", target, ""].join(SEP))
    return
  }
  if (ts.isCallExpression(inner)) await addStrCallFacts(ctx, inner, effInv, out)
}

const collectionEscapes = async (ctx: GuardFlowCtx, sym: tsM.Symbol, seen: Set<tsM.Symbol>): Promise<boolean> => {
  const { prog } = ctx
  const { ts } = prog
  if (seen.has(sym)) return false
  seen.add(sym)
  const decl = sym.valueDeclaration
  const declName = decl !== undefined && ts.isVariableDeclaration(decl) ? decl.name : undefined
  if (decl !== undefined && ts.isVariableDeclaration(decl) && ts.isVariableDeclarationList(decl.parent) && ts.isVariableStatement(decl.parent.parent)) {
    const exported = decl.parent.parent.modifiers?.some((m) => m.kind === ts.SyntaxKind.ExportKeyword) === true
    if (exported && ts.isIdentifier(decl.name) && (await prog.isMutableCollection(decl.name))) return true
  }
  let escapes = false
  const visit = async (n: TsNode): Promise<void> => {
    if (escapes) return
    if (ts.isIdentifier(n) && n !== declName && (await prog.symbolOf(n)) === sym) escapes = await refEscapes(ctx, n, seen)
    await forEachChildAsync(n, visit)
  }
  await visit(ctx.sf)
  return escapes
}

const refEscapes = async (ctx: GuardFlowCtx, ref: tsM.Identifier, seen: Set<tsM.Symbol>): Promise<boolean> => {
  const { ts } = ctx.prog
  let cur: TsNode = ref
  let p = cur.parent
  while (p !== undefined && (ts.isAsExpression(p) || ts.isParenthesizedExpression(p) || ts.isNonNullExpression(p) || ts.isSatisfiesExpression(p))) {
    cur = p
    p = p.parent
  }
  if (ts.isPropertyAccessExpression(p) && p.expression === cur) {
    const isWrite =
      ts.isBinaryExpression(p.parent) &&
      p.parent.left === p &&
      p.parent.operatorToken.kind >= ts.SyntaxKind.FirstAssignment &&
      p.parent.operatorToken.kind <= ts.SyntaxKind.LastAssignment
    return !READ_MEMBERS.has(p.name.text) || isWrite
  }
  if (ts.isNewExpression(p) && ts.isIdentifier(p.expression) && p.expression.text === "Set") return false
  if (ts.isSpreadElement(p) && ts.isArrayLiteralExpression(p.parent)) return false
  if (ts.isVariableDeclaration(p) && p.initializer === cur && ts.isIdentifier(p.name)) {
    const alias = await ctx.prog.symbolOf(p.name)
    return alias === undefined || (await collectionEscapes(ctx, alias, seen))
  }
  return true
}

/** Build a memoized check that an allowlist symbol never escapes, is never mutated, and is never mutably exported. */
export const makeCollectionTrust = async (prog: DataflowProgram, sf: tsM.SourceFile): Promise<(ctx: GuardFlowCtx, key: string) => Promise<boolean>> => {
  const memo = new Map<string, boolean>()
  const byKey = new Map<string, tsM.Symbol>()
  const index = async (n: TsNode): Promise<void> => {
    if (prog.ts.isIdentifier(n)) {
      const id = await prog.symbolId(n)
      const sym = await prog.symbolOf(n)
      if (id !== undefined && sym !== undefined && !byKey.has(id)) byKey.set(id, sym)
    }
    await forEachChildAsync(n, index)
  }
  await index(sf)
  return async (ctx, key) => {
    const hit = memo.get(key)
    if (hit !== undefined) return hit
    const sym = byKey.get(key)
    const ok = sym !== undefined && !(await collectionEscapes(ctx, sym, new Set()))
    memo.set(key, ok)
    return ok
  }
}

export interface FunctionFlow {
  readonly graph: CfgGraph
  readonly df: DataflowResult
  readonly killsAt: ReadonlyMap<string, readonly MutationKill[]>
}

const killKey = (k: MutationKill): string => `${k.blockId}:${k.opIndex}:${k.reason}`

/** Build the CFG, run the shared data-flow fixpoint, and index the mutation kills each op introduces. */
export const analyzeFunctionFlow = async (prog: DataflowProgram, fn: tsM.FunctionLikeDeclaration): Promise<FunctionFlow> => {
  const graph = await buildCfg(prog, fn)
  const df = await runDataflow(prog, graph)
  const killsAt = new Map<string, readonly MutationKill[]>()
  for (const bid of df.reachable) {
    const ops = graph.blocks[bid]?.ops ?? []
    let prev = await stateAtOp(prog, df, graph, bid, 0)
    for (let i = 0; i < ops.length; i++) {
      const next = await stateAtOp(prog, df, graph, bid, i + 1)
      const fresh: MutationKill[] = []
      for (const [sym, list] of next.killed) {
        const before = new Set((prev.killed.get(sym) ?? []).map(killKey))
        for (const k of list) if (!before.has(killKey(k))) fresh.push(k)
      }
      if (fresh.length > 0) killsAt.set(`${bid}:${i}`, fresh)
      prev = next
    }
  }
  return { graph, df, killsAt }
}

const opContains = (op: CfgOp, node: TsNode): boolean => op.node.pos <= node.pos && node.end <= op.node.end

/** Locate the innermost reachable CFG op evaluating `node`. */
export const locateOp = (flow: FunctionFlow, node: TsNode): { readonly blockId: number; readonly opIndex: number } | undefined => {
  let best: { blockId: number; opIndex: number; span: number } | undefined
  for (const bid of flow.df.reachable) {
    const ops = flow.graph.blocks[bid]?.ops ?? []
    ops.forEach((op, i) => {
      const span = op.node.end - op.node.pos
      if (op.kind !== "assume" && opContains(op, node) && (best === undefined || span < best.span)) best = { blockId: bid, opIndex: i, span }
    })
  }
  return best
}

export type SinkKind = "ssrf" | "path"

export interface SinkVerdict {
  readonly status: "proved" | "refuted" | "inconclusive"
  readonly reasons: readonly string[]
  readonly weak: readonly WeakStringGuard[]
  readonly defs: readonly TsExpression[]
}

const originDepsOf = (must: ReadonlySet<string>): Map<string, readonly string[]> => {
  const m = new Map<string, readonly string[]>()
  for (const f of must) {
    const [tag, subj, extra] = f.split(SEP)
    if (tag !== "o" || subj === undefined || extra === undefined) continue
    const ks = extra.length > 0 ? extra.split(KEY_SEP).sort() : []
    const prev = m.get(subj)
    if (prev === undefined || ks.length < prev.length || (ks.length === prev.length && ks.join(KEY_SEP) < prev.join(KEY_SEP))) m.set(subj, ks)
  }
  return m
}

const intersect = (a: FlowFact, b: FlowFact): FlowFact => {
  const esc = new Map(a.esc)
  for (const [k, v] of b.esc) if (!esc.has(k)) esc.set(k, v)
  const must = new Set([...a.must].filter((f) => b.must.has(f) && !f.startsWith(`o${SEP}`)))
  const [oa, ob] = [originDepsOf(a.must), originDepsOf(b.must)]
  for (const [subj, da] of oa) {
    const db = ob.get(subj)
    if (db !== undefined) must.add(["o", subj, [...new Set([...da, ...db])].sort().join(KEY_SEP)].join(SEP))
  }
  return { must, esc }
}

const factEq = (a: FlowFact, b: FlowFact): boolean =>
  a.must.size === b.must.size && a.esc.size === b.esc.size && [...a.must].every((f) => b.must.has(f)) && [...a.esc.keys()].every((k) => b.esc.has(k))

/** Return the constant first argument of a `path.resolve(BASE, ...)` expression. */
export const resolveBaseOf = async (ctx: GuardFlowCtx, raw: TsExpression | undefined): Promise<string | undefined> => {
  if (raw === undefined || (await pathCallKind(ctx.prog, raw)) !== "resolve") return undefined
  const call = unwrapExpr(ctx.prog.ts, raw)
  const first = ctx.prog.ts.isCallExpression(call) ? call.arguments[0] : undefined
  return first !== undefined ? await ctx.resolver.constStr(first) : undefined
}

const allResolveDefs = async (ctx: GuardFlowCtx, state: DataflowState, sym: string, base: string): Promise<boolean> => {
  const defs = state.defs.get(sym) ?? []
  return defs.length > 0 && (await everyAsync(defs, async (d) => (await resolveBaseOf(ctx, d.expr)) === base))
}

const factHoldsAt = async (ctx: GuardFlowCtx, kind: SinkKind, fact: FlowFact, state: DataflowState, same: ReadonlySet<string>, may: ReadonlySet<string>): Promise<boolean> => {
  if ([...may].some((a) => fact.esc.has(a))) return false
  return await someAsync([...fact.must], async (f) => {
    const [tag, subj, extra] = f.split(SEP)
    if (subj === undefined || extra === undefined || !same.has(subj)) return false
    if (kind === "path") return tag === "p" && (await allResolveDefs(ctx, state, subj, extra))
    if (tag !== "o") return false
    const keys = extra.length > 0 ? extra.split(KEY_SEP) : []
    return await everyAsync(keys, async (k) => (await ctx.trustedCollection(k)) && isUnmutatedAlias(state, k))
  })
}

/** Decide whether a validated-URL / contained-path fact dominates the sink on every path with no intervening kill. */
export const querySinkFact = async (
  ctx: GuardFlowCtx,
  flow: FunctionFlow,
  sinkNode: TsNode,
  subjKey: string | undefined,
  kind: SinkKind,
  isBenignCall: (n: TsNode) => boolean | Promise<boolean>,
  onArgCall?: (call: tsM.CallExpression, argIndex: number) => Promise<ArgCallEffect>
): Promise<SinkVerdict> => {
  const at = locateOp(flow, sinkNode)
  if (at === undefined) return { status: "inconclusive", reasons: ["sink not located on a reachable CFG path"], weak: [], defs: [] }
  if (subjKey === undefined) return { status: "refuted", reasons: [], weak: [], defs: [] }
  const state = await stateAtOp(ctx.prog, flow.df, flow.graph, at.blockId, at.opIndex)
  const defs = (state.defs.get(subjKey) ?? []).flatMap((d) => (d.expr !== undefined ? [d.expr] : []))
  const aliases = mayAliases(state, subjKey)
  const same = await matchIdentities(ctx.prog, state, subjKey, aliases)
  const condMemo = new Map<string, ReadonlySet<string>>()
  const transferEdge = async (fact: FlowFact, edge: CfgEdge): Promise<FlowFact> => {
    if (edge.assume === undefined) return fact
    const key = `${edge.assume.condExpr.pos}:${edge.assume.negated}`
    let add = condMemo.get(key)
    if (add === undefined) {
      const out = new Set<string>()
      await collectCondFacts(ctx, edge.assume.condExpr, edge.assume.negated, out)
      condMemo.set(key, (add = out))
    }
    return add.size === 0 ? fact : { must: new Set([...fact.must, ...add]), esc: fact.esc }
  }
  const argCallMemo = new Map<string, ArgCallEffect>()
  const transferOp = async (fact: FlowFact, op: CfgOp, bid: number, i: number): Promise<FlowFact> => {
    const kills = await filterAsync(flow.killsAt.get(`${bid}:${i}`) ?? [], async (k) => k.reason !== ESCAPE_REASON || !(await isBenignCall(k.node)))
    const dead = new Set(kills.map((k) => k.symbolId))
    if (op.kind === "def") dead.add(op.symbolId)
    const esc = new Map(fact.esc)
    for (const k of kills) if (k.reason === ESCAPE_REASON && !esc.has(k.symbolId)) esc.set(k.symbolId, k.reason)
    let next: FlowFact = kills.length === 0 && op.kind !== "def" ? fact : { must: new Set([...fact.must].filter((f) => !dead.has(subjOf(f)))), esc }
    if (kind === "ssrf" && onArgCall !== undefined) {
      for (const call of findArgCalls(ctx.prog.ts, op, sinkNode)) {
        for (let aIdx = 0; aIdx < call.arguments.length; aIdx++) {
          const arg = unwrapExpr(ctx.prog.ts, call.arguments[aIdx]!)
          const argId = ctx.prog.ts.isIdentifier(arg) ? await ctx.prog.symbolId(arg) : undefined
          if (argId === undefined || !aliases.has(argId)) continue
          const memoKey = `${call.pos}:${aIdx}`
          let effect = argCallMemo.get(memoKey)
          if (effect === undefined) argCallMemo.set(memoKey, (effect = await onArgCall(call, aIdx)))
          next = applyArgCallEffect(next, argId, effect)
        }
      }
    }
    return next
  }
  let atSink: FlowFact | undefined
  const res = await queryFactDominates<FlowFact>({
    graph: flow.graph,
    sinkBlockId: at.blockId,
    sinkOpIndex: at.opIndex,
    initialFact: { must: new Set(), esc: new Map() },
    transferOp,
    transferEdge,
    join: intersect,
    equals: factEq,
    factHolds: async (f) => await factHoldsAt(ctx, kind, f, state, same, aliases),
    killedBy: async (f) => {
      atSink = f
      return [...aliases].map((a) => f.esc.get(a)).find((r) => r !== undefined)
    },
  })
  if (res.status !== "refuted") return { status: res.status, reasons: res.unmodeledReasons, weak: [], defs }
  if (res.killedBy !== undefined) return { status: "inconclusive", reasons: [`validated object ${res.killedBy}`], weak: [], defs }
  const weak: WeakStringGuard[] = []
  for (const f of atSink?.must ?? []) {
    const [tag, subj, gk, value] = f.split(SEP)
    if (tag === "w" && subj !== undefined && aliases.has(subj) && value !== undefined) weak.push({ kind: gk as WeakStringGuard["kind"], value })
  }
  return { status: "refuted", reasons: [], weak, defs }
}

export type { AllowlistInfo }
