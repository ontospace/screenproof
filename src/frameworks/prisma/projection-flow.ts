import { flatMapAsync, mapAsync, someAsync } from "../../lang/ts/async"
import { lineOf, unwrapExpr, type TsExpression } from "../../verify/ast-utils"
import { accessOf, nodeKey, sourceValueOf, stableAccess } from "../db/source-identity"
import { runWorkflow, type FlowEvaluation, type FlowState } from "../db/workflow-flow"
import { parsePrismaCall, type ExtractCtx, type FnNode, type ModelCall } from "./extract-helpers"
import { prismaObject, UnmodeledPrisma } from "./race-keys"
import { batom, bconst, bgroup, bnot, type RaceBool } from "./race-terms"
import { lookupPrismaModel } from "./schema"

type Value =
  | { readonly kind: "client"; readonly identity: string; readonly delegate?: string }
  | { readonly kind: "boolean"; readonly test: RaceBool }
  | { readonly kind: "record"; readonly fields: ReadonlyMap<string, Value>; readonly sources: readonly string[]; readonly mode?: "select" | "omit" | "destructure" }
  | { readonly kind: "field"; readonly source: Origin }
  | { readonly kind: "list"; readonly values: readonly Value[] }
  | { readonly kind: "overlay"; readonly gate: RaceBool; readonly newer: Value; readonly older: Value }
  | { readonly kind: "empty" }
  | { readonly kind: "opaque"; readonly key: string }

export interface Origin {
  readonly site: string
  readonly column: string
  readonly present: RaceBool
}
export interface ClientOperation {
  readonly site: string
  readonly line: number
  readonly label: string
  readonly client: string
  readonly operation: "read" | "write" | "delete"
}
export interface ProjectionPath {
  readonly test: RaceBool
  readonly operations: readonly ClientOperation[]
  readonly fields: readonly Origin[]
  readonly sources: readonly string[]
  readonly mode?: "select" | "omit" | "destructure"
  readonly reason?: string
}
export interface ProjectionFlow {
  readonly paths: readonly ProjectionPath[]
  readonly calls: ReadonlyMap<string, ModelCall>
}

interface Store {
  readonly bindings: ReadonlyMap<string, Value>
  readonly test: RaceBool
  readonly operations: readonly ClientOperation[]
}
type State = FlowState<Value, Store>
type Result = FlowEvaluation<Value, Store>
const EMPTY = { kind: "empty" } as const
const CALL_READ = /^(?:find|count|aggregate|groupBy|\$queryRaw)/
const CALL_WRITE = /^(?:create|update|upsert|delete|\$executeRaw)/
const RAW = /^\$(?:executeRaw|queryRaw)(?:Unsafe)?$/
const sourcesOf = (v: Value): readonly string[] =>
  v.kind === "record"
    ? v.sources
    : v.kind === "field"
      ? [v.source.site]
      : v.kind === "list"
        ? v.values.flatMap(sourcesOf)
        : v.kind === "overlay"
          ? [...sourcesOf(v.newer), ...sourcesOf(v.older)]
          : []
const originOf = (v: Value): readonly Origin[] =>
  v.kind === "record"
    ? [...v.fields.values()].flatMap(originOf)
    : v.kind === "field"
      ? [v.source]
      : v.kind === "list"
        ? v.values.flatMap(originOf)
        : v.kind === "overlay"
          ? [
              ...originOf(v.newer).map((o) => ({ ...o, present: bgroup("and", [o.present, v.gate]) })),
              ...originOf(v.older).map((o) => ({ ...o, present: bgroup("and", [o.present, bnot(v.gate)]) })),
            ]
          : []
const truth = (v: Value): RaceBool =>
  v.kind === "boolean" ? v.test : v.kind === "empty" ? bconst(false) : v.kind === "opaque" ? batom(v.key) : v.kind === "field" ? v.source.present : bconst(true)

const property = (v: Value, col: string): Value | undefined =>
  v.kind === "record"
    ? (v.fields.get(col) ?? EMPTY)
    : v.kind === "client" && v.delegate === undefined
      ? { ...v, delegate: col }
      : v.kind === "list" && /^\d+$/.test(col)
        ? (v.values[0] ?? EMPTY)
        : undefined

export const lowerProjectionFlow = async (ctx: ExtractCtx, fn: FnNode, tx?: { readonly callback: string; readonly outer: string }): Promise<ProjectionFlow | undefined> => {
  if (ctx.prog === undefined || fn.body === undefined) return undefined
  const prog = ctx.prog
  const { ts } = ctx
  const calls = new Map<string, ModelCall>()
  const fail = (s: State, reason: string): Result[] => [{ state: { ...s, completion: { kind: "unsupported", reason } }, value: EMPTY }]
  const binding = async (name: import("../../lang/ts").Identifier): Promise<string | undefined> => {
    if (ts.isShorthandPropertyAssignment(name.parent)) {
      const decl = (await prog.checker.getShorthandAssignmentValueSymbol(name.parent))?.valueDeclaration
      if (decl !== undefined && "name" in decl && decl.name !== undefined) return await prog.symbolId(decl.name as import("../../lang/ts").Node)
    }
    return await prog.symbolId(name)
  }
  const bind = async (s: State, name: import("../../lang/ts").BindingName, v: Value): Promise<State> => {
    if (ts.isIdentifier(name)) {
      const key = await binding(name)
      return key === undefined ? fail(s, "unresolved database value binding")[0]!.state : { ...s, store: { ...s.store, bindings: new Map([...s.store.bindings, [key, v]]) } }
    }
    if (!ts.isObjectBindingPattern(name) || (v.kind !== "record" && v.kind !== "client" && v.kind !== "opaque"))
      return fail(s, "unsupported destructuring of a database value")[0]!.state
    const dropped = new Set<string>()
    let next = s
    for (const el of name.elements) {
      const propName = el.propertyName ?? el.name!
      if ((!ts.isIdentifier(propName) && !ts.isStringLiteralLike(propName)) || el.initializer !== undefined)
        return fail(next, "computed key or default in database object destructuring")[0]!.state
      if (el.dotDotDotToken !== undefined) {
        if (v.kind === "client") return fail(next, "unresolved client rest alias")[0]!.state
        next = await bind(
          next,
          el.name!,
          v.kind === "opaque" ? { kind: "opaque", key: `${v.key}.$rest` } : { ...v, mode: "destructure", fields: new Map([...v.fields].filter(([key]) => !dropped.has(key))) }
        )
      } else {
        const bound = v.kind === "opaque" ? ({ kind: "opaque", key: `${v.key}.${propName.text}` } as const) : (property(v, propName.text) ?? EMPTY)
        next = await bind(next, el.name!, bound)
        dropped.add(propName.text)
      }
    }
    return next
  }
  const branch = (s: State, v: Value, yes: boolean): State | undefined => {
    if (s.completion.kind !== "normal") return s
    const condition = truth(v)
    const test = bgroup("and", [s.store.test, yes ? condition : bnot(condition)])
    return test.kind === "constant" && !test.value ? undefined : { ...s, store: { ...s.store, test } }
  }
  const get = async (s: State, raw: TsExpression): Promise<Value> => {
    const e = unwrapExpr(ts, raw)
    const id = ts.isIdentifier(e) ? await binding(e) : undefined
    const v = id !== undefined ? s.store.bindings.get(id) : undefined
    if (v !== undefined) return v
    const identity = await stableAccess(prog, e)
    if (tx !== undefined && (identity === tx.callback || identity === tx.outer)) return { kind: "client", identity }
    const access = accessOf(prog, e)
    if (access !== undefined) {
      const selected = property(await get(s, access.object), access.key)
      if (selected !== undefined) return selected
    }
    const constBool = await prog.isKnownConstantBool(e)
    if (constBool !== undefined) return { kind: "boolean", test: bconst(constBool) }
    const source = await sourceValueOf(prog, e)
    return source.kind === "literal" ? { kind: "boolean", test: bconst(Boolean(source.value)) } : { kind: "opaque", key: source.key }
  }
  const resultShape = async (state: State, call: ModelCall, key: string): Promise<Value> => {
    const args = await prismaObject(prog, call.call.node.arguments[0])
    const select = args.get("select")
    const omit = args.get("omit")
    if ((select !== undefined && omit !== undefined) || args.has("include")) throw new UnmodeledPrisma("unresolved or incompatible Prisma projection clauses")
    const mask = await prismaObject(prog, select ?? omit)
    const fields = new Map<string, Value>()
    for (const column of call.model.fields) {
      const value = mask.get(column)
      const test = value !== undefined ? truth(await get(state, value)) : undefined
      const present = select !== undefined ? (test ?? bconst(false)) : test !== undefined ? bnot(test) : bconst(true)
      fields.set(column, { kind: "field", source: { site: key, column, present } })
    }
    const record: Value = { kind: "record", fields, sources: [key], ...(select !== undefined ? { mode: "select" } : omit !== undefined ? { mode: "omit" } : {}) }
    return call.call.method === "findMany" ? { kind: "list", values: [record] } : record
  }
  const call = async (s: State, node: import("../../lang/ts").CallExpression, awaited: boolean): Promise<readonly Result[]> => {
    const p = await parsePrismaCall(ctx, node)
    const member = accessOf(prog, node.expression)
    const receiver = member !== undefined ? await get(s, member.object) : undefined
    const name = member?.key ?? ""
    let next = s
    if (tx !== undefined && (p !== undefined || RAW.test(name) || (receiver?.kind === "client" && (CALL_READ.test(name) || CALL_WRITE.test(name))))) {
      if (receiver?.kind !== "client") return fail(s, `unresolved client of ${node.expression.getText()}`)
      if (!awaited && !ts.isReturnStatement(node.parent) && !ts.isArrowFunction(node.parent)) return fail(s, `unawaited client operation ${node.expression.getText()}`)
      const operation = CALL_READ.test(name) ? "read" : name.startsWith("delete") ? "delete" : "write"
      const effect: ClientOperation = { site: nodeKey(node), line: lineOf(ctx.sf, node), label: node.expression.getText(), client: receiver.identity, operation }
      next = { ...s, store: { ...s.store, operations: [...s.store.operations, effect] } }
    }
    const model = p !== undefined && p.method.startsWith("find") ? lookupPrismaModel(ctx.schema, p.model) : undefined
    const reject: Result[] = awaited ? [{ state: { ...next, completion: { kind: "throw", value: EMPTY } }, value: EMPTY }] : []
    if (p !== undefined && model !== undefined && model.sensitiveFields.length > 0 && tx === undefined) {
      const site = nodeKey(node)
      const entry = { call: p, model }
      calls.set(site, entry)
      try {
        const value = await resultShape(s, entry, site)
        return [{ state: next, value }, ...(awaited && !p.method.endsWith("OrThrow") && p.method !== "findMany" ? [{ state: next, value: EMPTY }] : []), ...reject]
      } catch (error) {
        if (!(error instanceof UnmodeledPrisma)) throw error
        return fail(next, error.message)
      }
    }
    if (p !== undefined || receiver?.kind === "client") return [{ state: next, value: { kind: "opaque", key: nodeKey(node) } }, ...reject]
    if (
      (await someAsync(node.arguments, async (a) => {
        const v = await get(s, a)
        return v.kind === "client" || sourcesOf(v).length > 0
      })) ||
      receiver?.kind === "record"
    )
      return fail(s, `opaque call can consume or mutate the Prisma value: ${node.expression.getText()}`)
    return [{ state: next, value: { kind: "opaque", key: nodeKey(node) } }, ...reject]
  }
  const evalExpr = async (raw: TsExpression, s: State, awaited: boolean): Promise<readonly Result[]> => {
    if (s.completion.kind !== "normal") return [{ state: s, value: EMPTY }]
    const e = unwrapExpr(ts, raw)
    if (ts.isAwaitExpression(e)) return await evalExpr(e.expression, s, true)
    if (ts.isCallExpression(e)) return await call(s, e, awaited)
    if (ts.isConditionalExpression(e))
      return await flatMapAsync(
        await evalExpr(e.condition, s, false),
        async ({ state, value }) =>
          await flatMapAsync([true, false], async (yes) => {
            const next = branch(state, value, yes)
            return next !== undefined ? await evalExpr(yes ? e.whenTrue : e.whenFalse, next, awaited) : []
          })
      )
    if (ts.isPrefixUnaryExpression(e) && e.operator === ts.SyntaxKind.ExclamationToken)
      return (await evalExpr(e.operand, s, false)).map(({ state, value }) => ({ state, value: { kind: "boolean", test: bnot(truth(value)) } }))
    if (ts.isBinaryExpression(e)) {
      const op = e.operatorToken.kind
      if (op === ts.SyntaxKind.EqualsToken && ts.isIdentifier(e.left))
        return await mapAsync(await evalExpr(e.right, s, awaited), async ({ state, value }) => ({
          state: state.completion.kind === "normal" ? await bind(state, e.left as import("../../lang/ts").Identifier, value) : state,
          value,
        }))
      if (op === ts.SyntaxKind.AmpersandAmpersandToken || op === ts.SyntaxKind.BarBarToken || op === ts.SyntaxKind.QuestionQuestionToken) {
        const yes = op === ts.SyntaxKind.AmpersandAmpersandToken
        return await flatMapAsync(await evalExpr(e.left, s, awaited), async ({ state, value }) => {
          if (state.completion.kind !== "normal") return [{ state, value }]
          if (op === ts.SyntaxKind.QuestionQuestionToken)
            return value.kind === "empty" ? await evalExpr(e.right, state, awaited) : value.kind === "opaque" ? fail(state, "unresolved nullable fallback") : [{ state, value }]
          const long = branch(state, value, yes)
          const short = branch(state, value, !yes)
          return [...(long !== undefined ? await evalExpr(e.right, long, awaited) : []), ...(short !== undefined ? [{ state: short, value }] : [])]
        })
      }
      if (op >= ts.SyntaxKind.FirstAssignment && op <= ts.SyntaxKind.LastAssignment) return fail(s, "database value may change through property assignment")
      const values = [await get(s, e.left), await get(s, e.right)]
      if (values.some((v) => sourcesOf(v).length > 0)) return [{ state: s, value: { kind: "list", values } }]
    }
    if (ts.isObjectLiteralExpression(e)) {
      type RecordValue = Extract<Value, { kind: "record" }>
      let partial: readonly { state: State; value: RecordValue }[] = [{ state: s, value: { kind: "record", fields: new Map(), sources: [], mode: "destructure" } }]
      for (const p of e.properties) {
        if (!ts.isPropertyAssignment(p) && !ts.isShorthandPropertyAssignment(p) && !ts.isSpreadAssignment(p)) return fail(s, "computed projection field")
        const source = ts.isShorthandPropertyAssignment(p) ? p.name : ts.isSpreadAssignment(p) ? p.expression : p.initializer
        partial = await flatMapAsync(partial, async (prior) =>
          (await evalExpr(source, prior.state, awaited)).map(({ state, value }) => {
            const fields = new Map(prior.value.fields)
            if (ts.isSpreadAssignment(p)) {
              if (value.kind !== "record" && value.kind !== "empty")
                return { state: fail(state, "opaque spread can replace projected database values")[0]!.state, value: prior.value }
              if (value.kind === "record")
                for (const [key, entry] of value.fields) {
                  const previous = fields.get(key)
                  fields.set(key, entry.kind === "field" && previous !== undefined ? { kind: "overlay", gate: entry.source.present, newer: entry, older: previous } : entry)
                }
            } else {
              if (!ts.isIdentifier(p.name) && !ts.isStringLiteralLike(p.name) && !ts.isNumericLiteral(p.name))
                return { state: fail(state, "computed projection field")[0]!.state, value: prior.value }
              fields.set(p.name.text, value)
            }
            return { state, value: { ...prior.value, fields, sources: [...new Set([...prior.value.sources, ...sourcesOf(value)])] } }
          })
        )
      }
      return partial
    }
    if (ts.isArrayLiteralExpression(e)) return [{ state: s, value: { kind: "list", values: await mapAsync(e.elements, async (item) => await get(s, item)) } }]
    return [{ state: s, value: await get(s, e) }]
  }
  const initial: Store = { bindings: new Map(), test: bconst(true), operations: [] }
  const endings = await runWorkflow(ts, { empty: EMPTY, eval: evalExpr, bind, branch }, fn.body, initial)
  return {
    calls,
    paths: endings.map(({ store, completion }) => {
      const value = completion.kind === "return" ? completion.value : EMPTY
      return {
        test: store.test,
        operations: store.operations,
        fields: originOf(value),
        sources: sourcesOf(value),
        ...(value.kind === "record" && value.mode !== undefined ? { mode: value.mode } : {}),
        ...(completion.kind === "unsupported" ? { reason: completion.reason } : {}),
      }
    }),
  }
}
