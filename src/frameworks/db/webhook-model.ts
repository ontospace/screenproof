import { flatMapAsync, mapAsync } from "../../lang/ts/async"
import { lineOf, unwrapExpr, type TsExpression, type TsNode } from "../../verify/ast-utils"
import type { DataflowProgram } from "../../verify/ts-dataflow"
import { bconst, bgroup, bnot, batom, type RaceBool } from "../prisma/race-terms"
import { prismaObject, UnmodeledPrisma } from "../prisma/race-keys"
import { accessOf, nodeKey, sourceValueOf, stableAccess } from "./source-identity"
import { sqlColumnIn, type SqlPredicate, type SqlScalar, type SqlTable } from "./sql-ir"
import { dialectOf } from "./sql-dialect"
import { calleeName, isStrLit, sqlOperationsOf, type SqlCall } from "./toctou-sql"
import { MUTATION_METHODS } from "./webhook-cfg"
import { runWorkflow, type FlowEvaluation, type FlowState } from "./workflow-flow"

export type EventKey =
  | { readonly kind: "literal"; readonly text: string }
  | { readonly kind: "input"; readonly label: string; readonly payload: boolean }
  | { readonly kind: "delivery" }
  | { readonly kind: "concat"; readonly parts: readonly EventKey[] }

type Call = import("../../lang/ts").CallExpression
export interface HookEvent {
  readonly site: string
  readonly line: number
  readonly operation: "effect" | "check" | "append" | "insert" | "unique-create" | "begin" | "commit" | "rollback"
  readonly store?: string
  readonly keys?: readonly EventKey[]
  readonly result?: "applied" | "conflict" | "failed"
  readonly transaction?: string
}
export interface HookPath {
  readonly guard: RaceBool
  readonly events: readonly HookEvent[]
  readonly reason?: string
}
export interface HookModel {
  readonly paths: readonly HookPath[]
  readonly assumedStores: readonly string[]
}

type Value =
  | { readonly kind: "key"; readonly key: EventKey }
  | { readonly kind: "boolean"; readonly expr: RaceBool }
  | { readonly kind: "lookup"; readonly site: string }
  | { readonly kind: "count"; readonly expr: RaceBool }
  | { readonly kind: "sql"; readonly expr: RaceBool; readonly returning: boolean }
  | { readonly kind: "redis"; readonly applied: RaceBool }
  | { readonly kind: "payload"; readonly id: EventKey; readonly label: string }
  | { readonly kind: "number"; readonly value: number }
  | { readonly kind: "null" | "undefined" | "object" | "error" }
interface Store {
  readonly env: ReadonlyMap<string, Value>
  readonly events: readonly HookEvent[]
  readonly guard: RaceBool
  readonly transactions: ReadonlyMap<string, { readonly id: string; readonly root: string }>
  readonly aborted: ReadonlySet<string>
}
type State = FlowState<Value, Store>
type Outcome = FlowEvaluation<Value, Store>
const UNDEFINED = { kind: "undefined" } as const
const OBJECT = { kind: "object" } as const
// A declared sink has observable invocations, even when its implementation
// is outside the program. Count calls at the boundary. Never infer a database
// write, its durability, or membership in the caller's SQL transaction.
const outputCall = async (prog: DataflowProgram, call: Call): Promise<boolean> => {
  const { ts, checker } = prog
  if (!ts.isIdentifier(call.expression) || call.arguments.some((arg) => ts.isSpreadElement(arg))) return false
  const signature = await checker.getResolvedSignature(call)
  const d = signature?.getDeclaration()
  if (!signature || !d || !ts.isFunctionDeclaration(d) || d.body !== undefined || !d.type) return false
  const result = await signature.getReturnType()
  if ((result.flags & ts.TypeFlags.Void) !== 0) return true
  // In a source-only project the default lib may be unavailable.
  const type = d.type
  if (ts.isTypeReferenceNode(type) && ts.isIdentifier(type.typeName) && type.typeName.text === "Promise" && type.typeArguments?.[0]?.kind === ts.SyntaxKind.VoidKeyword) return true
  return (((await checker.getAwaitedType(result))?.flags ?? 0) & ts.TypeFlags.Void) !== 0
}
const MARKER_NAME = /^(?:processed[_-]?(?:events?|jobs?|webhooks?)|webhook[_-]?events?|(?:event|job)[_-]?(?:log|dedup)|idempotency[_-]?(?:log|key)s?)$/i
const ID_COLUMN = /^(?:id|(?:event|job|message|delivery)[_-]?id|idempotency[_-]?key)$/i
const PARAM_ID = /^(?:event|job|message|delivery)[_-]?(?:id|key)$/i
const knownUnique = (receiver: string, table: string, fields: readonly string[]): string => JSON.stringify([receiver, table, fields])

const toBool = (value: Value): RaceBool | undefined => {
  switch (value.kind) {
    case "boolean":
    case "count":
      return value.expr
    case "lookup":
      return batom(`marker:${value.site}`)
    case "sql":
    case "payload":
    case "object":
    case "error":
      return bconst(true)
    case "redis":
      return value.applied
    case "null":
    case "undefined":
      return bconst(false)
    case "number":
      return bconst(Boolean(value.value))
    case "key":
      return value.key.kind === "literal" ? bconst(value.key.text.length > 0) : undefined
  }
}

const sameValue = (l: Value, r: Value, strict: boolean): RaceBool | undefined => {
  if (l.kind === "key" && r.kind === "key") {
    if (l.key.kind === "literal" && r.key.kind === "literal") return bconst(l.key.text === r.key.text)
    return batom(`payload-compare:${JSON.stringify([l.key, r.key])}`)
  }
  if (l.kind === "number" && r.kind === "number") return bconst(l.value === r.value)
  if (l.kind === "count" && r.kind === "number") return r.value === 0 ? bnot(l.expr) : r.value === 1 ? l.expr : bconst(false)
  if (r.kind === "count" && l.kind === "number") return sameValue(r, l, strict)
  if (l.kind === "lookup" && (r.kind === "null" || (!strict && r.kind === "undefined"))) return bnot(batom(`marker:${l.site}`))
  if (r.kind === "lookup" && (l.kind === "null" || (!strict && l.kind === "undefined"))) return sameValue(r, l, strict)
  if (l.kind === "redis" && r.kind === "key" && r.key.kind === "literal") return r.key.text === "OK" ? l.applied : bconst(false)
  if (r.kind === "redis" && l.kind === "key") return sameValue(r, l, strict)
  if (l.kind === "redis" && (r.kind === "null" || (!strict && r.kind === "undefined"))) return bnot(l.applied)
  if (r.kind === "redis" && (l.kind === "null" || (!strict && l.kind === "undefined"))) return sameValue(r, l, strict)
  if ((l.kind === "null" || l.kind === "undefined") && (r.kind === "null" || r.kind === "undefined")) return bconst(!strict || l.kind === r.kind)
  if (l.kind === "boolean" && r.kind === "boolean") return bgroup("or", [bgroup("and", [l.expr, r.expr]), bgroup("and", [bnot(l.expr), bnot(r.expr)])])
  return undefined
}

export const lowerWebhookModel = async (prog: DataflowProgram, fn: import("../../lang/ts").FunctionLikeDeclaration): Promise<HookModel | undefined> => {
  const { ts } = prog
  if (fn.body === undefined) return undefined
  const assumed = new Set<string>()
  const known = new Set<string>()
  let primaryConstruction: TsNode | undefined
  const inspect = (node: TsNode): void => {
    if (primaryConstruction !== undefined || (node !== fn.body && (ts.isFunctionDeclaration(node) || ts.isFunctionExpression(node) || ts.isArrowFunction(node)))) return
    if (ts.isCallExpression(node) && ["constructEvent", "constructEventAsync"].includes(calleeName(ts, node) ?? "")) primaryConstruction = node
    else ts.forEachChild(node, inspect)
  }
  inspect(fn.body)
  const fail = (state: State, reason: string): Outcome[] => [{ state: { ...state, completion: { kind: "unsupported", reason } }, value: UNDEFINED }]
  const varId = async (name: import("../../lang/ts").Identifier): Promise<string | undefined> => {
    if (ts.isShorthandPropertyAssignment(name.parent)) {
      const d = (await prog.checker.getShorthandAssignmentValueSymbol(name.parent))?.valueDeclaration
      if (d !== undefined && "name" in d && d.name !== undefined) return await prog.symbolId(d.name as TsNode)
    }
    return await prog.symbolId(name)
  }
  const property = (value: Value, name: string): Value | undefined => {
    if (value.kind === "payload") return { kind: "key", key: name === "id" || ID_COLUMN.test(name) ? value.id : { kind: "input", label: `${value.label}.${name}`, payload: true } }
    if (value.kind === "sql" && (name === "rowCount" || name === "count" || (name === "length" && value.returning))) return { kind: "count", expr: value.expr }
    if (value.kind === "sql" && name === "rows") return value.returning ? value : { kind: "sql", expr: bconst(false), returning: true }
    return undefined
  }
  const direct = async (s: State, raw: TsExpression): Promise<Value> => {
    const e = unwrapExpr(ts, raw)
    if (ts.isIdentifier(e)) {
      const id = await varId(e)
      const val = id !== undefined ? s.store.env.get(id) : undefined
      if (val !== undefined) return val
    }
    const access = accessOf(prog, e)
    if (access !== undefined) {
      const val = property(await direct(s, access.object), access.key)
      if (val !== undefined) return val
    }
    const bool = await prog.isKnownConstantBool(e)
    if (bool !== undefined) return { kind: "boolean", expr: bconst(bool) }
    if (ts.isTemplateExpression(e)) {
      const parts: EventKey[] = [{ kind: "literal", text: e.head.text }]
      for (const span of e.templateSpans) {
        const value = await direct(s, span.expression)
        if (value.kind !== "key") throw new UnmodeledPrisma("webhook template references a non-scalar value")
        parts.push(value.key, { kind: "literal", text: span.literal.text })
      }
      return { kind: "key", key: { kind: "concat", parts } }
    }
    if (ts.isBinaryExpression(e) && e.operatorToken.kind === ts.SyntaxKind.PlusToken) {
      const left = await direct(s, e.left)
      const right = await direct(s, e.right)
      if (left.kind === "key" && right.kind === "key") return { kind: "key", key: { kind: "concat", parts: [left.key, right.key] } }
    }
    if (ts.isIdentifier(e) && e.text === "undefined" && (await prog.symbolOf(e))?.valueDeclaration === undefined) return UNDEFINED
    const underlying = await sourceValueOf(prog, e)
    if (underlying.kind === "literal") {
      if (underlying.value === null) return { kind: "null" }
      if (typeof underlying.value === "number") return { kind: "number", value: underlying.value }
      if (typeof underlying.value === "boolean") return { kind: "boolean", expr: bconst(underlying.value) }
      return { kind: "key", key: { kind: "literal", text: underlying.value } }
    }
    if (underlying.kind === "binding") {
      const t = await prog.checker.getTypeAtLocation(e)
      if ((t.flags & ts.TypeFlags.BooleanLike) !== 0) return { kind: "boolean", expr: batom(`source-bool:${underlying.key}`) }
      return { kind: "key", key: { kind: "input", label: underlying.key, payload: false } }
    }
    return OBJECT
  }
  const keyOf = async (state: State, expression: TsExpression): Promise<EventKey> => {
    const v = await direct(state, expression)
    if (v.kind === "key") return v.key
    if (v.kind === "number") return { kind: "literal", text: String(v.value) }
    throw new UnmodeledPrisma(`unknown marker value ${expression.getText()}`)
  }
  const branch = (s: State, v: Value, truth: boolean): State | undefined => {
    if (s.completion.kind !== "normal") return s
    const b = toBool(v)
    if (b === undefined) return fail(s, "unmodeled webhook branch condition")[0]!.state
    const guard = bgroup("and", [s.store.guard, truth ? b : bnot(b)])
    return guard.kind === "constant" && !guard.value ? undefined : { ...s, store: { ...s.store, guard } }
  }
  const bind = async (s: State, name: import("../../lang/ts").BindingName, value: Value): Promise<State> => {
    if (ts.isObjectBindingPattern(name)) {
      let next = s
      for (const item of name.elements) {
        const key = item.propertyName ?? item.name!
        if ((!ts.isIdentifier(key) && !ts.isStringLiteralLike(key)) || item.dotDotDotToken !== undefined || item.initializer !== undefined)
          return fail(next, "dynamic webhook destructuring")[0]!.state
        next = await bind(next, item.name!, property(value, key.text) ?? UNDEFINED)
      }
      return next
    }
    if (!ts.isIdentifier(name)) return fail(s, "unsupported webhook binding pattern")[0]!.state
    const bindId = await varId(name)
    return bindId === undefined ? fail(s, "unresolved webhook binding")[0]!.state : { ...s, store: { ...s.store, env: new Map([...s.store.env, [bindId, value]]) } }
  }
  const add = (s: State, event: HookEvent, value: Value): Outcome => ({ state: { ...s, store: { ...s.store, events: [...s.store.events, event] } }, value })
  const sqlKey = async (s: State, sc: SqlCall, raw: SqlScalar): Promise<EventKey> => {
    if (raw.kind === "string" || raw.kind === "integer") return { kind: "literal", text: String(raw.value) }
    if (raw.kind === "parameter" && sc.params[raw.index] !== undefined) return await keyOf(s, sc.params[raw.index]!)
    throw new UnmodeledPrisma("marker key does not resolve to its SQL value binding")
  }
  const sqlKeys = async (s: State, sc: SqlCall, table: SqlTable, p: SqlPredicate | undefined): Promise<ReadonlyMap<string, EventKey>> => {
    if (p?.kind === "and") return new Map([...(await sqlKeys(s, sc, table, p.left)), ...(await sqlKeys(s, sc, table, p.right))])
    if (p?.kind === "compare" && p.op === "=") {
      const left = sqlColumnIn(p.left, table)
      const right = sqlColumnIn(p.right, table)
      if (left !== undefined && right === undefined) return new Map([[left, await sqlKey(s, sc, p.right)]])
      if (right !== undefined && left === undefined) return new Map([[right, await sqlKey(s, sc, p.left)]])
    }
    throw new UnmodeledPrisma("processed marker lookup has an unsupported SQL predicate")
  }
  const onCall = async (s: State, call: Call, awaited: boolean): Promise<readonly Outcome[]> => {
    const name = calleeName(ts, call)
    const site = nodeKey(call)
    const source = { site, line: lineOf(call.getSourceFile(), call) }
    const access = accessOf(prog, call.expression)
    const rawReceiver = access !== undefined ? await stableAccess(prog, access.object) : undefined
    const delegate = access !== undefined ? accessOf(prog, access.object) : undefined
    const rawDb = delegate !== undefined ? await stableAccess(prog, delegate.object) : undefined
    const sqlTx = rawReceiver !== undefined ? s.store.transactions.get(rawReceiver) : undefined
    const ormTx = rawDb !== undefined ? s.store.transactions.get(rawDb) : undefined
    const receiver = sqlTx?.root ?? rawReceiver
    const db = ormTx?.root ?? rawDb
    const scope = (tx?: { readonly id: string }) => (tx !== undefined ? { transaction: tx.id } : {})
    const mark = batom(`marker:${site}`)
    const result = (returning = false): Value => ({ kind: "sql", expr: mark, returning })
    if (name === "constructEvent" || name === "constructEventAsync") {
      const id: EventKey = call === primaryConstruction ? { kind: "delivery" } : { kind: "input", label: site, payload: false }
      return [{ state: s, value: { kind: "payload", id, label: site } }]
    }
    if (name === "connect" || name === "getConnection" || name === "release") return [{ state: s, value: OBJECT }]
    if (name === "transaction" || name === "$transaction") {
      const cb = call.arguments[0]
      const param = cb !== undefined && (ts.isArrowFunction(cb) || ts.isFunctionExpression(cb)) ? cb.parameters[0]?.name : undefined
      const handle = param !== undefined && ts.isIdentifier(param) ? await stableAccess(prog, param) : undefined
      if (cb === undefined || (!ts.isArrowFunction(cb) && !ts.isFunctionExpression(cb)) || handle === undefined || receiver === undefined || sqlTx !== undefined)
        return fail(s, "unresolved or nested webhook transaction callback")
      if (!awaited && !ts.isReturnStatement(call.parent)) return fail(s, "webhook transaction callback is not awaited")
      const begin = add(s, { ...source, operation: "begin", transaction: site }, OBJECT)
      const start: Store = { ...begin.state.store, transactions: new Map([...s.store.transactions, [handle, { id: site, root: receiver }]]) }
      const outcomes = await runWorkflow(ts, { empty: UNDEFINED, eval: evalExpr, branch, bind }, cb.body, start)
      return outcomes.flatMap((end) => {
        if (end.completion.kind === "unsupported") return [{ state: end, value: UNDEFINED }]
        const failed = end.completion.kind === "throw" || end.store.aborted.has(site)
        const value = end.completion.kind === "return" ? end.completion.value : UNDEFINED
        const close = add(
          { ...end, store: { ...end.store, transactions: s.store.transactions } },
          { ...source, operation: failed ? "rollback" : "commit", transaction: site },
          value
        )
        return [{ state: end.completion.kind === "throw" ? close.state : { ...close.state, completion: { kind: "normal" as const } }, value }]
      })
    }
    const operation = sqlOperationsOf(ts, call, await dialectOf(prog, call))[0]
    const [sql, lowering] = [operation?.call, operation?.lowering]
    const parsed = lowering?.status === "statement" ? lowering.statement : undefined
    if (lowering?.status === "unparsed" || (lowering?.status === "unsupported" && lowering.ambiguous === true)) return fail(s, lowering.reason)
    if (lowering?.status === "unsupported" && lowering.writes.length > 0) return fail(s, `unparsed SQL mutation in webhook path: ${lowering.reason}`)
    if (parsed?.kind === "begin" || parsed?.kind === "commit" || parsed?.kind === "rollback") {
      if (receiver === undefined || rawReceiver === undefined || !awaited) return fail(s, "unresolved manual webhook transaction command")
      if ((parsed.kind === "begin" && sqlTx !== undefined) || (parsed.kind !== "begin" && sqlTx === undefined)) return fail(s, "mismatched webhook transaction boundary")
      const transaction = sqlTx?.id ?? site
      const transactions = new Map(s.store.transactions)
      if (parsed.kind === "begin") transactions.set(rawReceiver, { id: transaction, root: receiver })
      else transactions.delete(rawReceiver)
      const action = parsed.kind === "commit" && s.store.aborted.has(transaction) ? "rollback" : parsed.kind
      return [add({ ...s, store: { ...s.store, transactions } }, { ...source, operation: action, transaction }, OBJECT)]
    }
    if (
      receiver !== undefined &&
      sql !== undefined &&
      parsed?.kind === "insert" &&
      (MARKER_NAME.test(parsed.table.name.split(".").at(-1)!) || [...parsed.values.keys()].some((k) => k !== "id" && ID_COLUMN.test(k)))
    ) {
      const fields = [...(parsed.conflict?.columns.length ? parsed.conflict.columns : [...parsed.values.keys()].filter((k) => ID_COLUMN.test(k)))].sort()
      if (fields.length > 0 && fields.every((f) => parsed.values.has(f))) {
        const store = knownUnique(receiver, parsed.table.name, fields)
        const keys = await mapAsync(fields, async (field) => await sqlKey(s, sql, parsed.values.get(field)!))
        if (parsed.conflict !== undefined && parsed.conflict.columns.length === 0) assumed.add(`${parsed.table.name}(${fields.join(", ")})`)
        return [add(s, { ...source, operation: parsed.conflict !== undefined ? "insert" : "append", store, keys, ...scope(sqlTx) }, result(parsed.returnsRows))]
      }
    }
    if (receiver !== undefined && sql !== undefined && parsed?.kind === "select" && MARKER_NAME.test(parsed.table.name.split(".").at(-1)!)) {
      const vals = await sqlKeys(s, sql, parsed.table, parsed.where)
      const fields = [...vals.keys()].sort()
      return [
        add(s, { ...source, operation: "check", store: knownUnique(receiver, parsed.table.name, fields), keys: fields.map((k) => vals.get(k)!), ...scope(sqlTx) }, result(true)),
      ]
    }
    if (db !== undefined && delegate !== undefined && MARKER_NAME.test(delegate.key) && (name === "findUnique" || name === "findFirst" || name === "create")) {
      const options = await prismaObject(prog, call.arguments[0])
      const vals = await prismaObject(prog, options.get(name === "create" ? "data" : "where"))
      const fields = [...vals.keys()].filter((k) => ID_COLUMN.test(k)).sort()
      if (fields.length === 0 || (name !== "create" && fields.length !== vals.size)) return fail(s, "unresolved Prisma marker key")
      const store = knownUnique(db, delegate.key, fields)
      const keys = await mapAsync(fields, async (k) => await keyOf(s, vals.get(k)!))
      if (name === "findUnique") known.add(store)
      if (name !== "create") return [add(s, { ...source, operation: "check", store, keys, ...scope(ormTx) }, { kind: "lookup", site })]
      if (!awaited) return fail(s, "Prisma marker creation is not awaited")
      const inserted = add(s, { ...source, operation: "unique-create", store, keys, result: "applied", ...scope(ormTx) }, OBJECT)
      // PostgreSQL aborts the transaction at a duplicate key. MySQL and SQLite let it continue and commit.
      const dialect = await dialectOf(prog, call)
      if (ormTx !== undefined && dialect === "unresolved") return fail(s, "a duplicate key aborts the transaction only in PostgreSQL, and the client dialect is unresolved")
      const rejected = ormTx !== undefined && dialect === "postgresql" ? { ...s, store: { ...s.store, aborted: new Set([...s.store.aborted, ormTx.id]) } } : s
      const duplicate = add(rejected, { ...source, operation: "unique-create", store, keys, result: "conflict", ...scope(ormTx) }, { kind: "error" })
      return [inserted, { ...duplicate, state: { ...duplicate.state, completion: { kind: "throw", value: duplicate.value } } }]
    }
    if (
      name === "set" &&
      receiver !== undefined &&
      call.arguments[0] !== undefined &&
      call.arguments.slice(2).some((a) => isStrLit(ts, unwrapExpr(ts, a)) && (unwrapExpr(ts, a) as import("../../lang/ts").StringLiteralLike).text.toUpperCase() === "NX")
    ) {
      const key = await keyOf(s, call.arguments[0])
      if (
        call.arguments
          .slice(2)
          .some(
            (a) => isStrLit(ts, unwrapExpr(ts, a)) && ["EX", "PX", "EXAT", "PXAT"].includes((unwrapExpr(ts, a) as import("../../lang/ts").StringLiteralLike).text.toUpperCase())
          )
      )
        return fail(s, "expiring Redis markers need a delivery time bound")
      return [add(s, { ...source, operation: "insert", store: knownUnique(receiver, "redis", []), keys: [key] }, { kind: "redis", applied: mark })]
    }
    if (await outputCall(prog, call)) {
      if (!awaited && !ts.isReturnStatement(call.parent) && ((await prog.checker.getTypeAtLocation(call)).flags & ts.TypeFlags.Void) === 0)
        return fail(s, "an asynchronous output may outlive the delivery")
      const issued = add(s, { ...source, operation: "effect" }, UNDEFINED)
      // The observer may reject after being called. Its call is already
      // visible, including when a catch/finally later rolls SQL back.
      return [issued, { state: { ...issued.state, completion: { kind: "throw", value: { kind: "error" } } }, value: UNDEFINED }]
    }
    if (parsed?.kind === "insert" || parsed?.kind === "update" || parsed?.kind === "delete" || (name !== undefined && MUTATION_METHODS.has(name))) {
      return [add(s, { ...source, operation: "effect", ...scope(parsed !== undefined ? sqlTx : ormTx) }, OBJECT)]
    }
    if (receiver !== undefined && name !== undefined && ["del", "unlink", "flushall", "flushdb"].includes(name.toLowerCase()))
      return fail(s, "marker deletion can change redelivery state")
    if (name === "log" || name === "warn" || name === "error" || name === "json" || name === "text") return [{ state: s, value: OBJECT }]
    return fail(s, `unmodeled webhook call ${name ?? call.expression.getText()}`)
  }
  const evalExpr = async (raw: TsExpression, s: State, awaited: boolean): Promise<readonly Outcome[]> => {
    if (s.completion.kind !== "normal") return [{ state: s, value: UNDEFINED }]
    try {
      const e = unwrapExpr(ts, raw)
      if (ts.isAwaitExpression(e)) return await evalExpr(e.expression, s, true)
      if (ts.isCallExpression(e)) return await onCall(s, e, awaited)
      if (ts.isConditionalExpression(e))
        return await flatMapAsync(
          await evalExpr(e.condition, s, false),
          async ({ state, value }) =>
            await flatMapAsync([true, false], async (truth) => {
              const path = branch(state, value, truth)
              return path !== undefined ? await evalExpr(truth ? e.whenTrue : e.whenFalse, path, awaited) : []
            })
        )
      if (ts.isPrefixUnaryExpression(e) && e.operator === ts.SyntaxKind.ExclamationToken)
        return (await evalExpr(e.operand, s, awaited)).flatMap(({ state, value }) => {
          const b = toBool(value)
          return b !== undefined ? [{ state, value: { kind: "boolean", expr: bnot(b) } }] : fail(state, "opaque webhook negation")
        })
      if (ts.isBinaryExpression(e)) {
        const op = e.operatorToken.kind
        if (op === ts.SyntaxKind.EqualsToken && ts.isIdentifier(e.left))
          return await mapAsync(await evalExpr(e.right, s, awaited), async ({ state, value }) => ({
            state: await bind(state, e.left as import("../../lang/ts").Identifier, value),
            value,
          }))
        if (op === ts.SyntaxKind.AmpersandAmpersandToken || op === ts.SyntaxKind.BarBarToken) {
          const truth = op === ts.SyntaxKind.AmpersandAmpersandToken
          return await flatMapAsync(await evalExpr(e.left, s, false), async ({ state, value }) => {
            if (state.completion.kind !== "normal") return [{ state, value }]
            const rhs = branch(state, value, truth)
            const short = branch(state, value, !truth)
            return [...(rhs !== undefined ? await evalExpr(e.right, rhs, awaited) : []), ...(short !== undefined ? [{ state: short, value }] : [])]
          })
        }
        const strict = op === ts.SyntaxKind.EqualsEqualsEqualsToken || op === ts.SyntaxKind.ExclamationEqualsEqualsToken
        const equal = op === ts.SyntaxKind.EqualsEqualsEqualsToken || op === ts.SyntaxKind.EqualsEqualsToken
        if (strict || equal || op === ts.SyntaxKind.ExclamationEqualsToken) {
          return await flatMapAsync(await evalExpr(e.left, s, false), async (left) =>
            (await evalExpr(e.right, left.state, false)).flatMap((right) => {
              const eq = sameValue(left.value, right.value, strict)
              return eq !== undefined ? [{ state: right.state, value: { kind: "boolean", expr: equal ? eq : bnot(eq) } }] : fail(right.state, "unsupported webhook comparison")
            })
          )
        }
        if (op >= ts.SyntaxKind.FirstAssignment && op <= ts.SyntaxKind.LastAssignment) return fail(s, "marker value may change through property assignment")
        if (op === ts.SyntaxKind.GreaterThanToken || op === ts.SyntaxKind.LessThanEqualsToken) {
          const left = await direct(s, e.left)
          const right = await direct(s, e.right)
          if (left.kind === "count" && right.kind === "number" && right.value === 0)
            return [{ state: s, value: { kind: "boolean", expr: op === ts.SyntaxKind.GreaterThanToken ? left.expr : bnot(left.expr) } }]
        }
      }
      if (ts.isNewExpression(e)) return [{ state: s, value: { kind: "error" } }]
      return [{ state: s, value: await direct(s, e) }]
    } catch (error) {
      if (!(error instanceof UnmodeledPrisma)) throw error
      return fail(s, error.message)
    }
  }

  let entry: State = { store: { env: new Map(), events: [], guard: bconst(true), transactions: new Map(), aborted: new Set() }, completion: { kind: "normal" } }
  let sourceBound = primaryConstruction !== undefined
  for (const p of fn.parameters) {
    const type = await prog.checker.getTypeAtLocation(p.name)
    if ((await type.getProperty("id")) !== undefined || (await type.getProperty("eventId")) !== undefined || (await type.getProperty("jobId")) !== undefined) {
      const label = nodeKey(p.name)
      const id: EventKey = sourceBound ? { kind: "input", label, payload: false } : { kind: "delivery" }
      entry = await bind(entry, p.name, { kind: "payload", id, label })
      sourceBound = true
    } else if (!sourceBound && ts.isIdentifier(p.name) && PARAM_ID.test(p.name.text)) {
      entry = await bind(entry, p.name, { kind: "key", key: { kind: "delivery" } })
      sourceBound = true
    }
  }
  // FindUnique declares the contract of its unique selector. Record it from
  // the modeled calls even when a sibling branch runs the insert.
  const outcomes = await runWorkflow(ts, { empty: UNDEFINED, eval: evalExpr, branch, bind }, fn.body, entry.store)
  return {
    paths: outcomes
      .map((s) => ({
        guard: s.store.guard,
        events: s.store.events,
        ...(s.completion.kind === "unsupported" ? { reason: s.completion.reason } : s.store.transactions.size > 0 ? { reason: "manual marker transaction is still open" } : {}),
      }))
      .flatMap((p) => {
        const unresolved = p.events.find((ev) => ev.operation === "unique-create" && ev.store !== undefined && !known.has(ev.store))
        return [{ ...p, ...(unresolved !== undefined ? { reason: "Prisma marker creation has no matching unique selector contract" } : {}) }]
      }),
    assumedStores: [...assumed],
  }
}
