// A source path keeps physical connection or lock identity, the actual operation
// order, and exceptional completions. Calls may reject before taking effect;
// rollback and release are obligations under successful cleanup transport.
import { flatMapAsync, mapAsync, someAsync } from "../../lang/ts/async"
import { lineOf, unwrapExpr, type TsExpression, type TsNode } from "../../verify/ast-utils"
import type { DataflowProgram } from "../../verify/ts-dataflow"
import { batom, bconst, bgroup, bnot, type RaceBool } from "../prisma/race-terms"
import { accessOf, isPooledReceiver, nodeKey, sourceValueOf, stableAccess } from "./source-identity"
import { dialectOf } from "./sql-dialect"
import { calleeName, isFnNode, SQL_METHOD_NAMES, sqlOperationsOf } from "./toctou-sql"
import { runWorkflow, type FlowEvaluation, type FlowState } from "./workflow-flow"

type Call = import("../../lang/ts").CallExpression
type Fn = import("../../lang/ts").FunctionLikeDeclaration
export type ResourceOpKind = "checkout" | "begin" | "commit" | "rollback" | "query" | "drop" | "lock" | "unlock" | "hand-off" | "reject"
export interface ResourceOp {
  readonly kind: ResourceOpKind
  readonly key: string
  readonly site: string
  readonly line: number
  readonly label: string
  readonly token?: string
}
export interface ResourcePath {
  readonly guard: RaceBool
  readonly ops: readonly ResourceOp[]
  readonly reason?: string
}
export interface ResourceFlow {
  readonly paths: readonly ResourcePath[]
}

type Value =
  | { readonly kind: "boolean"; readonly expr: RaceBool }
  | { readonly kind: "reference"; readonly key: string; readonly token?: string }
  | { readonly kind: "literal"; readonly value: string | number | boolean | null | undefined }
  | { readonly kind: "opaque"; readonly key: string }
type Store = { readonly values: ReadonlyMap<string, Value>; readonly guard: RaceBool; readonly ops: readonly ResourceOp[] }
type State = FlowState<Value, Store>
type Outcome = FlowEvaluation<Value, Store>
const empty: Value = { kind: "literal", value: undefined }
const isBegin = new Set(["startTransaction", "beginTransaction", "begin"])
const isRollback = new Set(["rollback", "abortTransaction", "rollbackTransaction"])
const isCommit = new Set(["commit", "commitTransaction"])
const acquire = new Set(["acquire", "acquireLock"])
const release = new Set(["unlock", "releaseLock", "release", "del", "unlink"])
const promiseJoin = new Set(["all", "race", "allSettled", "any"])

const truth = (v: Value): RaceBool => (v.kind === "boolean" ? v.expr : v.kind === "literal" ? bconst(Boolean(v.value)) : v.kind === "reference" ? bconst(true) : batom(v.key))
const equal = (x: Value, y: Value): RaceBool | undefined => {
  if (x.kind === "literal" && y.kind === "literal") return bconst(x.value === y.value)
  if (x.kind === "reference" && y.kind === "reference") return bconst(x.key === y.key && x.token === y.token)
  if (x.kind === "boolean" && y.kind === "literal" && typeof y.value === "boolean") return y.value ? x.expr : bnot(x.expr)
  if (y.kind === "boolean" && x.kind === "literal" && typeof x.value === "boolean") return x.value ? y.expr : bnot(y.expr)
  if (x.kind === "literal" && x.value == null) return bnot(truth(y))
  if (y.kind === "literal" && y.value == null) return bnot(truth(x))
  return undefined
}

export const enclosingResourceFunction = (prog: DataflowProgram, site: TsNode): Fn | undefined => {
  for (let node: TsNode | undefined = site; node !== undefined; node = node.parent) if (isFnNode(prog.ts, node)) return node
  return undefined
}

export const lowerResourceFlow = async (prog: DataflowProgram, fn: Fn, track: "transaction" | "lock"): Promise<ResourceFlow | undefined> => {
  const { ts } = prog
  if (fn.body === undefined) return undefined
  const failed = (s: State, reason: string): Outcome[] => [{ state: { ...s, completion: { kind: "unsupported", reason } }, value: empty }]
  const branch = (s: State, v: Value, yes: boolean): State | undefined => {
    if (s.completion.kind !== "normal") return s
    const test = truth(v)
    const guard = bgroup("and", [s.store.guard, yes ? test : bnot(test)])
    return guard.kind === "constant" && !guard.value ? undefined : { ...s, store: { ...s.store, guard } }
  }
  const bind = async (s: State, name: import("../../lang/ts").BindingName, val: Value): Promise<State> => {
    if (!ts.isIdentifier(name)) return failed(s, "resource binding is destructured")[0]!.state
    const id = await prog.symbolId(name)
    return id === undefined ? failed(s, "resource binding is unresolved")[0]!.state : { ...s, store: { ...s.store, values: new Map([...s.store.values, [id, val]]) } }
  }
  const get = async (s: State, raw: TsExpression): Promise<Value> => {
    const e = unwrapExpr(ts, raw)
    if (ts.isIdentifier(e)) {
      const id = await prog.symbolId(e)
      const bound = id !== undefined ? s.store.values.get(id) : undefined
      if (bound !== undefined) return bound
      if (e.text === "undefined" && (await prog.symbolOf(e))?.valueDeclaration === undefined) return empty
    }
    const p = accessOf(prog, e)
    if (p !== undefined) {
      const base = await get(s, p.object)
      if (base.kind === "reference") return { kind: "reference", key: JSON.stringify([base.key, p.key]) }
    }
    const source = await sourceValueOf(prog, e)
    if (source.kind === "literal") return { kind: "literal", value: source.value }
    if (source.kind === "binding") return { kind: "reference", key: source.key }
    return { kind: "opaque", key: nodeKey(e) }
  }
  const keyValue = async (s: State, raw: TsExpression): Promise<string | undefined> => {
    const e = unwrapExpr(ts, raw)
    if (ts.isTemplateExpression(e)) {
      let key = JSON.stringify(e.head.text)
      for (const span of e.templateSpans) {
        const value = await keyValue(s, span.expression)
        if (value === undefined) return undefined
        key += JSON.stringify([value, span.literal.text])
      }
      return `template:${key}`
    }
    const value = await get(s, e)
    if (value.kind === "literal") return JSON.stringify(["literal", value.value])
    return value.kind === "reference" ? value.key : undefined
  }
  const emit = (s: State, call: TsNode, kind: ResourceOpKind, key: string, value: Value = empty, token?: string): Outcome => ({
    state: {
      ...s,
      store: {
        ...s.store,
        ops: [
          ...s.store.ops,
          { kind, key, site: nodeKey(call), line: lineOf(call.getSourceFile(), call), label: call.getText().slice(0, 100), ...(token !== undefined ? { token } : {}) },
        ],
      },
    },
    value,
  })
  const rejection = (s: State, call: TsNode): Outcome => {
    const op = emit(s, call, "reject", "")
    return { ...op, state: { ...op.state, completion: { kind: "throw", value: { kind: "opaque", key: `exception:${nodeKey(call)}` } } } }
  }
  const onCall = async (s: State, call: Call, awaited: boolean): Promise<readonly Outcome[]> => {
    const name = calleeName(ts, call)
    const access = accessOf(prog, call.expression)
    const recv = access !== undefined ? await get(s, access.object) : undefined
    const receiver =
      track === "transaction" && access !== undefined && (await isPooledReceiver(prog, access.object))
        ? nodeKey(call)
        : recv?.kind === "reference"
          ? recv.key
          : access !== undefined
            ? await stableAccess(prog, access.object)
            : undefined
    const stable = receiver ?? nodeKey(call.expression)
    const arg = call.arguments[0]
    const argKey = arg !== undefined ? await keyValue(s, arg) : undefined
    const isNx =
      name === "set" &&
      call.arguments.slice(2).some((param) => {
        const u = unwrapExpr(ts, param)
        return (
          (ts.isStringLiteralLike(u) && u.text.toUpperCase() === "NX") ||
          (ts.isObjectLiteralExpression(u) &&
            u.properties.some(
              (p) => ts.isPropertyAssignment(p) && ts.isIdentifier(p.name) && p.name.text.toUpperCase() === "NX" && p.initializer.kind === ts.SyntaxKind.TrueKeyword
            ))
        )
      })
    if (track === "lock" && (isNx || (name !== undefined && acquire.has(name)))) {
      if (argKey === undefined) return failed(s, "lock acquisition key is unresolved")
      if (isNx && !awaited) return failed(s, "Redis lock result is not awaited")
      const key = JSON.stringify([access === undefined ? "standalone-lock-service" : stable, argKey])
      const token = nodeKey(call)
      const acquired = isNx ? ({ kind: "literal", value: "OK" } as const) : ({ kind: "reference", key, token } as const)
      const ok = emit(s, call, "lock", key, acquired, token)
      return isNx ? [ok, { state: s, value: { kind: "literal", value: null } }, rejection(s, call)] : [ok, rejection(s, call)]
    }
    if (track === "lock" && name !== undefined && release.has(name)) {
      if (recv?.kind === "reference" && recv.token !== undefined && (name === "release" || name === "unlock")) {
        return [emit(s, call, "unlock", recv.key, empty, recv.token)]
      }
      if (argKey !== undefined && (receiver !== undefined || access === undefined))
        return [emit(s, call, "unlock", JSON.stringify([receiver ?? "standalone-lock-service", argKey]))]
      // A release on an unrelated object cannot free the acquired handle.
      if (name === "release" && receiver !== undefined) return [emit(s, call, "unlock", receiver)]
      return failed(s, "lock release key or handle is unresolved")
    }
    if (track === "transaction") {
      const sql = sqlOperationsOf(ts, call, await dialectOf(prog, call))[0]?.lowering
      const parsed = sql?.status === "statement" ? sql.statement : undefined
      const kind =
        parsed?.kind === "begin" || parsed?.kind === "commit" || parsed?.kind === "rollback"
          ? parsed.kind
          : name !== undefined && isBegin.has(name)
            ? "begin"
            : name !== undefined && isCommit.has(name)
              ? "commit"
              : name !== undefined && isRollback.has(name)
                ? "rollback"
                : undefined
      if (name === "connect" || name === "getConnection" || name === "createQueryRunner") {
        const key = nodeKey(call)
        return [emit(s, call, "checkout", key, { kind: "reference", key }), rejection(s, call)]
      }
      if (kind !== undefined) {
        if (receiver === undefined) return failed(s, "transaction receiver is unresolved")
        if (!awaited) return failed(s, `${kind} must settle before proceeding`)
        const done = emit(s, call, kind, receiver)
        return kind === "rollback" ? [done] : [done, rejection(s, call)]
      }
      if (name === "release" && receiver !== undefined) return [emit(s, call, "drop", receiver)]
      if (name !== undefined && SQL_METHOD_NAMES.has(name)) {
        if (receiver === undefined) return failed(s, "query receiver is unresolved")
        if (sql?.status === "unparsed") return failed(s, sql.reason)
        if (sql?.status === "unsupported" && sql.control) return failed(s, sql.ambiguous === true ? sql.reason : "unsupported transaction or savepoint command")
        if (sql === undefined) return failed(s, "dynamic SQL could change transaction state")
        return [emit(s, call, "query", receiver, { kind: "opaque", key: nodeKey(call) }), rejection(s, call)]
      }
    }
    if (name !== undefined && promiseJoin.has(name) && access !== undefined && access.object.getText() === "Promise")
      return failed(s, "concurrent promise settlement is unsupported for this resource")
    if (name === "log" || name === "warn" || name === "error") return [{ state: s, value: empty }]
    if (
      await someAsync(call.arguments, async (p) => {
        const argValue = await get(s, p)
        return (
          argValue.kind === "reference" &&
          (argValue.token !== undefined || s.store.ops.some((op) => op.key === argValue.key && (op.kind === "begin" || op.kind === "checkout" || op.kind === "lock")))
        )
      })
    )
      return failed(s, "an opaque call receives the resource")
    return [{ state: s, value: { kind: "opaque", key: nodeKey(call) } }, rejection(s, call)]
  }
  const evalExpr = async (raw: TsExpression, s: State, awaited: boolean): Promise<readonly Outcome[]> => {
    if (s.completion.kind !== "normal") return [{ state: s, value: empty }]
    const e = unwrapExpr(ts, raw)
    if (ts.isAwaitExpression(e)) return await evalExpr(e.expression, s, true)
    if (ts.isCallExpression(e)) return await onCall(s, e, awaited)
    if (ts.isNewExpression(e)) return [{ state: s, value: { kind: "opaque", key: nodeKey(e) } }]
    if (ts.isTaggedTemplateExpression(e) && track === "transaction") {
      const sql = sqlOperationsOf(ts, e, await dialectOf(prog, e))[0]?.lowering
      const command = sql?.status === "statement" ? sql.statement : undefined
      const tag = accessOf(prog, e.tag)
      const receiver = tag !== undefined ? await stableAccess(prog, tag.object) : undefined
      if (sql?.status === "unparsed") return failed(s, sql.reason)
      if (receiver === undefined || command === undefined) return failed(s, "tagged SQL receiver or statement is unresolved")
      const operation = command.kind === "begin" || command.kind === "commit" || command.kind === "rollback" ? command.kind : "query"
      if (!awaited) return failed(s, "tagged SQL operation is not awaited")
      const done = emit(s, e, operation, receiver)
      return operation === "rollback" ? [done] : [done, rejection(s, e)]
    }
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
      return (await evalExpr(e.operand, s, awaited)).map(({ state, value }) => ({ state, value: { kind: "boolean", expr: bnot(truth(value)) } }))
    if (ts.isBinaryExpression(e)) {
      const op = e.operatorToken.kind
      if (op === ts.SyntaxKind.EqualsToken && ts.isIdentifier(e.left))
        return await mapAsync(await evalExpr(e.right, s, awaited), async ({ state, value }) => ({
          state: state.completion.kind === "normal" ? await bind(state, e.left as import("../../lang/ts").Identifier, value) : state,
          value,
        }))
      if (op === ts.SyntaxKind.AmpersandAmpersandToken || op === ts.SyntaxKind.BarBarToken) {
        const yes = op === ts.SyntaxKind.AmpersandAmpersandToken
        return await flatMapAsync(await evalExpr(e.left, s, false), async ({ state, value }) => {
          if (state.completion.kind !== "normal") return [{ state, value }]
          const next = branch(state, value, yes)
          const short = branch(state, value, !yes)
          return [...(next !== undefined ? await evalExpr(e.right, next, awaited) : []), ...(short !== undefined ? [{ state: short, value }] : [])]
        })
      }
      const isEq = op === ts.SyntaxKind.EqualsEqualsToken || op === ts.SyntaxKind.EqualsEqualsEqualsToken
      if (isEq || op === ts.SyntaxKind.ExclamationEqualsToken || op === ts.SyntaxKind.ExclamationEqualsEqualsToken) {
        return await flatMapAsync(await evalExpr(e.left, s, false), async (l) =>
          (await evalExpr(e.right, l.state, false)).flatMap((r) => {
            if (r.state.completion.kind !== "normal") return [r]
            const condition = equal(l.value, r.value)
            return condition !== undefined
              ? [{ state: r.state, value: { kind: "boolean", expr: isEq ? condition : bnot(condition) } }]
              : failed(r.state, "resource branch comparison is unsupported")
          })
        )
      }
      if (op >= ts.SyntaxKind.FirstAssignment && op <= ts.SyntaxKind.LastAssignment) return failed(s, "resource alias may change through a property write")
    }
    const value = await get(s, e)
    if (value.kind === "reference" && (await prog.checker.getTypeAtLocation(e)).flags & ts.TypeFlags.BooleanLike)
      return [{ state: s, value: { kind: "boolean", expr: batom(value.key) } }]
    return [{ state: s, value }]
  }
  const entry: Store = { values: new Map(), guard: bconst(true), ops: [] }
  return {
    paths: (await runWorkflow(ts, { empty, eval: evalExpr, branch, bind }, fn.body, entry)).map((s) => {
      const returned = s.completion.kind === "return" && s.completion.value.kind === "reference" ? s.completion.value : undefined
      const handoff =
        returned?.token !== undefined
          ? { kind: "hand-off" as const, key: returned.key, token: returned.token, site: nodeKey(fn), line: lineOf(fn.getSourceFile(), fn), label: "return acquired handle" }
          : undefined
      return {
        guard: s.store.guard,
        ops: handoff !== undefined ? [...s.store.ops, handoff] : s.store.ops,
        ...(s.completion.kind === "unsupported" ? { reason: s.completion.reason } : {}),
      }
    }),
  }
}
