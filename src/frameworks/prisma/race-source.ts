// Lower each Prisma create site to paths with actual branch conditions,
// read predicates, arguments and completion. Run the same CFG with a success
// or P2002 at the selected operation. No syntactic catch “handled” bit enters
// the decision procedure.
import { flatMapAsync, mapAsync, someAsync } from "../../lang/ts/async"
import { unwrapExpr, type TsExpression, type TsNode } from "../../verify/ast-utils"
import { accessOf, nodeKey, stableAccess } from "../db/source-identity"
import { runWorkflow, type FlowEvaluation, type FlowState, type WorkflowModel } from "../db/workflow-flow"
import { enclosingTxInfo, isFn, parsePrismaCall, walkLocal, type ExtractCtx, type PrismaCall } from "./extract-helpers"
import { createValues, lookupPredicate, predicateFields, prismaKey, prismaObject, uniqueFieldsOf, UnmodeledPrisma } from "./race-keys"
import { batom, bconst, beq, bgroup, bnot, type KeyObject, type KeyPredicate, type RaceBool, type RaceKey, type RaceLookup, type RacePath, type RacePlan } from "./race-terms"
import { lookupPrismaModel, type PrismaModelSchema } from "./schema"

type Value =
  | { readonly kind: "scalar"; readonly key: RaceKey }
  | { readonly kind: "bool"; readonly expr: RaceBool }
  | { readonly kind: "record"; readonly lookup: string }
  | { readonly kind: "error"; readonly code?: string }
  | { readonly kind: "other" }
  | { readonly kind: "unhandled" }
  | { readonly kind: "operation"; readonly call: PrismaCall }

interface Store {
  readonly env: ReadonlyMap<string, Value>
  readonly test: RaceBool
  readonly reads: readonly RaceLookup[]
  readonly create?: KeyObject
  readonly where?: KeyPredicate
  readonly attempt: boolean
}
type State = FlowState<Value, Store>
type Result = FlowEvaluation<Value, Store>
const UNDEFINED = { kind: "scalar", key: { kind: "undefined" } } as const
const OTHER = { kind: "other" } as const
const RETRY_METHOD = new Set(["findUnique", "findFirst", "findUniqueOrThrow", "findFirstOrThrow"])
const nativeUpsertProvider = new Set(["postgresql", "cockroachdb", "sqlite"])

const receiverOf = async (ctx: ExtractCtx, call: PrismaCall): Promise<string | undefined> => (ctx.prog !== undefined ? await stableAccess(ctx.prog, call.receiver) : undefined)

const unsupported = (state: State, reason: string): Result[] => [{ state: { ...state, completion: { kind: "unsupported", reason } }, value: OTHER }]

const constValue = (value: string | boolean | number | null): Value => ({ kind: "scalar", key: { kind: "literal", value } })

const lookupIndicator = (lookup: string): RaceBool => batom(`read:${lookup}`)

const trueValue = (value: Value): RaceBool | undefined => {
  if (value.kind === "bool") return value.expr
  if (value.kind === "record") return lookupIndicator(value.lookup)
  if (value.kind === "error") return bconst(true)
  if (value.kind !== "scalar") return undefined
  const term = value.key
  if (term.kind === "undefined") return bconst(false)
  if (term.kind === "literal") return bconst(Boolean(term.value))
  return batom(`truth:${term.key}`)
}

const isNull = (v: Value): boolean => v.kind === "scalar" && v.key.kind === "literal" && v.key.value === null
const isUndefined = (v: Value): boolean => v.kind === "scalar" && v.key.kind === "undefined"
const equality = (l: Value, r: Value, strict: boolean): RaceBool | undefined => {
  if (l.kind === "record" && (isNull(r) || (!strict && isUndefined(r)))) return bnot(lookupIndicator(l.lookup))
  if (r.kind === "record" && (isNull(l) || (!strict && isUndefined(l)))) return bnot(lookupIndicator(r.lookup))
  if ((l.kind === "record" && isUndefined(r)) || (r.kind === "record" && isUndefined(l))) return bconst(false)
  if (l.kind === "bool" || r.kind === "bool") {
    const a = l.kind === "bool" ? l.expr : l.kind === "scalar" && l.key.kind === "literal" && typeof l.key.value === "boolean" ? bconst(l.key.value) : undefined
    const b = r.kind === "bool" ? r.expr : r.kind === "scalar" && r.key.kind === "literal" && typeof r.key.value === "boolean" ? bconst(r.key.value) : undefined
    return a !== undefined && b !== undefined ? bgroup("or", [bgroup("and", [a, b]), bgroup("and", [bnot(a), bnot(b)])]) : undefined
  }
  if (l.kind === "scalar" && r.kind === "scalar") {
    if (!strict && (isNull(l) || isUndefined(l)) && (isNull(r) || isUndefined(r))) return bconst(true)
    if (strict || isNull(l) || isUndefined(l) || isNull(r) || isUndefined(r)) return beq(l.key, r.key)
  }
  return undefined
}

const relevantKeys = async (
  ctx: ExtractCtx,
  body: TsNode,
  model: PrismaModelSchema | undefined,
  delegate: string
): Promise<{
  readonly unique: readonly (readonly string[])[]
  readonly fields: ReadonlySet<string>
}> => {
  const fields = new Set<string>()
  const unique = new Map<string, readonly string[]>()
  const insert = (key: readonly string[]): void => {
    const sorted = [...new Set(key)].sort()
    unique.set(JSON.stringify(sorted), sorted)
    sorted.forEach((f) => fields.add(f))
  }
  if (model !== undefined) {
    model.uniqueFields.forEach((name) => insert([name]))
    model.compositeUniques.forEach((item) => insert(item.fields))
  }
  const prog = ctx.prog!
  await walkLocal(ctx.ts, body, async (node) => {
    const parsed = await parsePrismaCall(ctx, node)
    if (parsed?.model !== delegate || (!RETRY_METHOD.has(parsed.method) && parsed.method !== "upsert")) return
    try {
      const arg = (await prismaObject(prog, parsed.node.arguments[0])).get("where")
      const pred = await lookupPredicate(prog, arg, async (value) => await prismaKey(prog, value), model)
      predicateFields(pred).forEach((f) => fields.add(f))
      if (model === undefined && parsed.method !== "findFirst" && parsed.method !== "findFirstOrThrow") {
        const names = uniqueFieldsOf(pred)
        if (names !== undefined) insert(names)
      }
    } catch (error) {
      if (!(error instanceof UnmodeledPrisma)) throw error
    }
  })
  return { unique: [...unique.values()], fields }
}

const asPrismaErrorClass = async (ctx: ExtractCtx, expr: TsExpression): Promise<boolean> => {
  const u = unwrapExpr(ctx.ts, expr)
  const name = ctx.ts.isIdentifier(u) ? u : ctx.ts.isPropertyAccessExpression(u) ? u.name : undefined
  if (name?.text !== "PrismaClientKnownRequestError") return false
  const declaration = (await ctx.prog?.symbolOf(name))?.declarations?.[0]
  if (declaration !== undefined) {
    for (let cur: TsNode | undefined = declaration; cur !== undefined; cur = cur.parent) {
      if (ctx.ts.isImportDeclaration(cur)) {
        return ctx.ts.isStringLiteralLike(cur.moduleSpecifier) && cur.moduleSpecifier.text.startsWith("@prisma/client")
      }
      if (ctx.ts.isModuleDeclaration(cur) && ctx.ts.isIdentifier(cur.name) && cur.name.text === "Prisma") return true
    }
  }
  return (
    ctx.ts.isPropertyAccessExpression(u) &&
    ctx.ts.isIdentifier(u.expression) &&
    u.expression.text === "Prisma" &&
    (await ctx.prog?.symbolOf(u.expression))?.declarations?.some((d) => ctx.ts.isImportSpecifier(d)) === true
  )
}

const modelOf = async (
  ctx: ExtractCtx,
  candidate: PrismaCall,
  model: PrismaModelSchema | undefined,
  fields: ReadonlySet<string>,
  conflict: boolean
): Promise<WorkflowModel<Value, Store>> => {
  const { ts } = ctx
  const prog = ctx.prog!
  const tx = await enclosingTxInfo(ctx, candidate.node)
  const client = await receiverOf(ctx, candidate)
  const inTransaction = client !== undefined && client === tx.callbackKey
  const envKey = async (name: import("../../lang/ts").Identifier): Promise<string | undefined> => {
    if (ts.isShorthandPropertyAssignment(name.parent) && name.parent.name === name) {
      const decl = (await prog.checker.getShorthandAssignmentValueSymbol(name.parent))?.valueDeclaration
      return decl !== undefined && "name" in decl && decl.name !== undefined ? await prog.symbolId(decl.name as TsNode) : undefined
    }
    return await prog.symbolId(name)
  }
  const valueOf = async (state: State, node: TsExpression): Promise<Value> => {
    const u = unwrapExpr(ts, node)
    const key = ts.isIdentifier(u) ? await envKey(u) : undefined
    const previous = key !== undefined ? state.store.env.get(key) : undefined
    if (previous !== undefined) return previous
    const access = accessOf(prog, u)
    if (access !== undefined || ts.isPropertyAccessExpression(u)) {
      const root = access?.object ?? (u as import("../../lang/ts").PropertyAccessExpression).expression
      const field = access?.key ?? (u as import("../../lang/ts").PropertyAccessExpression).name.text
      const id = ts.isIdentifier(root) ? await envKey(root) : undefined
      const held = id !== undefined ? state.store.env.get(id) : undefined
      if (held?.kind === "error" && field === "code") return held.code !== undefined ? constValue(held.code) : UNDEFINED
    }
    const known = await prog.isKnownConstantBool(u)
    if (known !== undefined) return constValue(known)
    return { kind: "scalar", key: await prismaKey(prog, u) }
  }
  const readKey = async (state: State, node: TsExpression): Promise<RaceKey> => {
    const value = await valueOf(state, node)
    if (value.kind !== "scalar") throw new UnmodeledPrisma(`Prisma key has unknown scalar value: ${node.getText()}`)
    return value.key
  }
  const branch = (state: State, value: Value, truthy: boolean): State | undefined => {
    const condition = trueValue(value)
    if (condition === undefined) return unsupported(state, "branch depends on an unsupported value")[0]!.state
    const test = bgroup("and", [state.store.test, truthy ? condition : bnot(condition)])
    return test.kind === "constant" && !test.value ? undefined : { ...state, store: { ...state.store, test } }
  }
  const bind = async (state: State, name: import("../../lang/ts").BindingName, value: Value): Promise<State> => {
    if (ts.isObjectBindingPattern(name) && value.kind === "error") {
      let next = state
      for (const element of name.elements) {
        const field = element.propertyName ?? element.name!
        if (element.dotDotDotToken !== undefined || element.initializer !== undefined || !ts.isIdentifier(field)) return unsupported(state, "dynamic catch destructuring")[0]!.state
        next = await bind(next, element.name!, field.text === "code" && value.code !== undefined ? constValue(value.code) : UNDEFINED)
      }
      return next
    }
    if (!ts.isIdentifier(name)) return unsupported(state, "unmodeled binding pattern")[0]!.state
    const key = await envKey(name)
    if (key === undefined) return unsupported(state, "unresolved binding")[0]!.state
    return { ...state, store: { ...state.store, env: new Map([...state.store.env, [key, value]]) } }
  }
  const returnedDirectly = (node: TsNode): boolean => {
    let cur = node.parent
    while (cur !== undefined && (ts.isParenthesizedExpression(cur) || ts.isAsExpression(cur) || ts.isNonNullExpression(cur))) cur = cur.parent
    return cur !== undefined && (ts.isReturnStatement(cur) || ts.isArrowFunction(cur))
  }
  const invoke = async (call: PrismaCall, state: State, awaited: boolean): Promise<readonly Result[]> => {
    const tail = returnedDirectly(call.node)
    if (!awaited && !tail) return [{ state, value: { kind: "operation", call } }]
    const args = await prismaObject(prog, call.node.arguments[0])
    if (call.node === candidate.node) {
      const create = await createValues(prog, args.get(call.method === "upsert" ? "create" : "data"), async (n) => await readKey(state, n), fields)
      const where = call.method === "upsert" ? await lookupPredicate(prog, args.get("where"), async (n) => await readKey(state, n), model) : undefined
      const next = { ...state, store: { ...state.store, create, where, attempt: true } }
      if (!conflict) return [{ state: next, value: OTHER }]
      if (!awaited) return [{ state: next, value: { kind: "unhandled" } }]
      return [{ state: { ...next, completion: { kind: "throw", value: { kind: "error", code: "P2002" } } }, value: OTHER }]
    }
    if (call.model !== candidate.model) return [{ state, value: OTHER }]
    if (!RETRY_METHOD.has(call.method)) return unsupported(state, `additional Prisma mutation ${call.method} on the same model`)
    const recv = await receiverOf(ctx, call)
    const sameDb = client !== undefined && (recv === client || (inTransaction && tx.callerKey !== undefined && recv === tx.callerKey))
    if (!sameDb) return unsupported(state, "read receiver does not resolve to the create database")
    const id = nodeKey(call.node)
    const where = await lookupPredicate(prog, args.get("where"), async (n) => await readKey(state, n), model)
    const phase = !state.store.attempt ? "before" : conflict ? "recovery" : "success"
    const read: RaceLookup = { id, model: call.model, where, phase, inTransaction: recv !== undefined && recv === tx.callbackKey }
    const next = { ...state, store: { ...state.store, reads: [...state.store.reads, read] } }
    const value = { kind: "record", lookup: id } as const
    if (!call.method.endsWith("OrThrow")) return [{ state: next, value }]
    const found = branch(next, value, true)
    const missing = branch(next, value, false)
    return [
      ...(found !== undefined ? [{ state: found, value }] : []),
      ...(missing !== undefined ? [{ state: { ...missing, completion: { kind: "throw" as const, value: { kind: "error" as const, code: "P2025" } } }, value: OTHER }] : []),
    ]
  }
  const evalExpr = async (raw: TsExpression, state: State, awaited: boolean): Promise<readonly Result[]> => {
    if (state.completion.kind !== "normal") return [{ state, value: OTHER }]
    try {
      const node = unwrapExpr(ts, raw)
      if (ts.isAwaitExpression(node)) {
        if (ts.isIdentifier(unwrapExpr(ts, node.expression))) {
          const value = await valueOf(state, node.expression)
          return value.kind === "operation" ? await invoke(value.call, state, true) : [{ state, value }]
        }
        return await evalExpr(node.expression, state, true)
      }
      const call = await parsePrismaCall(ctx, node)
      if (call !== undefined) return await invoke(call, state, awaited)
      if (ts.isPrefixUnaryExpression(node) && node.operator === ts.SyntaxKind.ExclamationToken) {
        return (await evalExpr(node.operand, state, awaited)).map(({ state: s, value }) => {
          const expression = trueValue(value)
          return expression !== undefined ? { state: s, value: { kind: "bool", expr: bnot(expression) } } : unsupported(s, "unmodeled negation")[0]!
        })
      }
      if (ts.isConditionalExpression(node))
        return await flatMapAsync(
          await evalExpr(node.condition, state, false),
          async ({ state: next, value }) =>
            await flatMapAsync([true, false], async (truthy) => {
              const point = branch(next, value, truthy)
              return point !== undefined ? await evalExpr(truthy ? node.whenTrue : node.whenFalse, point, awaited) : []
            })
        )
      if (ts.isBinaryExpression(node)) {
        const op = node.operatorToken.kind
        if (op === ts.SyntaxKind.EqualsToken && ts.isIdentifier(node.left))
          return await mapAsync(await evalExpr(node.right, state, awaited), async ({ state: next, value }) => ({
            state: next.completion.kind === "normal" ? await bind(next, node.left as import("../../lang/ts").Identifier, value) : next,
            value,
          }))
        if (op === ts.SyntaxKind.AmpersandAmpersandToken || op === ts.SyntaxKind.BarBarToken) {
          const evaluateRight = op === ts.SyntaxKind.AmpersandAmpersandToken
          return await flatMapAsync(await evalExpr(node.left, state, false), async ({ state: next, value }) => {
            if (next.completion.kind !== "normal") return [{ state: next, value }]
            const right = branch(next, value, evaluateRight)
            const short = branch(next, value, !evaluateRight)
            return [...(right !== undefined ? await evalExpr(node.right, right, awaited) : []), ...(short !== undefined ? [{ state: short, value }] : [])]
          })
        }
        if (op === ts.SyntaxKind.InstanceOfKeyword) {
          const lhs = await valueOf(state, node.left)
          return lhs.kind === "error" && (await asPrismaErrorClass(ctx, node.right))
            ? [{ state, value: constValue(lhs.code !== undefined) }]
            : unsupported(state, "unresolved instanceof condition")
        }
        const strict = op === ts.SyntaxKind.EqualsEqualsEqualsToken || op === ts.SyntaxKind.ExclamationEqualsEqualsToken
        const equal = op === ts.SyntaxKind.EqualsEqualsEqualsToken || op === ts.SyntaxKind.EqualsEqualsToken
        if (strict || equal || op === ts.SyntaxKind.ExclamationEqualsToken) {
          const expr = equality(await valueOf(state, node.left), await valueOf(state, node.right), strict)
          return expr !== undefined ? [{ state, value: { kind: "bool", expr: equal ? expr : bnot(expr) } }] : unsupported(state, "unmodeled equality")
        }
      }
      if (ts.isNewExpression(node)) return [{ state, value: { kind: "error" } }]
      if (
        ts.isCallExpression(node) &&
        ts.isPropertyAccessExpression(node.expression) &&
        ts.isIdentifier(node.expression.expression) &&
        node.expression.expression.text === "console" &&
        ["log", "warn", "error"].includes(node.expression.name.text)
      )
        return [{ state, value: UNDEFINED }]
      return [{ state, value: await valueOf(state, node) }]
    } catch (error) {
      if (error instanceof UnmodeledPrisma) return unsupported(state, error.message)
      throw error
    }
  }
  return { empty: UNDEFINED, eval: evalExpr, branch, bind }
}

const racePath = (state: State): RacePath => {
  const done = state.completion
  const value = done.kind === "return" ? done.value : undefined
  return {
    test: state.store.test,
    attempt: state.store.attempt,
    outcome: done.kind === "throw" ? "threw" : value?.kind === "unhandled" ? "unhandled" : value !== undefined ? "returned" : "missing",
    ...(value?.kind === "record" ? { returnedLookup: value.lookup } : {}),
    reads: state.store.reads,
    ...(state.store.create !== undefined ? { create: state.store.create } : {}),
    ...(state.store.where !== undefined ? { where: state.store.where } : {}),
    ...(done.kind === "unsupported" ? { unmodeled: done.reason } : {}),
  }
}

export const extractRacePlan = async (ctx: ExtractCtx, candidate: PrismaCall): Promise<RacePlan | undefined> => {
  if (ctx.prog === undefined) return undefined
  let fn: TsNode | undefined = candidate.node
  while (fn !== undefined && !isFn(ctx.ts, fn)) fn = fn.parent
  if (fn === undefined || !isFn(ctx.ts, fn) || fn.body === undefined) return undefined
  const schema = lookupPrismaModel(ctx.schema, candidate.model)
  const tx = await enclosingTxInfo(ctx, candidate.node)
  const receiver = await receiverOf(ctx, candidate)
  const txClient = tx.callbackKey !== undefined && receiver === tx.callbackKey
  const { unique, fields } = await relevantKeys(ctx, fn.body, schema, candidate.model)
  const initial: Store = { env: new Map(), test: bconst(true), reads: [], attempt: false }
  const success = (await runWorkflow(ctx.ts, await modelOf(ctx, candidate, schema, fields, false), fn.body, initial)).map(racePath)
  const conflict = (await runWorkflow(ctx.ts, await modelOf(ctx, candidate, schema, fields, true), fn.body, initial)).map(racePath)
  let nativeKey: string | undefined
  if (candidate.method === "upsert" && schema !== undefined && nativeUpsertProvider.has(ctx.schema?.provider ?? "")) {
    try {
      const args = await prismaObject(ctx.prog, candidate.node.arguments[0])
      const where = await prismaObject(ctx.prog, args.get("where"))
      const uniqueField = [...where.keys()].find((f) => schema.uniqueFields.includes(f))
      const nested = await someAsync(["select", "include", "create", "update"], async (k) =>
        [...(await prismaObject(ctx.prog!, args.get(k))).values()].some((v) => ctx.ts.isObjectLiteralExpression(v))
      )
      if (where.size === 1 && uniqueField !== undefined && !nested && (await prismaObject(ctx.prog, args.get("update"))).size > 0) nativeKey = uniqueField
    } catch (error) {
      if (!(error instanceof UnmodeledPrisma)) throw error
    }
  }
  return {
    operation: candidate.method === "upsert" ? "upsert" : "create",
    ...(nativeKey !== undefined ? { databaseUpsertKey: nativeKey } : {}),
    success,
    conflict,
    uniqueKeys: unique,
    generatedUniqueFields: schema?.generatedUniqueFields ?? [],
    assumedUniqueKeys: schema === undefined,
    transactional: txClient,
    serializable: txClient && tx.txIsolation === "Serializable",
    abortsOnUniqueError: txClient && (ctx.schema?.provider ?? "postgresql") === "postgresql",
    knownConflictShape: true,
    inputConstraints: [],
  }
}
