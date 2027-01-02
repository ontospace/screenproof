import { mapAsync } from "../../lang/ts/async"
import type { ExprLowerCtx } from "./lower-expr"
import {
  assert,
  assignment,
  bool,
  booleanType,
  createResultSlot,
  frameCondition,
  local,
  not,
  referenceCallExpressions,
  substituteReceiver,
  type Call,
  type CallTypes,
  type Evaluation,
} from "./reference-call-expressions"
import { functionExpressions, mapOperands, ownExpressions, renameCallBody, renameCallExpr, visitDistinctExpressions, visitStatements } from "./reference-call-ir"
import { callTypeBindings, instantiateReferenceFunction, opaqueKeyProjection } from "./reference-call-types"
import { choose, variable } from "./reference-shapes"
import { mapInvocation } from "./recursive-map-frame"
import type { IrExpr, IrFunction, IrStmt, IrType, TrustBoundaryNote } from "./types"

type Fresh = (prefix: string) => string
type ResultSlot = ReturnType<typeof createResultSlot>
type CallFrame = { readonly output: ResultSlot; readonly type: IrType; readonly callee: string; readonly returns: { count: number; integers: boolean } }
const unknown = { kind: "unknown" } as const

const oldAtCallEntry = async (expr: IrExpr): Promise<IrExpr> => (expr.kind === "old" ? await oldAtCallEntry(expr.expr) : await mapOperands(expr, oldAtCallEntry))

export const pureBody = (statements: readonly IrStmt[], fresh: Fresh, account: () => boolean): IrExpr | undefined => {
  if (!account()) return undefined
  const [first, ...rest] = statements
  if (!first) return undefined
  switch (first.kind) {
    case "return":
      return first.value
    case "varDecl": {
      if (!first.init) return undefined
      const body = pureBody(rest, fresh, account)
      return body ? { kind: "let", name: first.name, value: first.init, ...(first.type ? { bindingType: first.type } : {}), body } : undefined
    }
    case "assert": {
      const body = pureBody(rest, fresh, account)
      return body ? { kind: "let", name: fresh("spCallCheck"), value: bool(true), checks: [first.expr], body } : undefined
    }
    case "if": {
      const yes = pureBody([...first.thenBranch, ...rest], fresh, account)
      const no = pureBody([...(first.elseBranch ?? []), ...rest], fresh, account)
      return yes && no ? choose(first.cond, yes, no) : undefined
    }
    case "block":
      return pureBody([...first.stmts, ...rest], fresh, account)
    default:
      return undefined
  }
}

const mayReturn = (statement: IrStmt): boolean => {
  let found = false
  visitStatements([statement], (stmt) => {
    if (stmt.kind === "return") found = true
  })
  return found
}

class UnresolvedFrame {
  constructor(readonly reason: string) {}
}

export const expandReferenceCalls = async (
  root: IrFunction,
  ctx: ExprLowerCtx,
  target: (name: string) => IrFunction | undefined,
  expanded: (name: string) => IrFunction | undefined,
  fresh: Fresh
): Promise<{ readonly fn: IrFunction; readonly reason?: string }> => {
  // A partial frame is never a valid fallback. Discard it at the first
  // unmodeled operation, before expanding the rest of the dependency DAG.
  try {
    return await expandCompleteFrame(root, ctx, target, expanded, fresh)
  } catch (error) {
    if (error instanceof UnresolvedFrame) return { fn: root, reason: error.reason }
    throw error
  }
}

const expandCompleteFrame = async (
  root: IrFunction,
  ctx: ExprLowerCtx,
  target: (name: string) => IrFunction | undefined,
  expanded: (name: string) => IrFunction | undefined,
  fresh: Fresh
): Promise<{ readonly fn: IrFunction; readonly reason?: string }> => {
  const called = new Set<string>()
  const rootBindings = new Set(root.params.map((p) => p.name))
  visitStatements(root.body, (s) => {
    if (s.kind === "varDecl" || (s.kind === "ghost" && s.declare)) rootBindings.add(s.name)
    if (s.kind === "havoc") rootBindings.add(s.target)
  })
  for (const expr of functionExpressions(root))
    visitDistinctExpressions(expr, (e) => {
      if (e.kind === "let" || e.kind === "seqInit") rootBindings.add(e.name)
      if (e.kind === "quant") for (const binding of e.vars) rootBindings.add(binding.name)
    })
  let spent = 0
  let runtimeExpansion = false
  const fail = (message: string): void => {
    throw new UnresolvedFrame(message)
  }
  const account = (): boolean => {
    if (++spent <= 20_000) return true
    fail("The reference call expansion exceeded its statement budget.")
    return false
  }
  const model = referenceCallExpressions({
    ctx,
    fn: root,
    fresh,
    target,
    expanded,
    fail,
    frame: async (call, callee, types, active) => await runtimeCall(call, callee, types, active),
    pure: async (call, callee, types, active) => await specCall(call, callee, types, active),
    entersRuntimeFrame: () => {
      runtimeExpansion = true
    },
  })

  const accepts = (callee: IrFunction, call: Call, active: ReadonlySet<string>, self = false): boolean => {
    if (active.has(callee.dafnyName) && !self) fail(`The reference call to "${callee.name}" enters a recursive call cycle. Termination must cover cyclic JavaScript values.`)
    // Numeric obligations follow expandedCalls into the proof plan. The
    // inlined operations must be translated in the chosen numeric domain.
    if (callee.isExtern || callee.trustNotes.some((note) => !["float-semantics", "mixed-numeric", "utf16-index"].includes(note.kind)))
      fail(`The reference call to "${callee.name}" uses a body with unresolved semantics.`)
    if (callee.unresolvedCallParameters || callee.params.length !== call.args.length) {
      fail(`Cannot bind all argument types and positions for the reference call to "${callee.name}".`)
    }
    return account()
  }

  const specialize = async (callee: IrFunction, call: Call, types: CallTypes): Promise<IrFunction | undefined> => {
    if (!callee.typeParams.length) return callee
    const bindings = callTypeBindings(
      callee.typeParams,
      callee.params.map((p) => p.type),
      call.args.map((arg) => model.typeOf(arg, types)),
      ctx.typeDecls,
      call.typeArguments
    )
    if (!bindings || [...bindings.values()].some((t) => t.kind === "unknown" || (t.kind === "named" && root.typeParams.includes(t.name) && !opaqueKeyProjection(callee)))) {
      fail(`The call to "${callee.name}" does not establish a concrete reference type for every type argument.`)
      return undefined
    }
    return await instantiateReferenceFunction(callee, bindings)
  }

  const hasEffectfulCall = (expr: IrExpr): boolean => {
    let found = false
    visitDistinctExpressions(expr, (e) => {
      if (e.kind === "call" && (e.arrayEdit || expanded(e.name))) found = true
    })
    return found
  }

  const input = (call: Call, callee: IrFunction, types: CallTypes): { readonly names: Map<string, string>; readonly vars: Map<string, IrType> } => {
    const names = new Map<string, string>()
    const vars = new Map<string, IrType>()
    for (const [i, param] of callee.params.entries()) {
      const actual = model.typeFor(call.args[i]!, types)
      const type = model.resolve(param.type)
      if (type.kind === "unknown" || (model.shapeOf(actual) && !model.shapeOf(type))) {
        fail(`Cannot preserve the identity of argument ${i + 1} to "${callee.name}" through an unresolved parameter type.`)
      }
      const name = fresh("spCallArg")
      names.set(param.name, name)
      vars.set(name, param.type)
      model.remember(name, param.type)
    }
    return { names, vars }
  }

  const checkBody = (callee: IrFunction, body: readonly IrStmt[], inSpec: boolean): boolean => {
    for (const e of callee.requires)
      visitDistinctExpressions(e, (part) => {
        if (part.kind === "raw") fail(`A precondition on "${callee.name}" has code outside the typed reference model.`)
      })
    visitStatements(body, (s) => {
      if (!account()) return
      for (const e of ownExpressions(s))
        visitDistinctExpressions(e, (part) => {
          if (part.kind === "raw") fail(`The body of "${callee.name}" uses code outside the typed reference model.`)
        })
      if (inSpec && s.kind === "assign") fail(`The specification call to "${callee.name}" needs runtime writes.`)
    })
    return true
  }

  const checkCaptures = (callee: IrFunction, expr: IrExpr): IrExpr => {
    visitDistinctExpressions(expr, (part) => {
      if (part.kind === "var" && rootBindings.has(part.name)) {
        fail(`An unresolved free value in "${callee.name}" would bind to a caller local.`)
      }
    })
    return expr
  }

  const runtimeCall = async (call: Call, source: IrFunction, types: CallTypes, active: ReadonlySet<string>): Promise<Evaluation> => {
    const self = !!source.recursiveMap && root.dafnyName === source.dafnyName && active.size === 1
    if (root.recursiveMap && source.recursiveMap && !self) fail("Mutually recursive Map effects require a shared ranking proof.")
    const callee = accepts(source, call, active, self) ? await specialize(source, call, types) : undefined
    if (!callee || !checkBody(callee, callee.body, false)) return { steps: [], value: call }
    const { names, vars } = input(call, callee, types)
    const output = createResultSlot(callee.returnType, fresh)
    model.remember(output.slot, callee.returnType)
    const callTypes = new Map([...types, ...vars])
    const callees = new Set(active).add(callee.dafnyName)
    const division = callee.bigintArithmetic ? "bigint" : "number"
    const supplied: IrStmt[] = []
    for (const [i, param] of callee.params.entries()) {
      const argument = await model.runtime(call.args[i]!, types, active, param.type)
      const name = names.get(param.name)!
      supplied.push(...argument.steps, local(name, param.type, await model.coerce(argument.value, param.type, types), true))
    }
    if (callee.recursiveMap && output.slot) {
      runtimeExpansion = true
      const invocation = mapInvocation(callee, names, fresh, model.shapeOf, supplied, output.slot, self)
      if (invocation) return invocation
      throw new UnresolvedFrame("The recursive method has no identity for its mutable input.")
    }
    const requires = await mapAsync(callee.requires, async (req) =>
      assert(await model.spec(checkCaptures(callee, await renameCallExpr(await oldAtCallEntry(req), names, fresh, division)), callTypes, callees))
    )
    const oldParams = new Set<string>()
    visitStatements(callee.body, (s) => {
      for (const expr of ownExpressions(s))
        visitDistinctExpressions(expr, (part) => {
          if (part.kind !== "old") return
          visitDistinctExpressions(part.expr, (entry) => {
            if (entry.kind === "var" && names.has(entry.name)) oldParams.add(entry.name)
          })
        })
    })
    const oldNames = new Map<string, string>()
    const snapshots: IrStmt[] = []
    for (const param of callee.params) {
      if (!oldParams.has(param.name)) continue
      const name = fresh("spCallOld")
      oldNames.set(param.name, name)
      callTypes.set(name, param.type)
      snapshots.push({ kind: "varDecl", name, type: param.type, init: variable(names.get(param.name)!), mutable: false, frozenReference: true })
    }
    const body = await renameCallBody(callee.body, names, fresh, division, oldNames)
    visitStatements(body, (statement) => {
      for (const expr of ownExpressions(statement)) checkCaptures(callee, expr)
    })
    const frame: CallFrame = { output, type: callee.returnType, callee: callee.name, returns: { count: 0, integers: true } }
    const executed = await statements(body, callTypes, callees, frame)
    if (output.slot && callee.returnType.kind === "prim" && callee.returnType.name === "int" && frame.returns.count && frame.returns.integers) {
      model.remember(output.slot, { ...callee.returnType, mathematical: true })
    }
    called.add(callee.dafnyName)
    runtimeExpansion = true
    const code = [...requires, ...snapshots, ...executed]
    const boundary: IrStmt[] =
      output.slot && active.size === 1 && callee.ensuresText?.length
        ? [{ kind: "block", stmts: code, frame: { callee: callee.dafnyName, args: callee.params.map((p) => names.get(p.name)!), slot: output.slot, ready: output.ready } }]
        : code
    return {
      steps: [
        ...output.steps,
        { kind: "block", stmts: [...supplied, ...boundary] },
        ...(output.slot ? [{ kind: "assert" as const, expr: variable(output.ready), frameDepth: active.size }] : []),
      ],
      value: output.value,
    }
  }

  const specCall = async (call: Call, source: IrFunction, types: CallTypes, active: ReadonlySet<string>): Promise<IrExpr> => {
    const callee = accepts(source, call, active) ? await specialize(source, call, types) : undefined
    if (!callee || !checkBody(callee, callee.body, true)) return call
    const { names, vars } = input(call, callee, types)
    const division = callee.bigintArithmetic ? "bigint" : "number"
    const body = callee.bodyExpr
      ? await renameCallExpr(callee.bodyExpr, names, fresh, division)
      : pureBody(await renameCallBody(callee.body, names, fresh, division), fresh, account)
    if (!body) {
      fail(`Cannot evaluate the specification call to "${callee.name}" as a pure expression.`)
      return call
    }
    const callTypes = new Map([...types, ...vars])
    const callees = new Set(active).add(callee.dafnyName)
    const requires = await mapAsync(
      callee.requires,
      async (req) => await model.spec(checkCaptures(callee, await renameCallExpr(await oldAtCallEntry(req), names, fresh, division)), callTypes, callees)
    )
    let result = await model.coerce(await model.spec(checkCaptures(callee, await oldAtCallEntry(body)), callTypes, callees), callee.returnType, callTypes)
    if (requires.length) result = { kind: "let", name: fresh("spCallCheck"), value: bool(true), checks: requires, body: result }
    for (let i = callee.params.length - 1; i >= 0; i--) {
      const param = callee.params[i]!
      result = { kind: "let", name: names.get(param.name)!, bindingType: param.type, value: await model.coerce(call.args[i]!, param.type, types), body: result }
    }
    called.add(callee.dafnyName)
    return result
  }

  const mutation = async (s: Extract<IrStmt, { kind: "assign" }>, types: CallTypes, active: ReadonlySet<string>): Promise<readonly IrStmt[]> => {
    const receiver = s.referenceTarget ?? variable(s.target)
    const evaluated = await model.runtime(receiver, types, active)
    const steps = [...evaluated.steps]
    const saved = await model.freeze(evaluated.value, model.typeOf(receiver, types), steps, types)
    const value = await substituteReceiver(s.value, receiver, saved)
    // A field assignment reads the original receiver before evaluating its
    // right-hand side, but its other fields retain any writes made by that
    // expression. The saved receiver becomes the base for that final update.
    if (s.mutatesReference === "record-field" && value.kind === "recordUpdate") {
      const receiverType = model.shapeOf(model.typeOf(receiver, types))
      const fields = receiverType?.form.kind === "record" ? receiverType.form.fields : undefined
      const written = await model.ordered(
        value.updates.map((u) => u.value),
        types,
        active,
        value.updates.map((u) => fields?.get(u.name))
      )
      const updates = value.updates.map((u, i) => ({ ...u, value: written.values[i]! }))
      return [...steps, ...written.steps, { ...s, value: { ...value, base: saved, updates }, referenceTarget: saved }]
    }
    const type = model.resolve(model.typeOf(receiver, types))
    const expected = s.index ? (type.kind === "seq" ? [undefined, type.elem] : type.kind === "map" ? [type.key, type.value] : []) : []
    const operands = await model.ordered(s.index ? [s.index, value] : [value], types, active, expected)
    return [...steps, ...operands.steps, { ...s, ...(s.index ? { index: operands.values[0]! } : {}), value: operands.values.at(-1)!, referenceTarget: saved }]
  }

  const statements = async (list: readonly IrStmt[], initialTypes: CallTypes, active: ReadonlySet<string>, frame?: CallFrame): Promise<readonly IrStmt[]> => {
    const types = new Map(initialTypes)
    const from = async (e: IrExpr, expected?: IrType) => await model.runtime(e, types, active, expected)
    const spec = async (e: IrExpr) => await model.spec(e, types, active)
    const part = async (stmts: readonly IrStmt[]) => await statements(stmts, types, active, frame)
    const output: IrStmt[] = []
    for (const [index, s] of list.entries()) {
      if (!account()) return output
      switch (s.kind) {
        case "varDecl": {
          const value = s.init && (await from(s.init, s.type))
          const type = s.type ?? (s.init ? model.typeOf(s.init, types) : unknown)
          if (value) output.push(...value.steps)
          output.push({ ...s, ...(value ? { init: value.value } : {}) })
          const exact = !s.mutable && value && type.kind === "prim" && type.name === "int" && model.exactInteger(value.value, types)
          types.set(s.name, exact ? { ...type, mathematical: true } : type)
          break
        }
        case "assign": {
          if (s.mutatesReference && ownExpressions(s).some(hasEffectfulCall)) {
            output.push(...(await mutation(s, types, active)))
            break
          }
          const value = await from(s.value, types.get(s.target))
          const index = s.index && (await from(s.index))
          if (index && (index.steps.length || value.steps.length)) fail("Cannot order an effectful call within this indexed write.")
          output.push(...value.steps, { ...s, value: value.value, ...(index ? { index: index.value } : {}) })
          break
        }
        case "return": {
          const type = frame?.type ?? root.returnType
          const value = s.value && (await from(s.value, type))
          if (value) output.push(...value.steps)
          if (!frame) {
            output.push(value ? { ...s, value: value.value } : s)
            break
          }
          if (frame.output.slot) {
            frame.returns.count++
            frame.returns.integers &&= value !== undefined && model.exactInteger(value.value, types)
            if (value) output.push(assignment(frame.output.slot, await model.coerce(value.value, type, types)))
            else if (model.resolve(type).kind === "option") output.push(assignment(frame.output.slot, { kind: "null" }))
            else fail(`A return in "${frame.callee}" has no value for its declared result.`)
          } else if (value && value.value.kind !== "null") {
            output.push({ kind: "expr", expr: value.value })
          }
          output.push(assignment(frame.output.ready, bool(true)))
          return output
        }
        case "if": {
          const condition = await from(s.cond, booleanType)
          output.push(...condition.steps, { ...s, cond: condition.value, thenBranch: await part(s.thenBranch), ...(s.elseBranch ? { elseBranch: await part(s.elseBranch) } : {}) })
          break
        }
        case "while": {
          const condition = await from(s.cond, booleanType)
          const body = await part(s.body)
          const step = s.step && (await part(s.step))
          const canReturn = frame && mayReturn(s)
          const ready = canReturn ? frame.output.ready : undefined
          const cond = condition.steps.length ? bool(true) : condition.value
          output.push({
            ...s,
            cond: ready ? frameCondition(ready, cond) : cond,
            ...(ready ? { frameReady: ready } : {}),
            invariants: [...(ready ? [not(variable(ready))] : []), ...(await mapAsync(s.invariants, spec))],
            decreases: await mapAsync(s.decreases, spec),
            body: [
              ...(condition.steps.length ? [...condition.steps, { kind: "if" as const, cond: not(condition.value), thenBranch: [{ kind: "break" as const }] }] : []),
              ...body,
              ...(ready ? [{ kind: "if" as const, cond: variable(ready), thenBranch: [{ kind: "break" as const }] }] : []),
            ],
            ...(step ? { step } : {}),
          })
          break
        }
        case "block":
          output.push({ ...s, stmts: await part(s.stmts) })
          break
        case "expr": {
          const e = await from(s.expr)
          output.push(...e.steps)
          if (e.steps.length === 0 || (e.value.kind !== "var" && e.value.kind !== "null")) output.push({ ...s, expr: e.value })
          break
        }
        case "assert":
          output.push({ ...s, expr: await spec(s.expr) })
          break
        case "ghost":
          output.push({ ...s, expr: await spec(s.expr) })
          if (s.declare) types.set(s.name, model.typeOf(s.expr, types))
          break
        case "havoc":
          output.push(s)
          types.set(s.target, s.type ?? unknown)
          break
        case "break":
        case "continue":
          output.push(s)
          break
      }
      if (frame && mayReturn(s) && index + 1 < list.length) {
        output.push({ kind: "if", cond: not(variable(frame.output.ready)), thenBranch: await part(list.slice(index + 1)) })
        break
      }
    }
    return output
  }

  const types = new Map(root.params.map((param) => [param.name, param.type]))
  const active = new Set<string>([root.dafnyName])
  const lowerSpec = async (e: IrExpr) => await model.spec(e, types, active)
  const body = await statements(root.body, types, active)
  const requires = await mapAsync(root.requires, lowerSpec)
  const ensures = await mapAsync(root.ensures, lowerSpec)
  const decreases = await mapAsync(root.decreases, lowerSpec)
  const bodyExpr = root.bodyExpr && !runtimeExpansion ? await lowerSpec(root.bodyExpr) : undefined
  if (!called.size && !runtimeExpansion) return { fn: root }
  const { bodyExpr: _unexpanded, ...base } = root
  const fn: IrFunction = {
    ...base,
    body,
    ...(bodyExpr ? { bodyExpr } : {}),
    isMethod: root.isMethod || runtimeExpansion,
    requires,
    ensures,
    decreases,
    expandedCalls: [...called],
  }
  let unresolvedTruthiness = false
  for (const expr of functionExpressions(fn))
    visitDistinctExpressions(expr, (part) => {
      if (part.kind === "call" && part.numberTruthiness) unresolvedTruthiness = true
    })
  const trust = fn.trustNotes.filter((note) => note.check !== "number-truthiness")
  if (unresolvedTruthiness) {
    const note: TrustBoundaryNote = fn.trustNotes.find((entry) => entry.check === "number-truthiness") ?? {
      name: fn.name,
      line: fn.line,
      filePath: fn.filePath,
      kind: "float-semantics",
      check: "number-truthiness",
      reason: "JavaScript Number truthiness in the call frame needs an exact Float64 value or a certified exact integer.",
    }
    trust.push(note)
  }
  return { fn: { ...fn, trustNotes: trust, isPure: trust.length === 0 } }
}
