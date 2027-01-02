import { mapAsync } from "../../lang/ts/async"
import { childrenOf } from "./ir-children"
import type { ExprLowerCtx } from "./lower-expr"
import { instDecl } from "./lower-type-shapes"
import { projectCallArgument } from "./module-call"
import { lowerArrayEditFrame } from "./reference-array-edit-frame"
import { mapOperands, renameCallExpr } from "./reference-call-ir"
import { referenceExpressions } from "./reference-expressions"
import { binary, intType, variable } from "./reference-shapes"
import type { IrExpr, IrFunction, IrStmt, IrType } from "./types"

export type Call = Extract<IrExpr, { kind: "call" }>
export type CallTypes = ReadonlyMap<string, IrType>
export type Evaluation = { readonly steps: readonly IrStmt[]; readonly value: IrExpr }
type Fresh = (prefix: string) => string
export const booleanType = { kind: "prim", name: "bool" } as const
const unknown = { kind: "unknown" } as const
export const bool = (value: boolean): IrExpr => ({ kind: "bool", value })
export const not = (expr: IrExpr): IrExpr => ({ kind: "unop", op: "!", expr })
export const assignment = (target: string, value: IrExpr): IrStmt => ({ kind: "assign", target, value })
export const local = (name: string, type: IrType, init: IrExpr, mutable = false): IrStmt => ({ kind: "varDecl", name, type, init, mutable })
export const assert = (expr: IrExpr): IrStmt => ({ kind: "assert", expr })
export const unit = (type: IrType): boolean => type.kind === "prim" && type.name === "unit"

export const createResultSlot = (type: IrType, fresh: Fresh) => {
  const ready = fresh("spCallReady")
  const slot = unit(type) ? undefined : fresh("spCallResult")
  const steps: IrStmt[] = [local(ready, booleanType, bool(false), true)]
  if (slot) steps.push({ kind: "varDecl", name: slot, type, mutable: true, ready })
  return { ready, slot, steps, value: slot ? variable(slot) : { kind: "null" as const } }
}

interface Hooks {
  readonly ctx: ExprLowerCtx
  readonly fn: IrFunction
  readonly fresh: Fresh
  readonly fail: (reason: string) => void
  readonly target: (name: string) => IrFunction | undefined
  readonly expanded: (name: string) => IrFunction | undefined
  readonly frame: (expr: Call, callee: IrFunction, types: CallTypes, active: ReadonlySet<string>) => Promise<Evaluation>
  readonly pure: (expr: Call, callee: IrFunction, types: CallTypes, active: ReadonlySet<string>) => Promise<IrExpr>
  readonly entersRuntimeFrame: () => void
}

export const referenceCallExpressions = ({ ctx, fn, fresh, fail, target, expanded, frame, pure, entersRuntimeFrame }: Hooks) => {
  // Reuse the same payload type selection as identity and mutation lowering.
  const ex = referenceExpressions({
    ctx,
    ...(fn.primitiveTypeParams ? { primitiveTypeParams: fn.primitiveTypeParams } : {}),
    returnType: fn.returnType,
    resultName: "",
    entry: () => ({ refs: new Map(), types: new Map(fn.params.map((p) => [p.name, p.type])) }),
    fresh: () => fresh("spCallType"),
    allocation: () => undefined,
    fail,
    observe: () => {},
    observeResult: () => {},
    readExternal: () => {},
    entryPristine: () => false,
  })
  const generatedTypes = new Map<string, IrType>()
  const remember = (name: string | undefined, type: IrType): void => {
    if (name) generatedTypes.set(name, type)
  }
  // Name lookup is synchronous. Avoid copying every temporary in the frame for
  // each operand. Lexical bindings take precedence over generated temporaries.
  const views = new WeakMap<CallTypes, CallTypes>()
  const withGenerated = (types: CallTypes): CallTypes => {
    if (generatedTypes.size === 0) return types
    const cached = views.get(types)
    if (cached) return cached
    const snapshot = () => new Map([...generatedTypes, ...types])
    const view: CallTypes = {
      get: (key) => types.get(key) ?? generatedTypes.get(key),
      has: (key) => types.has(key) || generatedTypes.has(key),
      get size() {
        return snapshot().size
      },
      [Symbol.iterator]: () => snapshot().entries(),
      entries: () => snapshot().entries(),
      keys: () => snapshot().keys(),
      values: () => snapshot().values(),
      forEach: (callback, thisArg) => snapshot().forEach((value, key) => callback.call(thisArg, value, key, view)),
    }
    views.set(types, view)
    return view
  }
  const typeOf = (e: IrExpr, types: CallTypes): IrType => ex.typeOf(e, { refs: new Map(), types: withGenerated(types) })
  const exactInteger = (e: IrExpr, types: CallTypes): boolean => {
    if (e.kind === "len" || (e.kind === "int" && e.raw === undefined && Number.isSafeInteger(e.value))) return true
    const type = typeOf(e, types)
    return type.kind === "prim" && type.name === "int" && type.mathematical === true
  }
  const rejectsNaN = (e: Call, types: CallTypes): boolean => e.numberTruthiness === true && e.args[0]?.kind === "var" && exactInteger(e.args[0], types)
  const contextFor = (types: CallTypes): ExprLowerCtx => ({ ...ctx, irVarTypes: withGenerated(types) })
  const typeFor = (e: IrExpr, types: CallTypes, expected?: IrType): IrType => {
    const actual = typeOf(e, types)
    if (expected && ex.resolve(expected).kind !== "unknown" && (e.kind === "null" || actual.kind === "unknown")) return expected
    return actual
  }
  const coerce = async (value: IrExpr, type: IrType, types: CallTypes): Promise<IrExpr> => await projectCallArgument(value, type, contextFor(types))
  const freeze = async (value: IrExpr, type: IrType, steps: IrStmt[], types: CallTypes): Promise<IrExpr> => {
    if (type.kind === "unknown" || unit(type)) {
      fail("Cannot preserve an evaluated value with unresolved runtime type across an effectful call.")
      return value
    }
    const name = fresh("spCallValue")
    remember(name, type)
    steps.push(local(name, type, await coerce(value, type, types)))
    return variable(name)
  }

  const spec = async (e: IrExpr, types: CallTypes, active: ReadonlySet<string>): Promise<IrExpr> => {
    const from = async (part: IrExpr, localTypes = types) => await spec(part, localTypes, active)
    if (e.kind === "let") {
      const value = await from(e.value)
      const scoped = new Map(types).set(e.name, e.bindingType ?? typeOf(e.value, types))
      return { ...e, value, ...(e.checks ? { checks: await mapAsync(e.checks, async (check) => await from(check, scoped)) } : {}), body: await from(e.body, scoped) }
    }
    if (e.kind === "seqInit") {
      const scoped = new Map(types).set(e.name, intType)
      return { ...e, len: await from(e.len), guard: await from(e.guard, scoped), body: await from(e.body, scoped) }
    }
    if (e.kind === "quant") {
      const scoped = new Map(types)
      for (const binding of e.vars) scoped.set(binding.name, binding.type ?? unknown)
      return { ...e, body: await from(e.body, scoped) }
    }
    if (e.kind === "call") {
      if (rejectsNaN(e, types)) return bool(false)
      if (e.arrayEdit) {
        fail("A specification or symbolic array callback needs a runtime array edit.")
        return e
      }
      const callee = expanded(e.name)
      const call = { ...e, args: await mapAsync(e.args, async (arg) => await from(arg)) }
      return callee ? await pure(call, callee, types, active) : call
    }
    return await mapOperands(e, async (part) => await from(part))
  }

  const expectedOperands = (e: IrExpr, types: CallTypes, expected?: IrType): readonly (IrType | undefined)[] => {
    const contextual = expected ? ex.resolve(expected) : undefined
    const inferred = ex.resolve(typeOf(e, types))
    const type = inferred.kind === "unknown" ? contextual : inferred
    const unwrapped = type?.kind === "option" ? ex.resolve(type.inner) : type
    switch (e.kind) {
      case "binop":
        return e.op === "+" && unwrapped?.kind === "seq" ? [unwrapped, unwrapped] : []
      case "call":
        return e.parameterTypes ?? target(e.name)?.params.map((p) => p.type) ?? (e.name === "Some" && contextual?.kind === "option" ? [contextual.inner] : [])
      case "seq":
        return e.elems.map((_, index) => (unwrapped?.kind === "seq" ? unwrapped.elem : unwrapped?.kind === "tuple" ? unwrapped.elems[index] : undefined))
      case "tuple":
        return unwrapped?.kind === "tuple" ? unwrapped.elems : []
      case "record": {
        const declaration = instDecl(unwrapped ?? unknown, ctx.typeDecls)
        return declaration?.kind === "record" ? e.fields.map((f) => declaration.fields.find((field) => field.name === f.name)?.type) : []
      }
      case "datatypeCtor": {
        const declaration = instDecl(unwrapped ?? unknown, ctx.typeDecls)
        const variant = declaration?.kind === "datatype" ? declaration.variants.find((v) => v.name === e.ctorName) : undefined
        return e.args.map((a) => variant?.fields.find((field) => field.name === a.name)?.type)
      }
      default:
        return []
    }
  }

  /** When a later operand can execute a helper statement, save earlier
   * operands first. A saved reference remains a live alias, so reads through
   * it after argument evaluation use the current payload of that object. */
  const ordered = async (
    operands: readonly IrExpr[],
    types: CallTypes,
    active: ReadonlySet<string>,
    expected: readonly (IrType | undefined)[] = []
  ): Promise<{ steps: IrStmt[]; values: IrExpr[] }> => {
    const steps: IrStmt[] = []
    const values: IrExpr[] = []
    let frozen = 0
    for (const [i, element] of operands.entries()) {
      const lowered = await runtime(element, types, active, expected[i])
      if (lowered.steps.length) {
        for (; frozen < i; frozen++) values[frozen] = await freeze(values[frozen]!, typeFor(operands[frozen]!, types, expected[frozen]), steps, types)
        steps.push(...lowered.steps)
      }
      values.push(lowered.value)
    }
    return { steps, values }
  }

  const arm = async (lowered: Evaluation, slot: ReturnType<typeof createResultSlot>, type: IrType, types: CallTypes): Promise<readonly IrStmt[]> => [
    ...lowered.steps,
    ...(slot.slot ? [assignment(slot.slot, await coerce(lowered.value, type, types))] : []),
    assignment(slot.ready, bool(true)),
  ]

  const runtime = async (e: IrExpr, types: CallTypes, active: ReadonlySet<string>, expected?: IrType): Promise<Evaluation> => {
    const from = async (part: IrExpr, type?: IrType, localTypes = types): Promise<Evaluation> => await runtime(part, localTypes, active, type)
    if (e.kind === "call") {
      if (rejectsNaN(e, types)) return { steps: [], value: bool(false) }
      if (e.arrayEdit) {
        entersRuntimeFrame()
        return await lowerArrayEditFrame(e, {
          ctx,
          read: from,
          typeOf: (part) => typeOf(part, types),
          resolve: ex.resolve,
          capture: async (value, type, steps) => await freeze(value, type, steps, types),
          coerce: async (value, type) => await coerce(value, type, types),
          fail,
        })
      }
      const callee = expanded(e.name)
      if (callee) return await frame(e, callee, types, active)
    }
    if (e.kind === "ternary" || (e.kind === "binop" && (e.op === "&&" || e.op === "||" || e.op === "==>"))) {
      const cond = await from(e.kind === "ternary" ? e.cond : e.left, booleanType)
      const type = e.kind === "ternary" ? typeFor(e, types, expected) : booleanType
      const first = await from(e.kind === "ternary" ? e.thenExpr : e.op === "||" ? bool(true) : e.right, type)
      const second = await from(e.kind === "ternary" ? e.elseExpr : e.op === "||" ? e.right : bool(e.op === "==>"), type)
      if (first.steps.length === 0 && second.steps.length === 0) {
        return {
          steps: cond.steps,
          value:
            e.kind === "ternary"
              ? { ...e, cond: cond.value, thenExpr: first.value, elseExpr: second.value }
              : { ...e, left: cond.value, right: e.op === "||" ? second.value : first.value },
        }
      }
      if (type.kind === "unknown" || unit(type)) fail("Cannot join the results of effectful expression branches without their runtime type.")
      const slot = createResultSlot(type, fresh)
      remember(slot.slot, type)
      return {
        steps: [...cond.steps, ...slot.steps, { kind: "if", cond: cond.value, thenBranch: await arm(first, slot, type, types), elseBranch: await arm(second, slot, type, types) }],
        value: slot.value,
      }
    }
    if (e.kind === "let") {
      const declared = e.bindingType ?? typeFor(e.value, types)
      const value = await from(e.value, declared)
      const type = declared.kind === "prim" && declared.name === "int" && exactInteger(value.value, types) ? { ...declared, mathematical: true as const } : declared
      if (e.structuralView) return { steps: value.steps, value: { ...e, value: value.value } }
      const name = fresh("spCallValue")
      const renamed = await renameCallExpr(e.body, new Map([[e.name, name]]), fresh)
      const scoped = new Map(types).set(name, type)
      const body = await from(renamed, expected, scoped)
      if (body.steps.length === 0) {
        const checks = e.checks && (await mapAsync(e.checks, async (check) => await renameCallExpr(check, new Map([[e.name, name]]), fresh)))
        return { steps: value.steps, value: { ...e, name, value: value.value, ...(checks ? { checks } : {}), body: body.value } }
      }
      // Runtime lets come from prior TS transformations such as optional
      // access and ordered record fields. Their local continues across the
      // newly lowered statements of their body.
      if (e.checks) fail("Cannot move an assertion-bearing proof binding into a runtime call frame.")
      if (type.kind === "unknown" || unit(type)) fail("Cannot preserve the runtime type of a binding across an effectful call.")
      remember(name, type)
      return { steps: [...value.steps, local(name, type, await coerce(value.value, type, types)), ...body.steps], value: body.value }
    }
    if (e.kind === "seqInit") {
      const len = await from(e.len, intType)
      const scoped = new Map(types).set(e.name, intType)
      return { steps: len.steps, value: { ...e, len: len.value, guard: await spec(e.guard, scoped, active), body: await spec(e.body, scoped, active) } }
    }
    if (e.kind === "quant" || e.kind === "old") return { steps: [], value: await spec(e, types, active) }
    const parts = childrenOf(e)
    if (parts.length === 0) return { steps: [], value: e }
    const { steps, values } = await ordered(parts, types, active, expectedOperands(e, types, expected))
    let index = 0
    return { steps, value: await mapOperands(e, async () => values[index++]!) }
  }

  return { runtime, spec, ordered, typeOf, typeFor, exactInteger, coerce, freeze, remember, shapeOf: ex.shapeOf, resolve: ex.resolve }
}

/** When prepending effects to a receiver, re-use the evaluated receiver in
 * the value construction. It is a binding to the selected reference, so a
 * nested call can update the object, but cannot change that selected identity. */
export const substituteReceiver = async (e: IrExpr, receiver: IrExpr, value: IrExpr): Promise<IrExpr> =>
  e === receiver ? value : await mapOperands(e, async (child) => await substituteReceiver(child, receiver, value))

export const frameCondition = (ready: string, cond: IrExpr): IrExpr => binary("&&", not(variable(ready)), cond)
