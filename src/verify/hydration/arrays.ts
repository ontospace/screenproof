import { flatMapAsync } from "../../lang/ts/async"
import type { Node } from "../../lang/ts"
import type { Execution } from "./execute"
import {
  addGuard,
  allocate,
  attachIssue,
  branch,
  cap,
  isError,
  opaque,
  scalar,
  select,
  sourceSite,
  UNDEFINED,
  valueConstant,
  writeMember,
  type Branch,
  type Collection,
  type RenderState,
  type Value,
} from "./render-ir"
import { arrayItems, conditionOf, materialize } from "./render-values"
import {
  and,
  asConstant,
  collectTerms,
  encode,
  intToNumber,
  integerAtLeast,
  integerDifference,
  integerGreater,
  integerSum,
  ite,
  literal,
  op,
  representedInteger,
  ZERO,
  type Term,
} from "./terms"

type InputArray = Extract<Collection, { tag: "input-array" }>

export const representative = async (ex: Execution, array: InputArray, index: Term, state: RenderState, site: Node): Promise<Branch<Value>[]> => {
  const absolute = integerSum(array.offset, index)
  const built = await materialize(ex.ctx, state, { tag: "input", path: `${array.indexPath}[${encode(absolute)}]`, type: array.elementType }, site)
  if (!array.selection) return built
  const selection = array.selection
  const original = selection.source
  const selectedIndex = ex.ctx.terms.variable("Int", `${array.origin}:selectedIndex:${encode(absolute)}`, { range: [0, 0xfffffffe] })
  return await flatMapAsync(built, async (entry) => {
    const candidate = addGuard(entry.state, integerGreater(original.length, selectedIndex))
    if (!candidate) return []
    return (await ex.invoke({ ...candidate, arrayIteration: true }, selection.predicate, [entry.value, scalar(intToNumber(selectedIndex)), original], selection.at)).flatMap(
      (outcome) => {
        const eligible = conditionOf(outcome.value)
        if (!eligible) return [branch(attachIssue(outcome.state, sourceSite(selection.at), "Unresolved filter predicate."), entry.value)]
        const included = addGuard(outcome.state, eligible)
        return included ? [branch(included, entry.value)] : []
      }
    )
  })
}

const filterInput = async (ex: Execution, state: RenderState, source: InputArray, predicate: Value, at: Node): Promise<Branch<Value>[]> => {
  const site = sourceSite(at)
  const index = ex.ctx.terms.variable("Int", `${source.origin}:filter:${site.key}`, { range: [0, 0xfffffffe] })
  const probe = { ...state, guards: [integerGreater(source.length, index)], arrayIteration: true }
  const outcomes = await flatMapAsync(
    await representative(ex, source, index, probe, at),
    async ({ state: ready, value }) => await ex.invoke(ready, predicate, [value, scalar(intToNumber(index)), source], at)
  )
  const lowered = outcomes.map((item) => ({ eligible: conditionOf(item.value), item }))
  const indexDependent = lowered.some(
    ({ eligible, item }) => eligible && collectTerms([...item.state.guards.slice(1), eligible]).variables.some((variable) => variable.id === index.id)
  )
  const unsafe = lowered.some(
    ({ eligible, item }) =>
      !eligible ||
      item.state.issues.length > state.issues.length ||
      item.state.origins.length > state.origins.length ||
      collectTerms([...item.state.guards, eligible]).variables.some((variable) => variable.world !== undefined)
  )
  const identity = allocate(ex.ctx, state, at)
  if (unsafe) {
    const reason = "Symbolic filter selection can observe the environment, throw, or mutate captured state."
    return [branch(attachIssue(identity.state, site, reason), opaque(at, reason))]
  }
  if (lowered.every(({ eligible }) => asConstant(eligible) === true)) return [branch(identity.state, { ...source, ref: identity.value })]
  if (lowered.every(({ eligible }) => asConstant(eligible) === false)) return [branch(identity.state, { tag: "array", ref: identity.value, items: [] })]
  if (source.selection) return [branch(identity.state, opaque(at, "A second symbolic filter needs composition of rank-dependent predicate inputs."))]
  const filtered = `${source.origin}:filter:${site.key}`
  const length = ex.ctx.terms.variable("Int", `${filtered}.length`, { range: [0, ex.ctx.maxArrayLength ?? 0xffffffff] })
  const next = addGuard(identity.state, integerAtLeast(source.length, length))
  if (!next) return []
  return [
    branch(next, {
      tag: "input-array",
      ref: identity.value,
      indexPath: filtered,
      origin: filtered,
      offset: ZERO,
      length,
      bounded: source.bounded,
      elementType: source.elementType,
      selection: { source, predicate, at, indexDependent },
    }),
  ]
}

const takeArray = async (ex: Execution, state: RenderState, array: InputArray, callback: Value, at: Node, flat: boolean): Promise<Branch<Value>[]> => {
  const source = sourceSite(at)
  const index = ex.ctx.terms.variable("Int", `${array.origin}:index:${encode(array.offset)}:${encode(array.length)}`, { range: [0, 0xfffffffe] })
  const enter = { ...state, arrayIteration: true }
  const inside = and(integerAtLeast(index, ZERO), integerGreater(array.length, index))
  // The array callback executes for each present item. Bind one quantified
  // position and keep each of its guarded exits separate from the parent path.
  const candidates = await flatMapAsync(await representative(ex, array, index, { ...enter, guards: [inside] }, at), async (item) => {
    return await ex.invoke(item.state, callback, [item.value, scalar(intToNumber(index)), array], at)
  })
  const allocated = allocate(ex.ctx, state, at)
  let indexUsed = false
  const outcome = candidates.map((candidate) => {
    const depends = collectTerms(candidate.state.guards.slice(1)).variables.some((variable) => variable.id === index.id)
    if (depends) indexUsed = true
    return branch({ ...candidate.state, arrayIteration: state.arrayIteration }, candidate.value)
  })
  let next = { ...allocated.state, invocations: Math.max(state.invocations, ...outcome.map((entry) => entry.state.invocations)) }
  for (const item of outcome) {
    for (const problem of item.state.issues.slice(state.issues.length)) {
      next = attachIssue(next, problem.site, problem.reason, [...item.state.guards, ...(problem.conditions ?? [])])
    }
    if (item.value.tag === "error") {
      next = attachIssue(next, item.value.site, item.value.message, item.state.guards)
    }
  }
  return [branch(next, { tag: "mapped-array", ref: allocated.value, source: array, alternatives: outcome, index, indexUsed, flat, site: source })]
}

const transformConcrete = async (
  ex: Execution,
  state: RenderState,
  array: Extract<Collection, { tag: "array" }>,
  callback: Value,
  kind: "map" | "filter" | "flatMap" | "forEach",
  at: Node
): Promise<Branch<Value>[]> => {
  const length = arrayItems(state, array).length
  if (length > 128) return [branch(state, opaque(at, "Array callback exceeds the exact 128-item unroll limit."))]
  const base = allocate(ex.ctx, state, at)
  let active: Branch<Value>[] = [branch(base.state, { tag: "array", ref: base.value, items: [] })]
  for (let i = 0; i < length; i++) {
    active = cap(
      ex.ctx,
      at,
      await flatMapAsync(active, async (prior): Promise<Branch<Value>[]> => {
        if (prior.value.tag !== "array") return [prior]
        const previous = prior.value
        const value = arrayItems(prior.state, array)[i]
        if (value === undefined) return kind === "map" ? [branch(prior.state, { ...previous, items: [...previous.items, undefined] })] : [prior]
        return await flatMapAsync(
          await materialize(ex.ctx, prior.state, value, at),
          async (material) =>
            await flatMapAsync(await ex.invoke(material.state, callback, [material.value, scalar(literal(i)), array], at), async (result): Promise<Branch<Value>[]> => {
              if (isError(result.value)) return [result]
              if (kind === "forEach") return [branch(result.state, previous)]
              if (kind === "filter") {
                const predicate = conditionOf(result.value)
                return predicate
                  ? await select(
                      result.state,
                      predicate,
                      async (yes) => [branch(yes, { ...previous, items: [...previous.items, value] })],
                      async (no) => [branch(no, previous)]
                    )
                  : [branch(result.state, opaque(at, "Array filter guard has no runtime model."))]
              }
              const extra = kind === "flatMap" && result.value.tag === "array" ? result.value.items.filter((entry) => entry !== undefined) : [result.value]
              return [branch(result.state, { ...previous, items: [...previous.items, ...extra] })]
            })
        )
      })
    )
  }
  return kind === "forEach" ? active.map((result) => (isError(result.value) ? result : branch(result.state, UNDEFINED))) : active
}

const clampIndex = (length: Term, value: Term): Term => {
  const shifted = integerSum(length, value)
  const negative = ite(integerGreater(shifted, ZERO), shifted, ZERO)
  const positive = ite(integerGreater(value, length), length, value)
  return ite(integerGreater(ZERO, value), negative, positive)
}

const sliceIndex = (length: Term, input: Value | undefined, fallback: Term): Term | undefined => {
  if (!input || input.tag === "undefined") return fallback
  if (input.tag !== "scalar" || input.term.sort !== "Float64") return undefined
  const exact = representedInteger(input.term)
  if (exact) return asConstant(exact) === 0n ? ZERO : clampIndex(length, exact)
  return op(
    "Int",
    "slice_index",
    (arg, n) => {
      const size = Number(n)
      const offset = Number.isNaN(arg) ? 0 : Math.trunc(arg as number)
      return BigInt(offset < 0 ? Math.max(size + offset, 0) : Math.min(offset, size))
    },
    input.term,
    length
  )
}

const slice = (ex: Execution, state: RenderState, array: Collection, args: readonly Value[], at: Node): Branch<Value>[] => {
  const allocated = allocate(ex.ctx, state, at)
  if (array.tag === "array") {
    const start = valueConstant(args[0])
    const end = valueConstant(args[1])
    if ((args[0] && args[0].tag !== "undefined" && typeof start !== "number") || (args[1] && args[1].tag !== "undefined" && typeof end !== "number")) {
      return [branch(state, opaque(at, "Slicing a concrete tuple with dynamic indices is not modeled."))]
    }
    return [branch(allocated.state, { ...array, ref: allocated.value, items: arrayItems(state, array).slice(start as number | undefined, end as number | undefined) })]
  }
  if (array.tag === "mapped-array" && array.flat) return [branch(state, opaque(at, "Slicing a symbolic flatMap result requires its expanded length."))]
  const input = array.tag === "input-array" ? array : array.source
  const begin = sliceIndex(input.length, args[0], ZERO)
  const end = sliceIndex(input.length, args[1], input.length)
  if (!begin || !end) return [branch(state, opaque(at, "Array.slice index coercion is outside the render model."))]
  if (array.tag === "mapped-array" && asConstant(begin) !== 0n)
    return [branch(state, opaque(at, "Slicing a symbolic map with a nonzero start requires rank-preserving projection."))]
  const span = integerDifference(end, begin)
  const start = valueConstant(args[0])
  const stop = valueConstant(args[1])
  const finiteCap = (typeof stop === "number" && Number.isFinite(stop) && stop >= 0) || (typeof start === "number" && Number.isFinite(start) && start < 0)
  const source: InputArray = {
    ...input,
    ref: allocated.value,
    offset: integerSum(input.offset, begin),
    length: ite(integerGreater(span, ZERO), span, ZERO),
    bounded: input.bounded || finiteCap,
  }
  return [branch(allocated.state, array.tag === "mapped-array" ? { ...array, ref: allocated.value, source } : source)]
}

export const runArrayMethod = async (ex: Execution, state: RenderState, array: Collection, operation: string, args: readonly Value[], at: Node): Promise<Branch<Value>[]> => {
  if (operation === "slice") return slice(ex, state, array, args, at)
  if (operation === "map" || operation === "filter" || operation === "flatMap" || operation === "forEach") {
    if (array.tag === "array") return await transformConcrete(ex, state, array, args[0] ?? UNDEFINED, operation, at)
    if (array.tag === "input-array" && (operation === "map" || operation === "flatMap")) return await takeArray(ex, state, array, args[0] ?? UNDEFINED, at, operation === "flatMap")
    if (array.tag === "input-array" && operation === "filter") return await filterInput(ex, state, array, args[0] ?? UNDEFINED, at)
    return [
      branch(
        attachIssue(state, sourceSite(at), `Array.${operation} may run an effectful callback for an unknown number of items.`),
        opaque(at, `Unmodeled symbolic Array.${operation}.`)
      ),
    ]
  }
  if (
    operation === "push" &&
    array.tag === "array" &&
    !state.arrayIteration &&
    !array.ref.startsWith("input:") &&
    (ex.ctx.purpose !== "cost" || state.initializingModule || !array.ref.startsWith("module:"))
  ) {
    const length = arrayItems(state, array).length
    if (length + args.length > 128) return [branch(state, opaque(at, "Concrete array mutation exceeds the render model limit."))]
    let next = state
    for (const [i, value] of args.entries()) next = writeMember(next, array.ref, String(length + i), value)
    next = writeMember(next, array.ref, "length", scalar(literal(length + args.length)))
    return [branch(next, scalar(literal(length + args.length)))]
  }
  const reason = `Array.${operation} is outside the render model.`
  return [branch(attachIssue(state, sourceSite(at), reason), opaque(at, reason))]
}
