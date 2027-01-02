// Keep JavaScript identity separate from Dafny value equality.
import { mapAsync } from "../../lang/ts/async"
import { finishLoopFrames, loopObservers, loopRecordFrames, type LoopTags } from "./reference-loop-frames"
import { insertPostconditionChecks } from "./postcondition-map"
import { checkedMapEffects, loopMapAliases, mapFrameAlias, returnedMapMetadata } from "./recursive-map-frame"
import { prepareReferenceViews } from "./reference-views"
import type { ExprLowerCtx } from "./lower-expr"
import { modelTypeRefinements } from "./lower-type-refinements"
import { preservedSnapshots, referenceDefinedness } from "./reference-definedness"
import { bindScope, referenceExpressions, type Scope } from "./reference-expressions"
import { propagateHeapWrite } from "./reference-heap"
import { observesKeyOrder, updateMapMetadata } from "./reference-key-order"
import { checkedInputViews, collectAssignments, referenceLastUse } from "./reference-last-use"
import { referenceShapeInvariants, type ReferenceTagSite } from "./reference-invariants"
import { writesOnlyFreshRoots } from "./reference-origins"
import { absentMetadata, allocationId, binary, choose, integer, intType, metadataOf, sameView, slotOf, tagOf, undefinedId, variable, type Snapshot } from "./reference-shapes"
import type { IrExpr, IrFunction, IrParam, IrStmt, IrType } from "./types"

const local = (name: string, type: IrType, init: IrExpr, mutable = false): IrStmt => ({ kind: "varDecl", name, type, init, mutable })
const assign = (target: string, value: IrExpr): IrStmt => ({ kind: "assign", target, value })

export const lowerReferenceIdentity = async (fn: IrFunction, ctx: ExprLowerCtx): Promise<{ readonly fn: IrFunction; readonly reason?: string }> => {
  const assignmentSites = collectAssignments(fn.body)
  const deadView = referenceLastUse(fn)
  const tracksMutation = assignmentSites.some((s) => s.mutatesReference !== undefined)
  const rebindings = new Set(assignmentSites.filter((s) => s.mutatesReference === undefined && s.index === undefined).map((s) => s.target))
  // Enumerating a receiver needs its shadow, but does not itself compare
  // references. Keep the full alias premises for actual identity tests.
  const trackKeyOrder = observesKeyOrder(fn)
  let valueMaps = tracksMutation && !trackKeyOrder
  let usesIdentity = tracksMutation || trackKeyOrder
  let observesReferenceIdentity = false
  let resultObserved = false
  let unsupported: string | undefined
  let nextName = 0
  let nextStaticId = 0
  let loopDepth = 0
  let loopAllocations = false
  let readsExternalReference = false
  let writesEntryHeap = false
  let entryPristine = false
  const fail = (reason: string): void => {
    unsupported ??= reason
  }
  const fresh = (): string => ctx.freshTemp?.("spRef") ?? `spRef_${nextName++}`
  const resultIdentity = fresh()
  const allocationCounter = fresh()
  const dynamicTags = new Set<string>()
  const existingAtAllocation = new WeakMap<IrExpr, Scope["refs"]>()
  type Evaluation = { readonly ids: WeakMap<IrExpr, IrExpr>; readonly statements?: IrStmt[] }
  let activeEvaluation: Evaluation = { ids: new WeakMap() }
  const evaluate = async <T>(produce: () => T | Promise<T>, statements?: IrStmt[]): Promise<T> => {
    const outer = activeEvaluation
    activeEvaluation = { ids: new WeakMap(), ...(statements ? { statements } : {}) }
    const result = await produce()
    activeEvaluation = outer
    return result
  }
  const allocation = (expr: IrExpr): IrExpr => {
    const found = activeEvaluation.ids.get(expr)
    if (found) return found
    const out = activeEvaluation.statements
    let id: IrExpr
    if (loopDepth > 0 && out) {
      loopAllocations = true
      const name = fresh()
      dynamicTags.add(name)
      out.push(assign(allocationCounter, binary("-", variable(allocationCounter), integer(1))), local(name, intType, allocationId(allocationCounter)))
      id = variable(name)
    } else {
      nextStaticId += 1
      // Entry objects use nonnegative IDs. Preserve distinct absence IDs and
      // reserve negative odd IDs for repeated runtime allocations.
      id = { kind: "int", value: -2 * (nextStaticId + 1), allocationTag: true }
    }
    activeEvaluation.ids.set(expr, id)
    return id
  }

  let entry: Scope = { refs: new Map(), types: new Map(fn.params.map((p) => [p.name, p.type])), entryOnly: true }
  const ex = referenceExpressions({
    ctx,
    trackKeyOrder,
    ...(fn.primitiveTypeParams ? { primitiveTypeParams: fn.primitiveTypeParams } : {}),
    returnType: fn.returnType,
    resultName: resultIdentity,
    entry: () => entry,
    allocation,
    fail,
    fresh,
    observe: () => {
      usesIdentity = true
      observesReferenceIdentity = true
    },
    observeResult: () => {
      usesIdentity = true
      observesReferenceIdentity = true
      resultObserved = true
    },
    readExternal: () => {
      readsExternalReference = true
    },
    entryPristine: () => entryPristine,
  })
  const extraParams: IrParam[] = []
  for (const param of fn.params) {
    const shape = ex.shapeOf(param.type)
    if (!shape) continue
    const name = fresh()
    extraParams.push({ name, type: shape.metadata })
    entry = bindScope(entry, param.name, param.type, { shape, value: variable(param.name), metadata: variable(name), origin: "entry" })
  }
  entryPristine = !fn.recursiveMap && (!tracksMutation || writesOnlyFreshRoots(fn.body, entry, rebindings, ex))

  const { bodyPrelude, postStateOutputs, postAssignments, frames, immutableEntryShadows, bodyEntry, postEntry } = prepareReferenceViews(
    fn,
    extraParams,
    entry,
    rebindings,
    tracksMutation,
    entryPristine,
    fresh
  )

  const requires = await mapAsync(fn.requires, async (e) => await evaluate(async () => ex.read(e, entry, true)))
  const outputTypes = new Map(postEntry.types)
  for (const output of postStateOutputs) outputTypes.set(output.name, output.type)
  const outputScope = { ...postEntry, types: outputTypes }
  const loweredEnsures = await mapAsync(fn.ensures, async (e) => await evaluate(async () => ex.read(e, postEntry, true)))
  const decreases = await mapAsync(fn.decreases, async (e) => await evaluate(async () => ex.read(e, entry, true)))

  const requireVisible = (value: IrExpr, type: IrType, scope: Scope): void => {
    if (tracksMutation && ex.maybeUnmodeled(type) && !ex.shapeOf(type) && ex.concealedReference(value, scope)) {
      fail("A value can hide a mutable reference in a field or binding whose reference shape is unresolved.")
    }
  }

  const mutate = (s: Extract<IrStmt, { kind: "assign" }>, scope: Scope, out: IrStmt[]): void => {
    const receiver = ex.own(s.referenceTarget ?? variable(s.target), scope, false)
    if (!receiver || receiver.shape.option || !["record", "array", "map", "set"].includes(receiver.shape.form.kind)) {
      fail("Cannot track the mutated reference through this binding or path.")
      return
    }
    writesEntryHeap ||= receiver.origin !== "fresh"
    const { shape } = receiver
    const form = shape.form
    valueMaps &&= form.kind === "map" && !form.edge && !shape.orderSlot
    let value: IrExpr = ex.read(s.value, scope, false)
    let metadata = receiver.metadata
    let fields: string[] | undefined
    if (form.kind === "array") {
      if (s.index !== undefined) {
        value = { kind: "indexUpdate", target: receiver.value, index: ex.read(s.index, scope, false), value }
        requireVisible(s.value, form.elem, scope)
        if (form.edge) {
          const next = ex.meta(s.value, form.edge.shape, scope, false)
          if (!next) fail("The array write supplies an element with unresolved reference identity.")
          else {
            const current = slotOf(shape, metadata, form.edge.slot)
            metadata = metadataOf(shape, tagOf(shape, metadata), [{ kind: "indexUpdate", target: current, index: value.index, value: next }])
          }
        }
      } else {
        if (!form.edge && ex.maybeUnmodeled(form.elem) && s.value.kind === "call") {
          for (const args of s.value.args) {
            if (args.kind === "seq") for (const elem of args.elems) requireVisible(elem, form.elem, scope)
          }
        }
        if (form.edge) {
          const next = ex.sequenceSlots(s.value, shape, scope, false)
          if (!next) fail("The array mutation cannot preserve the identity of the resulting elements.")
          else metadata = metadataOf(shape, tagOf(shape, metadata), [next])
        }
      }
    } else if (form.kind === "map") {
      const edge = form.edge
      const items = edge && slotOf(shape, metadata, edge.slot)
      let next: IrExpr | undefined
      if (s.mutatesReference === "map-write" && s.index) {
        const key = ex.read(s.index, scope, false)
        value = { kind: "indexUpdate", target: receiver.value, index: key, value }
        requireVisible(s.value, form.value, scope)
        if (edge && items) {
          const child = ex.meta(s.value, edge.shape, scope, false)
          if (child) next = { kind: "indexUpdate", target: items, index: key, value: child }
        }
      } else if (s.mutatesReference === "map-effect" && !edge && !shape.orderSlot) {
        next = value
      } else if (s.mutatesReference === "map-edit" && s.value.kind === "map" && s.value.entries.length === 0) {
        next = value
      } else if (s.mutatesReference === "map-edit" && s.value.kind === "binop" && s.value.op === "-") {
        if (items) next = binary("-", items, ex.read(s.value.right, scope, false))
      } else {
        fail("The Map edit has no model for its changed key domain.")
        return
      }
      if (edge && !next) fail("The Map edit cannot preserve the identities of stored values.")
      else metadata = updateMapMetadata(shape, metadata, value, edge && next ? [next] : [], fail)
    } else if (form.kind === "record" && s.value.kind === "recordUpdate") {
      const updates = new Map(s.value.updates.map((u) => [u.name, u.value]))
      fields = s.value.updates.filter((update) => update.ownKey === undefined).map((update) => update.name)
      for (const [name, val] of updates) {
        const valueType = form.fields.get(name)
        if (valueType) requireVisible(val, valueType, scope)
      }
      if (form.edges.some((edge) => updates.has(edge.field))) {
        const slots = form.edges.map((edge) => {
          const next = updates.get(edge.field)
          return next ? ex.meta(next, edge.shape, scope, false) : slotOf(shape, metadata, edge.slot)
        })
        if (!slots.every((slot): slot is IrExpr => slot !== undefined)) fail("The property write cannot preserve the identity of its new field.")
        else metadata = metadataOf(shape, tagOf(shape, metadata), slots)
      }
    } else if (form.kind !== "set" || s.mutatesReference !== "set-edit") {
      fail("Reference mutation has no model for the written fields or elements.")
      return
    }

    const newValue = fresh()
    out.push(local(newValue, shape.type, value))
    let newMeta = metadata
    if (metadata !== receiver.metadata) {
      const name = fresh()
      out.push(local(name, shape.metadata, metadata))
      newMeta = variable(name)
    }
    const updated = { ...receiver, value: variable(newValue), metadata: newMeta }
    const assignments: IrStmt[] = []
    for (const [name, ref] of scope.refs) {
      if (ref.frozen || (entryPristine && ref.origin === "entry")) continue
      // Avoid havocing older flat arrays at loop heads by proving separation.
      // Nested views, rebindings and later aliases keep the full update.
      if (
        loopDepth &&
        form.kind === "array" &&
        !form.edge &&
        sameView(ref.shape, shape) &&
        !rebindings.has(name) &&
        existingAtAllocation.get(receiver.metadata)?.get(name) === ref
      ) {
        const disjoint = binary("!=", tagOf(ref.shape, ref.metadata), tagOf(shape, receiver.metadata))
        out.push({ kind: "assert", expr: ref.ready ? binary("==>", variable(ref.ready), disjoint) : disjoint })
        continue
      }
      const delta = propagateHeapWrite(ref, { receiver, updated, ...(fields ? { fields } : {}) }, fresh, fail)
      if (delta.disjoint?.length) valueMaps = false
      const whenReady = (next: IrExpr, prior: IrExpr) => (ref.ready ? choose(variable(ref.ready), next, prior) : next)
      for (const check of delta.disjoint ?? []) {
        out.push({
          kind: "assert",
          expr: ref.ready ? binary("==>", variable(ref.ready), check) : check,
          errorMessage: "The mutated reference may alias another live view with an incompatible payload type.",
        })
      }
      if (deadView(s, name)) continue
      if (delta.value && ref.value.kind === "var") {
        const saved = fresh()
        out.push(local(saved, scope.types.get(name)!, whenReady(delta.value, ref.value)))
        assignments.push(assign(ref.value.name, variable(saved)))
      }
      if (delta.metadata && ref.metadata.kind === "var") {
        const saved = fresh()
        out.push(local(saved, ref.shape.metadata, whenReady(delta.metadata, ref.metadata)))
        assignments.push(assign(ref.metadata.name, variable(saved)))
      }
    }
    out.push(...assignments)
  }

  const returnShape = ex.shapeOf(fn.returnType)
  const recursiveOwner = fn.recursiveMap && bodyEntry.refs.get(fn.recursiveMap.owner)
  const resultShape = resultObserved || fn.recursiveMap ? returnShape : undefined
  const projectReturn = (value: IrExpr, scope: Scope): IrExpr => {
    const source = ex.shapeFor(value, scope)
    if (!returnShape || returnShape.option || !source?.option || !sameView(source, returnShape)) return value
    // A required result can come from a guarded optional lookup even when
    // the original binding keeps its optional type. Dafny checks Some here.
    usesIdentity = true
    return { kind: "field", target: value, field: "value", unwrapOption: true }
  }
  const loopTags: LoopTags[] = []
  const lowerList = async (stmts: readonly IrStmt[], initial: Scope): Promise<readonly IrStmt[]> => {
    let scope = initial
    const result: IrStmt[] = []
    for (const s of stmts) {
      // Loop condition/specification allocations cannot escape. Only body
      // expressions reserve dynamic IDs. A reserve may run on an unused arm.
      await evaluate(
        async () => {
          const from = (e: IrExpr, spec = false) => ex.read(e, scope, spec)
          if (s.kind === "varDecl") {
            const type = s.type ?? (s.init ? ex.typeOf(s.init, scope) : { kind: "unknown" })
            const shape = ex.shapeOf(type)
            const init = s.init === undefined ? undefined : from(s.init)
            result.push({ ...s, ...(shape ? { type } : {}), ...(init ? { init } : {}), mutable: s.mutable || (tracksMutation && shape !== undefined && !s.frozenReference) })
            if (shape && s.effects) {
              const arbitrary = fresh()
              const metadata = returnedMapMetadata(s, shape, s.mapResult && scope.refs.get(s.mapResult.receiver), variable(arbitrary))
              if (!metadata) return fail("Cannot connect the recursive result to the receiver's post-state.")
              const name = fresh()
              result.push({ kind: "havoc", target: arbitrary, type: shape.metadata, referenceMetadata: true }, local(name, shape.metadata, metadata, true))
              for (const p of s.effects) scope = bindScope(scope, p.name, p.type)
              scope = bindScope(scope, s.name, type, { shape, value: variable(s.name), metadata: variable(name) })
              return
            }
            if (shape && s.ready) {
              // A framed helper result has a readiness test even when the
              // caller only reads its value. Keep a prospective shadow for
              // identity observers without requiring one for value-only code.
              const metadata = fresh()
              result.push(local(metadata, shape.metadata, absentMetadata(shape, undefinedId), true))
              scope = bindScope(scope, s.name, type, { shape, value: variable(s.name), metadata: variable(metadata), ready: s.ready })
              return
            }
            if (!shape || !s.init) {
              if (s.init) requireVisible(s.init, type, scope)
              scope = bindScope(scope, s.name, type)
              return
            }
            const metadata = ex.meta(s.init, shape, scope, false)
            if (!metadata) {
              if (tracksMutation) fail("A binding can hide a mutable object whose identity is unresolved.")
              scope = bindScope(scope, s.name, type)
              return
            }
            const name = fresh()
            result.push(local(name, shape.metadata, metadata, s.mutable || (tracksMutation && !s.frozenReference)))
            const origin = rebindings.has(s.name) ? undefined : ex.origin(s.init, scope)
            const shadow = variable(name)
            if (origin === "fresh" && metadata.kind === "int" && metadata.value < -2) existingAtAllocation.set(shadow, scope.refs)
            scope = bindScope(scope, s.name, type, {
              shape,
              value: variable(s.name),
              metadata: shadow,
              ...(origin ? { origin } : {}),
              ...(s.frozenReference ? { frozen: true as const } : {}),
            })
          } else if (s.kind === "assign" && s.mutatesReference !== undefined) {
            mutate(s, scope, result)
          } else if (s.kind === "assign") {
            const ref = scope.refs.get(s.target)
            const value = from(s.value)
            if (s.index !== undefined) {
              if (ref || ex.shapeOf(scope.types.get(s.target) ?? { kind: "unknown" })) fail("An indexed mutation has no reference-preserving lowering.")
              result.push({ ...s, value, index: from(s.index) })
              return
            }
            if (ref) {
              if (ref.value.kind !== "var" || ref.metadata.kind !== "var") {
                fail("An assignment targets a reference without a writable binding.")
                return
              }
              const shadow = ex.meta(s.value, ref.shape, scope, false)
              if (!shadow) {
                fail("An assignment changes a reference to a value with unresolved identity.")
                return
              }
              const name = fresh()
              result.push(local(name, ref.shape.metadata, shadow), assign(ref.value.name, value), assign(ref.metadata.name, variable(name)))
            } else {
              const targetType = scope.types.get(s.target)
              if (targetType) requireVisible(s.value, targetType, scope)
              result.push({ ...s, value })
            }
          } else if (s.kind === "return") {
            const source = s.value && projectReturn(s.value, scope)
            const value = source && from(source)
            const identity = resultShape && source ? ex.meta(source, resultShape, scope, false) : undefined
            if (resultShape && !identity) fail("A return path produces a reference with unresolved identity.")
            result.push(...postAssignments, { ...s, ...(value ? { value } : {}), ...(identity ? { identity } : {}) })
          } else if (s.kind === "if") {
            result.push({
              ...s,
              cond: from(s.cond),
              thenBranch: await lowerList(s.thenBranch, scope),
              ...(s.elseBranch !== undefined ? { elseBranch: await lowerList(s.elseBranch, scope) } : {}),
            })
          } else if (s.kind === "block") {
            const frame = s.frame && mapFrameAlias(recursiveOwner, fn.recursiveMap?.map, s.frame, scope.refs)
            result.push({ ...s, ...(frame ? { frame } : {}), stmts: await lowerList(s.stmts, scope) })
          } else if (s.kind === "expr" || s.kind === "assert") {
            result.push({ ...s, expr: from(s.expr, s.kind === "assert") })
          } else if (s.kind === "ghost") {
            const type = s.declare ? ex.typeOf(s.expr, scope) : (scope.types.get(s.name) ?? ex.typeOf(s.expr, scope))
            const shape = ex.shapeOf(type)
            const expr = from(s.expr, true)
            if (shape && tracksMutation) fail("Ghost reference snapshots require a scalar projection before a mutable heap update.")
            const shadow = shape ? ex.meta(s.expr, shape, scope, true) : undefined
            result.push({ ...s, expr })
            if (shadow && shape) {
              const ref = scope.refs.get(s.name)
              const name = s.declare ? fresh() : ref?.metadata.kind === "var" ? ref.metadata.name : undefined
              if (!name) fail("Cannot resolve the updated ghost reference identity.")
              else {
                result.push({ ...s, name, expr: shadow })
                scope = bindScope(scope, s.name, type, { shape, value: variable(s.name), metadata: variable(name) })
              }
            } else if (s.declare) scope = bindScope(scope, s.name, type)
            else if (scope.refs.has(s.name)) fail("A ghost assignment changes a reference to a value with unresolved identity.")
          } else if (s.kind === "while") {
            const cond = await evaluate(async () => from(s.cond))
            const invariants = await mapAsync(s.invariants, async (inv) => await evaluate(async () => from(inv, true)))
            const decreases = await mapAsync(s.decreases, async (dec) => await evaluate(async () => from(dec, true)))
            loopDepth += 1
            const body = await lowerList(s.body, scope)
            const step = s.step === undefined ? undefined : await lowerList(s.step, scope)
            loopDepth -= 1
            const allocationFloor = loopAllocations ? allocationId(allocationCounter) : undefined
            const written = new Set([...collectAssignments(body), ...collectAssignments(step ?? [])].map((write) => write.target))
            const writtenVar = (expr: IrExpr) => expr.kind === "var" && written.has(expr.name)
            // Only an unchanged entry shadow is guaranteed to contain no
            // dynamic IDs. Other live views need freshness across allocations.
            const reservesIds = written.has(allocationCounter)
            const observed = loopObservers([...body, ...(step ?? [])])
            // A checked !ready invariant excludes the pending result at
            // the head. The break edge still executes all result writes.
            const pending = (ref: Snapshot) => ref.ready !== undefined && ref.ready === s.frameReady
            const tracked = [...scope.refs.values()].filter((ref) => {
              if (pending(ref)) return false
              if (writtenVar(ref.value) || writtenVar(ref.metadata) || (ref.ready && written.has(ref.ready))) return true
              if (ref.value.kind === "var" && deadView(s, ref.value.name) && !observed(ref)) return false
              const entryView = (entryPristine && ref.origin === "entry") || (ref.metadata.kind === "var" && immutableEntryShadows.has(ref.metadata.name))
              return reservesIds && !entryView
            })
            const sites: ReferenceTagSite[] = []
            const shapeInvariants = tracksMutation || loopAllocations ? referenceShapeInvariants(tracked, fresh, { allocationFloor, tagSites: sites }) : []
            const metadataCount = shapeInvariants.length
            if (loopAllocations) shapeInvariants.push(binary("<=", variable(allocationCounter), integer(-2)))
            if (ctx.typeEnv) {
              // These values may be havoced at the loop head. Re-establish
              // their source payload domains on every actual back edge.
              const inputs = checkedInputViews(s.body)
              for (const [name, ref] of scope.refs) {
                if (!writtenVar(ref.value) || pending(ref)) continue
                for (const refinement of await modelTypeRefinements(ref.value, scope.types.get(name)!, ctx.typeEnv, fresh, new Set(), inputs.has(name))) {
                  shapeInvariants.push(ref.ready ? binary("==>", variable(ref.ready), refinement) : refinement)
                }
              }
            }
            if (fn.expandedCalls?.length) loopRecordFrames([...body, ...(step ?? [])], scope.refs.values(), fresh, result, shapeInvariants)
            loopMapAliases(recursiveOwner, fn.recursiveMap?.map, scope.refs.values(), writtenVar, fresh, result, shapeInvariants)
            const loweredInvariants = [...shapeInvariants, ...invariants]
            loopTags.push({ sites, invariants: loweredInvariants, afterShape: shapeInvariants.length, metadataCount, inFrame: !!s.frameReady })
            result.push({ ...s, cond, invariants: loweredInvariants, decreases, body, ...(step ? { step } : {}) })
          } else if (s.kind === "havoc") {
            if (s.type && ex.shapeOf(s.type)) fail("Cannot assign an arbitrary reference without its heap and identity.")
            result.push(s)
            if (s.type) scope = bindScope(scope, s.target, s.type)
          } else {
            result.push(s)
          }
        },
        s.kind === "while" ? undefined : result
      )
    }
    return result
  }

  const loweredBody = await lowerList(fn.body, bodyEntry)
  const owner = fn.recursiveMap?.owner
  if (owner && (!valueMaps || observesReferenceIdentity || rebindings.has(owner) || !postStateOutputs.some((p) => p.sourceParameter === owner)))
    fail("A recursive frame can transfer only a scalar Map without observing reference identity.")
  if (!usesIdentity && !fn.recursiveMap) return { fn }
  if (readsExternalReference && writesEntryHeap) fail("A module reference may observe an in-place change to an input object.")
  if (unsupported !== undefined) return { fn, reason: unsupported }
  const valueLoopFrames = finishLoopFrames(loopTags, [...bodyPrelude, ...loweredBody], [...entry.refs.values()], dynamicTags, valueMaps && !observesReferenceIdentity)
  if (resultShape) outputTypes.set(resultIdentity, resultShape.metadata)
  const checks = (expr: IrExpr) => [...referenceDefinedness(expr, (part) => ex.typeOf(part, outputScope), ex.resolve), expr]
  const { bodyExpr: _bodyExpr, ...original } = fn
  const voidResult = fn.returnType.kind === "prim" && fn.returnType.name === "unit"
  const input = trackKeyOrder && !observesReferenceIdentity && entryPristine ? { mapValueReads: ex.mapValueReads, orderReads: ex.orderReads } : true
  const effects = await checkedMapEffects(fn, postStateOutputs, ctx, fresh, resultShape, resultIdentity)
  return {
    fn: {
      ...original,
      isMethod: true,
      ...(valueLoopFrames ? { valueLoopFrames: true } : {}),
      params: fn.recursiveMap ? fn.params : [...fn.params, ...extraParams],
      // Unobserved aliases are arbitrary, retaining every concrete input.
      requires: fn.recursiveMap ? requires : [...referenceShapeInvariants([...entry.refs.values()], fresh, { input, aliasRelations: observesReferenceIdentity }), ...requires],
      ...insertPostconditionChecks(fn, loweredEnsures, checks, [...effects, ...preservedSnapshots(frames, loweredBody)]),
      decreases,
      body: [...(loopAllocations ? [local(allocationCounter, intType, integer(-2), true)] : []), ...bodyPrelude, ...loweredBody, ...(voidResult ? postAssignments : [])],
      hasReferenceModel: true,
      ...(resultShape ? { resultIdentity, resultIdentityType: resultShape.metadata } : {}),
      ...(postStateOutputs.length ? { postStateOutputs } : {}),
    },
  }
}
