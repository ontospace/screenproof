import { childrenOf } from "./ir-children"
import { checkKeyOperands, mapMetadataSlots, observeOrder, readKeySnapshot } from "./reference-key-order"
import type { ExprLowerCtx } from "./lower-expr"
import { inferExprType } from "./lower-expr-types"
import {
  absentMetadata,
  binary,
  call,
  choose,
  createReferenceShapes,
  inBounds,
  index,
  integer,
  intType,
  length,
  metadataOf,
  nullId,
  seq,
  sameView,
  slotOf,
  tagOf,
  undefinedId,
  variable,
  variant,
  type ReferenceShape,
  type Snapshot,
} from "./reference-shapes"
import type { IrExpr, IrType } from "./types"
import { unresolvedSetSpread } from "./reference-spreads"
import { referenceSearchArguments, slotSource } from "./reference-slot-search"

export interface Scope {
  readonly refs: ReadonlyMap<string, Snapshot>
  readonly types: ReadonlyMap<string, IrType>
  readonly entryOnly?: boolean
}

export const bindScope = (scope: Scope, name: string, type: IrType, reference?: Snapshot): Scope => {
  const refs = new Map(scope.refs)
  if (reference) refs.set(name, reference)
  else refs.delete(name)
  return { ...scope, refs, types: new Map(scope.types).set(name, type) }
}

type ExpressionHooks = {
  readonly ctx: ExprLowerCtx
  readonly trackKeyOrder?: boolean
  readonly primitiveTypeParams?: ReadonlySet<string>
  readonly returnType: IrType
  readonly resultName: string
  readonly entry: () => Scope
  readonly allocation: (expr: IrExpr) => IrExpr | undefined
  readonly observe: () => void
  readonly observeResult: () => void
  readonly fail: (reason: string) => void
  readonly fresh: () => string
  readonly readExternal: () => void
  readonly entryPristine: () => boolean
}
const sequenceCopies = new Set(["SeqCopy", "SeqSlice", "SeqTake", "SeqDrop", "SeqReverse"])
const sequenceConcat = new Set(["SeqAppendJs", "SeqConcat"])
const freshSequences = new Set(["StrSplit", "StrSplitMaybe", "SpWrapSlots", "SpLiteralKeys", "SeqConcat", ...sequenceCopies])
const referenceSearch = new Set(["SeqIncludes", "SeqIncludesFrom", "SeqIndexOf", "SeqIndexOfClamp", "SeqLastIndexOf", "SeqLastIndexOfAt", "SeqLastIndexOfClamp"])
const compare = new Set(["==", "!="])
const unknown = { kind: "unknown" } as const

export const referenceExpressions = (hooks: ExpressionHooks) => {
  const { ctx, returnType, resultName, allocation, fail } = hooks
  const { shapeOf, resolve, maybeUnmodeled } = createReferenceShapes(ctx.typeDecls, hooks.trackKeyOrder, hooks.primitiveTypeParams)
  let inElementMetadata = false
  const mapValueReads = new Set<string>()
  const orderReads = new Set<string>()
  const typeOf = (expr: IrExpr, scope: Scope): IrType => {
    if (expr.kind === "let" && expr.structuralView) return expr.structuralView.target
    if (expr.kind === "tupleItem") return expr.type
    if (expr.kind === "let") return typeOf(expr.body, bindScope(scope, expr.name, expr.bindingType ?? typeOf(expr.value, scope)))
    if (expr.kind === "old") return typeOf(expr.expr, hooks.entry())
    if (expr.kind === "call" && expr.name === "SeqCopy" && expr.args[0]) return typeOf(expr.args[0], scope)
    if (expr.kind === "call" && expr.returnType) return expr.returnType
    if (expr.kind === "call" && expr.name === "MapGet" && expr.args[0]) {
      const map = resolve(typeOf(expr.args[0], scope))
      if (map.kind === "map") return { kind: "option", inner: map.value }
    }
    if (expr.kind === "index") {
      const owner = resolve(typeOf(expr.target, scope))
      if (owner.kind === "seq") return owner.elem
      if (owner.kind === "tuple" && expr.index.kind === "int") return owner.elems[expr.index.value] ?? unknown
    }
    return inferExprType(expr, { ...ctx, irVarTypes: scope.types, expectedType: returnType })
  }

  const shapeFor = (expr: IrExpr, scope: Scope): ReferenceShape | undefined => shapeOf(typeOf(expr, scope))
  const checkCollectionKey = (target: IrExpr, scope: Scope): void => {
    const type = resolve(typeOf(target, scope))
    const key = type.kind === "map" && !type.objectProperties ? type.key : type.kind === "set" ? type.elem : undefined
    if (!key || !maybeUnmodeled(key)) return
    hooks.observe()
    fail(
      type.kind === "map"
        ? "A Map lookup with a reference-valued key needs key identity in the map model."
        : "A Set lookup with reference-valued elements needs element identity in the set model."
    )
  }
  const isAllocated = (expr: IrExpr, scope: Scope): boolean =>
    expr.kind === "seq" ||
    expr.kind === "seqInit" ||
    expr.kind === "tuple" ||
    expr.kind === "set" ||
    expr.kind === "map" ||
    expr.kind === "record" ||
    expr.kind === "recordUpdate" ||
    expr.kind === "datatypeCtor" ||
    (expr.kind === "call" &&
      (["MapCopy", "SpObjectKeys", "SpFromEntries", "SetCopy", "SeqToSet"].includes(expr.name) || freshSequences.has(expr.name) || /^sp(?:Filter|FlatMap)_\d+$/.test(expr.name))) ||
    (expr.kind === "binop" && expr.op === "+" && resolve(typeOf(expr, scope)).kind === "seq")

  const origin = (expr: IrExpr, scope: Scope): Snapshot["origin"] => {
    if (expr.kind === "var") return scope.refs.get(expr.name)?.origin
    if (expr.kind === "let" && expr.structuralView) return origin(expr.value, scope)
    if (expr.kind === "let") {
      const type = expr.bindingType ?? typeOf(expr.value, scope)
      const ref = scope.refs.get(expr.value.kind === "var" ? expr.value.name : "")
      return origin(expr.body, bindScope(scope, expr.name, type, ref))
    }
    if (expr.kind === "field" && expr.field === "value" && shapeFor(expr.target, scope)?.option) return origin(expr.target, scope)
    if (hooks.entryPristine() && (expr.kind === "field" || expr.kind === "index" || expr.kind === "tupleItem") && origin(expr.target, scope) === "entry") return "entry"
    if (
      hooks.entryPristine() &&
      expr.kind === "call" &&
      ["MapGet", "MapGetOption", "SeqAt", "SeqAtOption"].includes(expr.name) &&
      expr.args[0] &&
      origin(expr.args[0], scope) === "entry"
    )
      return "entry"
    if (expr.kind === "ternary") {
      const left = origin(expr.thenExpr, scope)
      return left === origin(expr.elseExpr, scope) ? left : undefined
    }
    return isAllocated(expr, scope) ? "fresh" : undefined
  }

  const collectionSearch = (expr: Extract<IrExpr, { kind: "call" }>, scope: Scope, spec: boolean): IrExpr | undefined => {
    if (expr.args.length < 2 || !referenceSearch.has(expr.name)) return undefined
    const receiver = slotSource(expr.args[0]!)
    const receiverShape = shapeFor(receiver, scope)
    const edge = receiverShape?.form.kind === "array" ? receiverShape.form.edge : undefined
    if (!edge && receiverShape?.form.kind === "array" && maybeUnmodeled(receiverShape.form.elem)) {
      hooks.observe()
      fail("Array search needs an identity shadow for reference-valued slots.")
    }
    if (!receiverShape || !edge) return undefined
    hooks.observe()
    const shadow = meta(receiver, receiverShape, scope, spec)
    const search = expr.args[1]!
    const searchShape = shapeFor(search, scope) ?? edge.shape
    const needle = search.kind === "null" ? (search.isUndefined === false ? nullId : undefinedId) : meta(search, searchShape, scope, spec)
    if (!shadow || !needle) {
      fail("Array search needs the identity of the receiver elements and the sought reference.")
      return undefined
    }
    const items = slotOf(receiverShape, shadow, edge.slot)
    const tag = search.kind === "null" ? needle : tagOf(searchShape, needle)
    const args = referenceSearchArguments(expr.name, edge.shape, items, tag, () => read(receiver, scope, spec), hooks.fresh)
    return { ...expr, args: [...args, ...expr.args.slice(2).map((arg) => read(arg, scope, spec))] }
  }

  const own = (expr: IrExpr, scope: Scope, spec: boolean): Snapshot | undefined => {
    const shape = shapeFor(expr, scope)
    const shadow = shape && meta(expr, shape, scope, spec)
    if (!shape || !shadow) return undefined
    const source = origin(expr, scope)
    return { shape, metadata: shadow, value: read(expr, scope, spec), ...(source ? { origin: source } : {}) }
  }
  const aligned = (peer: Snapshot | undefined, expected: ReferenceShape): IrExpr | undefined =>
    peer && sameView(peer.shape, expected) && (!peer.shape.option || expected.option) ? peer.metadata : undefined

  // An array copy reorders or selects the matching identity metadata entries.
  const sequenceSlots = (expr: IrExpr, shape: ReferenceShape, scope: Scope, spec: boolean): IrExpr | undefined => {
    if (shape.form.kind !== "array" || !shape.form.edge) return undefined
    const edge = shape.form.edge
    const from = (e: IrExpr) => sequenceSlots(e, shape, scope, spec)
    const source = (e: IrExpr) => {
      const snapshot = own(e, scope, spec)
      return snapshot && sameView(snapshot.shape, shape) && !snapshot.shape.option ? slotOf(shape, snapshot.metadata, edge.slot) : undefined
    }
    if (expr.kind === "seq") {
      const children = expr.elems.map((elem) => meta(elem, edge.shape, scope, spec))
      return children.every((child): child is IrExpr => child !== undefined) ? seq(children) : undefined
    }
    if (expr.kind === "seqInit") {
      const inner = bindScope(scope, expr.name, intType)
      const enclosing = inElementMetadata
      inElementMetadata = true
      const body = meta(expr.body, edge.shape, inner, spec)
      inElementMetadata = enclosing
      return body ? { ...expr, len: read(expr.len, scope, spec), guard: read(expr.guard, inner, spec), body, elemType: edge.shape.metadata } : undefined
    }
    if (expr.kind === "binop" && expr.op === "+") {
      const left = from(expr.left)
      const right = from(expr.right)
      return left && right ? binary("+", left, right) : undefined
    }
    if (expr.kind === "call" && sequenceConcat.has(expr.name) && expr.args.length === 2) {
      const left = from(expr.args[0]!)
      const right = from(expr.args[1]!)
      return left && right ? binary("+", left, right) : undefined
    }
    if (expr.kind === "call" && sequenceCopies.has(expr.name) && expr.args.length > 0) {
      const base = from(expr.args[0]!)
      return base ? call(expr.name, base, ...expr.args.slice(1).map((arg) => read(arg, scope, spec))) : undefined
    }
    if (expr.kind === "call" && expr.name === "SpWrapSlots" && expr.args[0]) return from(slotSource(expr.args[0]))
    return isAllocated(expr, scope) ? undefined : source(expr)
  }

  const meta = (expr: IrExpr, expected: ReferenceShape, scope: Scope, spec: boolean): IrExpr | undefined => {
    switch (expr.kind) {
      case "var":
        return aligned(scope.refs.get(expr.name), expected)
      case "result": {
        const shape = shapeOf(returnType)
        if (shape && sameView(shape, expected)) {
          hooks.observeResult()
          return variable(resultName)
        }
        return undefined
      }
      case "null":
        return expected.option ? absentMetadata(expected, expr.isUndefined === false ? nullId : undefinedId) : undefined
      case "old":
        return meta(expr.expr, expected, hooks.entry(), spec)
      case "ternary": {
        const a = meta(expr.thenExpr, expected, scope, spec)
        const b = meta(expr.elseExpr, expected, scope, spec)
        return a && b ? choose(read(expr.cond, scope, spec), a, b) : undefined
      }
      case "let": {
        const type = expr.bindingType ?? typeOf(expr.value, scope)
        const source = binding(expr.value, type, scope, spec)
        if (expr.structuralView) {
          if (!source || source.shape.option || source.shape.form.kind !== "record" || expected.form.kind !== "record") return undefined
          const edges = source.shape.form.edges
          const slots = expected.form.edges.map((edge) => {
            const found = edges.find((from) => from.field === edge.field && sameView(from.shape, edge.shape))
            return found ? slotOf(source.shape, source.metadata, found.slot) : undefined
          })
          return slots.every((slot): slot is IrExpr => slot !== undefined) ? metadataOf(expected, tagOf(source.shape, source.metadata), slots) : undefined
        }
        const bound = bindScope(scope, expr.name, type, source ? { ...source, value: variable(expr.name) } : undefined)
        const shadow = meta(expr.body, expected, bound, spec)
        const checks = expr.checks?.map((check) => read(check, bound, true))
        return shadow ? { ...expr, value: read(expr.value, scope, spec), ...(checks ? { checks } : {}), body: shadow } : undefined
      }
      case "field": {
        const from = own(expr.target, scope, spec)
        if (!from) return undefined
        if (from.shape.option && expr.field === "value") return sameView(from.shape, expected) ? from.metadata : undefined
        if ((from.shape.form.kind !== "record" && from.shape.form.kind !== "discriminated") || from.shape.option) return undefined
        const form = from.shape.form
        const edge = form.edges.find((prop) => prop.field === expr.field && sameView(prop.shape, expected))
        if (!edge) return undefined
        const shadow = slotOf(from.shape, from.metadata, edge.slot)
        // Keep the destructor's definedness check even when a comparison
        // observes only the shadow slot and would otherwise erase the read.
        if (form.kind === "discriminated" && form.edges.some((candidate) => candidate.slot === edge.slot && candidate.constructors.length < form.variants.length)) {
          return { kind: "let", name: hooks.fresh(), value: read(expr, scope, spec), body: shadow }
        }
        return shadow
      }
      case "tupleItem":
      case "index": {
        const from = own(expr.target, scope, spec)
        if (!from || from.shape.option) return undefined
        const form = from.shape.form
        if (form.kind === "array" && form.edge && expr.kind === "index" && sameView(form.edge.shape, expected)) {
          return index(slotOf(from.shape, from.metadata, form.edge.slot), read(expr.index, scope, spec))
        }
        if (form.kind === "map" && form.edge && expr.kind === "index" && sameView(form.edge.shape, expected)) {
          mapValueReads.add(from.shape.key)
          return index(slotOf(from.shape, from.metadata, form.edge.slot), read(expr.index, scope, spec))
        }
        const pos = expr.kind === "tupleItem" ? expr.position : expr.index.kind === "int" ? expr.index.value : undefined
        const edge = form.kind === "tuple" ? form.edges.find((candidate) => candidate.position === pos && sameView(candidate.shape, expected)) : undefined
        return edge ? slotOf(from.shape, from.metadata, edge.slot) : undefined
      }
      case "call": {
        if ((expr.name === "Some" || expr.name === "SpReadSlot") && expr.args.length === 1) return meta(expr.args[0]!, expected, scope, spec)
        if (expr.name === "OptionGetOr" && expr.args.length === 2) {
          const first = own(expr.args[0]!, scope, spec)
          const fallback = meta(expr.args[1]!, expected, scope, spec)
          if (!first?.shape.option || !sameView(first.shape, expected) || !fallback) return undefined
          return choose(variant(first.value, "Some"), first.metadata, fallback)
        }
        if ((expr.name === "SeqAt" || expr.name === "SeqAtOption") && expr.args.length === 2 && expected.option) {
          const first = own(slotSource(expr.args[0]!), scope, spec)
          const idx = read(expr.args[1]!, scope, spec)
          if (!first || first.shape.form.kind !== "array" || !first.shape.form.edge || first.shape.option) return undefined
          const edge = first.shape.form.edge
          if (!sameView(edge.shape, expected) || (edge.shape.option !== undefined) !== (expr.name === "SeqAtOption")) return undefined
          const relative = choose(binary("<", idx, integer(0)), binary("+", length(first.value), idx), idx)
          return choose(inBounds(first.value, relative), index(slotOf(first.shape, first.metadata, edge.slot), relative), absentMetadata(expected, undefinedId))
        }
        if ((expr.name === "MapGet" || expr.name === "MapGetOption") && expr.args.length === 2 && expected.option) {
          const owner = own(expr.args[0]!, scope, spec)
          if (!owner || owner.shape.option || owner.shape.form.kind !== "map") return undefined
          mapValueReads.add(owner.shape.key)
          const edge = owner.shape.form.edge
          if (!edge || !sameView(edge.shape, expected) || (edge.shape.option !== undefined) !== (expr.name === "MapGetOption")) return undefined
          const key = read(expr.args[1]!, scope, spec)
          const items = slotOf(owner.shape, owner.metadata, edge.slot)
          return choose(binary("in", key, owner.value), index(items, key), absentMetadata(expected, undefinedId))
        }
        break
      }
      default:
        break
    }
    if (!isAllocated(expr, scope)) return undefined
    if (inElementMetadata) return undefined
    const type = shapeFor(expr, scope)
    if (type && !sameView(type, expected)) return undefined
    const form = expected.form
    let children: (IrExpr | undefined)[] = []
    if (form.kind === "array" && form.edge) children = [sequenceSlots(expr, expected, scope, spec)]
    if (form.kind === "map") {
      const owner = observeOrder((arg) => own(arg, scope, spec), orderReads)
      const slots = mapMetadataSlots(
        expr,
        expected,
        owner,
        (arg) => read(arg, scope, spec),
        (arg, shape) => meta(arg, shape, scope, spec)
      )
      if (!slots) return undefined
      children = slots
    }
    if (form.kind === "tuple" && form.edges.length) {
      children = form.edges.map((edge) => (expr.kind === "tuple" && expr.elems[edge.position] ? meta(expr.elems[edge.position]!, edge.shape, scope, spec) : undefined))
    }
    if (form.kind === "record" && form.edges.length) {
      if (expr.kind === "record") {
        children = form.edges.map((edge) => {
          const member = expr.fields.find((f) => f.name === edge.field)
          return member ? meta(member.value, edge.shape, scope, spec) : undefined
        })
      } else if (expr.kind === "recordUpdate") {
        const base = own(expr.base, scope, spec)
        children = form.edges.map((edge) => {
          const member = expr.updates.find((f) => f.name === edge.field)
          return member ? meta(member.value, edge.shape, scope, spec) : base && sameView(base.shape, expected) ? slotOf(base.shape, base.metadata, edge.slot) : undefined
        })
      } else return undefined
    }
    if (form.kind === "discriminated" && form.edges.length) {
      if (expr.kind !== "datatypeCtor") return undefined
      children = form.edges.map((edge) => {
        if (!edge.constructors.includes(expr.ctorName)) return absentMetadata(edge.shape, undefinedId)
        const member = expr.args.find(({ name }) => name === edge.field)
        return member && meta(member.value, edge.shape, scope, spec)
      })
    }
    if (!children.every((child): child is IrExpr => child !== undefined)) return undefined
    const tag = allocation(expr)
    return tag ? metadataOf(expected, tag, children) : undefined
  }

  const read = (expr: IrExpr, scope: Scope, spec: boolean): IrExpr => {
    const from = (arg: IrExpr): IrExpr => read(arg, scope, spec)
    switch (expr.kind) {
      case "var":
        if (!scope.entryOnly && !scope.types.has(expr.name) && ctx.constTypes?.has(expr.name) && shapeFor(expr, scope)) hooks.readExternal()
        return scope.refs.get(expr.name)?.value ?? expr
      case "binop": {
        const left = from(expr.left)
        const right = from(expr.right)
        if (expr.op === "in" || expr.op === "!in") checkCollectionKey(expr.right, scope)
        const mathSeq = spec && expr.strict !== true && [expr.left, expr.right].some((part) => part.kind === "seq" || part.kind === "set")
        if (compare.has(expr.op) && !mathSeq) {
          const l = shapeFor(expr.left, scope)
          const r = shapeFor(expr.right, scope)
          if (l || r || isAllocated(expr.left, scope) || isAllocated(expr.right, scope)) {
            const ls = l ?? (isAllocated(expr.left, scope) ? r : undefined)
            const rs = r ?? (isAllocated(expr.right, scope) ? l : undefined)
            const a = ls ? meta(expr.left, ls, scope, spec) : undefined
            const b = rs ? meta(expr.right, rs, scope, spec) : undefined
            const compareTags = (x: IrExpr, y: IrExpr) => checkKeyOperands(left, right, binary(expr.op, x, y), hooks.fresh)
            if (ls && rs && a && b) {
              hooks.observe()
              return compareTags(tagOf(ls, a), tagOf(rs, b))
            }
            if (expr.left.kind === "null" && rs && b) {
              hooks.observe()
              return compareTags(expr.left.isUndefined === false ? nullId : undefinedId, tagOf(rs, b))
            }
            if (expr.right.kind === "null" && ls && a) {
              hooks.observe()
              return compareTags(tagOf(ls, a), expr.right.isUndefined === false ? nullId : undefinedId)
            }
            if (expr.left.kind !== "null" && expr.right.kind !== "null") {
              hooks.observe()
              fail("Cannot resolve the JavaScript identity of both references in an equality comparison.")
            }
          }
        }
        return { ...expr, left, right }
      }
      case "old":
        return read(expr.expr, hooks.entry(), spec)
      case "unop":
        return { ...expr, expr: from(expr.expr) }
      case "ternary":
        return { ...expr, cond: from(expr.cond), thenExpr: from(expr.thenExpr), elseExpr: from(expr.elseExpr) }
      case "let": {
        const value = from(expr.value)
        const type = expr.bindingType ?? typeOf(expr.value, scope)
        const ref = binding(expr.value, type, scope, spec)
        const inner = bindScope(scope, expr.name, type, ref ? { ...ref, value: variable(expr.name) } : undefined)
        const checks = expr.checks?.map((check) => read(check, inner, true))
        return { ...expr, value, ...(checks ? { checks } : {}), body: read(expr.body, inner, spec) }
      }
      case "tupleItem":
      case "len":
      case "field":
      case "isVariant":
        return { ...expr, target: from(expr.target) }
      case "index":
        return { ...expr, target: from(expr.target), index: from(expr.index) }
      case "seqInit": {
        const inner = bindScope(scope, expr.name, intType)
        return { ...expr, len: from(expr.len), guard: read(expr.guard, inner, spec), body: read(expr.body, inner, spec) }
      }
      case "call": {
        if (expr.name === "SpObjectKeys") {
          const owner = observeOrder((arg) => own(arg, scope, spec), orderReads)
          return readKeySnapshot(expr, owner, from, fail)
        }
        const unresolved = unresolvedSetSpread(expr.name)
        if (unresolved) {
          hooks.observe()
          fail(unresolved)
          return expr
        }
        if (expr.name === "JsSameValue" && expr.args.length === 2 && expr.args.some((arg) => shapeFor(arg, scope) !== undefined)) {
          return read({ kind: "binop", op: "==", strict: true, left: expr.args[0]!, right: expr.args[1]! }, scope, spec)
        }
        if ((expr.name === "MapGet" || expr.name === "MapGetOption") && expr.args[0]) checkCollectionKey(expr.args[0], scope)
        return collectionSearch(expr, scope, spec) ?? { ...expr, args: expr.args.map(from) }
      }
      case "quant":
        return {
          ...expr,
          body: read(
            expr.body,
            expr.vars.reduce((inner, local) => bindScope(inner, local.name, local.type ?? unknown), scope),
            spec
          ),
        }
      case "seq":
      case "set":
      case "tuple":
        return { ...expr, elems: expr.elems.map(from) }
      case "map":
        return { ...expr, entries: expr.entries.map((entry) => ({ key: from(entry.key), value: from(entry.value) })) }
      case "record":
        return { ...expr, fields: expr.fields.map((member) => ({ ...member, value: from(member.value) })) }
      case "recordUpdate":
        return { ...expr, base: from(expr.base), updates: expr.updates.map((member) => ({ ...member, value: from(member.value) })) }
      case "datatypeCtor":
        return { ...expr, args: expr.args.map((arg) => ({ ...arg, value: from(arg.value) })) }
      case "raw":
        if (
          expr.code.match(/\b[A-Za-z_][A-Za-z0-9_]*\b/g)?.some((name) => {
            const view = scope.refs.get(name)
            return view && (view.value.kind !== "var" || view.value.name !== name)
          })
        )
          fail("Opaque emitted code observes a potentially changed reference.")
        return expr
      default:
        return expr
    }
  }

  const binding = (value: IrExpr, type: IrType, scope: Scope, spec: boolean): Snapshot | undefined => {
    const shape = shapeOf(type)
    if (!shape) return undefined
    const metadata = meta(value, shape, scope, spec)
    if (!metadata) return undefined
    const source = origin(value, scope)
    return { shape, metadata, value: read(value, scope, spec), ...(source ? { origin: source } : {}) }
  }

  const concealedReference = (expr: IrExpr, scope: Scope): boolean =>
    shapeFor(expr, scope) !== undefined ||
    isAllocated(expr, scope) ||
    ((expr.kind === "ternary" || (expr.kind === "call" && expr.name === "Some")) && childrenOf(expr).some((arg) => concealedReference(arg, scope)))

  return { typeOf, shapeOf, shapeFor, resolve, origin, own, meta, read, sequenceSlots, concealedReference, maybeUnmodeled, mapValueReads, orderReads }
}
