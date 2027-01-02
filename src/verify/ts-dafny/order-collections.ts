import { mapAsync } from "../../lang/ts/async"
import { collectionKey } from "./order-map-keys"
import { numericOperand, optionalOperand } from "./order-option"
import { instDecl, typeKey } from "./lower-type-shapes"
import { PRIM_BOOL, PRIM_INT, PRIM_STRING } from "./lower-types"
import { bin, cannotEncode, NUMBER_ORDER_NAN, term, type Form, type Term } from "./number-order"
import { readDiscriminant } from "./lower-discriminant"
import { checkedInputViews } from "./reference-last-use"
import type { IrBinOp, IrExpr, IrStmt, IrType, IrTypeDecl } from "./types"

export interface NumericContext {
  readonly recordReads: Set<string>
  readonly decls: ReadonlyMap<string, IrTypeDecl>
  readonly fp: boolean
  readonly signedZero?: boolean
  readonly base: (t?: IrType) => IrType | undefined
  readonly physical: (t?: IrType) => Form
  readonly select: (t: IrType, v: Term) => IrExpr
  readonly value: (e: IrExpr, expected?: IrType) => Promise<Term>
  readonly index: (value: Term) => IrExpr
}

const fieldType = (ctx: NumericContext, owner: IrType | undefined, key: string, unwrap = false): IrType => {
  const type = ctx.base(owner)
  if (!type) return cannotEncode()
  if ((unwrap || key === "value") && type.kind === "option") return type.inner
  if (type.kind === "map") {
    if (key === "Keys") return { kind: "set", elem: type.key }
    if (key === "Values") return { kind: "set", elem: type.value }
  }
  const d = instDecl(type, ctx.decls)
  if (d?.kind === "record") return d.fields.find((f) => f.name === key)?.type ?? cannotEncode()
  if (d?.kind === "datatype") {
    const types = d.variants.flatMap((v) => v.fields.filter((f) => f.name === key).map((f) => f.type))
    if (new Set(types.map(typeKey)).size === 1) return types[0]!
  }
  return cannotEncode()
}

const aggregate = (item: Term): IrExpr => (item.form === "other" ? item.expr : cannotEncode())
type Composite = Extract<IrExpr, { kind: "field" | "record" | "recordUpdate" | "datatypeCtor" | "tuple" | "seq" | "set" | "map" | "tupleItem" | "index" | "indexUpdate" }>
export const aggregateValue = async (e: Composite, expected: IrType | undefined, ctx: NumericContext): Promise<Term> => {
  const { base, physical, select, value, index } = ctx
  const hint = base(expected)
  const component = async (t: IrType, v: IrExpr) => select(t, await value(v, t))
  switch (e.kind) {
    case "field": {
      const target = await value(e.target)
      const owner = base(target.type)
      const tag = owner && readDiscriminant(e.target, e.field, owner, ctx.decls)
      if (tag) return await value(tag)
      const t = fieldType(ctx, target.type, e.field, e.unwrapOption)
      return term({ ...e, target: aggregate(target) }, physical(t), t)
    }
    case "record": {
      const t: IrType = hint?.kind === "named" && hint.name === e.typeName ? hint : { kind: "named", name: e.typeName }
      const fields = await mapAsync(e.fields, async (f) => ({ ...f, value: await component(fieldType(ctx, t, f.name), f.value) }))
      return term({ ...e, fields }, "other", t)
    }
    case "datatypeCtor": {
      const candidates = hint?.kind === "named" ? [instDecl(hint, ctx.decls)] : ctx.decls.values()
      for (const d of candidates) {
        if (d?.kind !== "datatype") continue
        const variant = d.variants.find((v) => v.name === e.ctorName)
        if (!variant) continue
        const args = await mapAsync(e.args, async (field, i) => {
          const t = variant.fields[i]
          if (!t || field.name !== t.name) return cannotEncode()
          return { ...field, value: await component(t.type, field.value) }
        })
        return term({ ...e, args }, "other", hint ?? { kind: "named", name: d.name })
      }
      return cannotEncode()
    }
    case "recordUpdate": {
      const item = await value(e.base)
      const updates = await mapAsync(e.updates, async (f) => ({ ...f, value: await component(fieldType(ctx, item.type, f.name), f.value) }))
      return term({ ...e, base: aggregate(item), updates }, "other", item.type)
    }
    case "seq":
    case "set": {
      const elem = hint?.kind === e.kind ? hint.elem : e.elems[0] ? (await value(e.elems[0])).type : undefined
      if (!elem && e.elems.length > 0) return cannotEncode()
      return term(
        { ...e, elems: await mapAsync(e.elems, async (x) => (e.kind === "set" ? collectionKey(elem!, await value(x, elem), ctx) : await component(elem!, x))) },
        "other",
        elem ? { kind: e.kind, elem } : undefined
      )
    }
    case "map": {
      const t = hint?.kind === "map" ? hint : undefined
      if (!t) return e.entries.length ? cannotEncode() : term(e)
      return term(
        {
          ...e,
          entries: await mapAsync(e.entries, async ({ key, value: v }) => ({ key: collectionKey(t.key, await value(key, t.key), ctx), value: await component(t.value, v) })),
        },
        "other",
        t
      )
    }
    case "tuple": {
      const types = await mapAsync(e.elems, async (item, i) => (hint?.kind === "tuple" ? hint.elems[i] : undefined) ?? (await value(item)).type ?? cannotEncode())
      return term({ ...e, elems: await mapAsync(e.elems, async (item, i) => await component(types[i]!, item)) }, "other", { kind: "tuple", elems: types })
    }
    case "tupleItem": {
      const target = await value(e.target)
      return term({ ...e, target: aggregate(target) }, physical(e.type), e.type)
    }
    case "indexUpdate":
    case "index": {
      const target = await value(e.target)
      const t = base(target.type)
      if (t?.kind === "map" && t.objectProperties) ctx.recordReads.add(typeKey(t))
      const elem =
        t?.kind === "seq"
          ? t.elem
          : t?.kind === "map"
            ? t.value
            : t?.kind === "prim" && t.name === "string"
              ? PRIM_STRING
              : t?.kind === "tuple" && e.index.kind === "int"
                ? t.elems[e.index.value]
                : undefined
      if (!elem) return cannotEncode()
      const key = t?.kind === "map" ? collectionKey(t.key, await value(e.index, t.key), ctx) : index(await value(e.index))
      return e.kind === "index"
        ? term({ ...e, target: aggregate(target), index: key }, physical(elem), elem)
        : term({ ...e, target: aggregate(target), index: key, value: await component(elem, e.value) }, "other", t)
    }
  }
}

type Call = Extract<IrExpr, { kind: "call" }>
export const aggregateCall = (e: Call, args: readonly Term[], ctx: NumericContext): Term | undefined => {
  const [subject, key, from] = args
  const t = ctx.base(subject?.type)
  if (e.returnType && ["SpKeySnapshot", "SpObjectKeys", "SpLiteralKeys", "SpFromEntries", "SpInsertKey", "SpDeleteKey"].includes(e.name)) {
    return term({ ...e, args: args.map(aggregate) }, "other", e.returnType)
  }
  if (
    subject &&
    e.returnType &&
    (["SpReadSlot", "SpReadSlots", "SpWrapSlots", "SpJoinSeparator", "StrSplitMaybe"].includes(e.name) || (e.name === "Some" && subject.expr.kind === "null"))
  ) {
    return term({ ...e, args: args.map(aggregate) }, "other", e.returnType)
  }
  if (!subject || !key) return
  if ((e.name === "MapGet" || e.name === "MapGetOption") && t?.kind === "map") {
    return term({ ...e, args: [subject.expr, collectionKey(t.key, key, ctx)] }, "other", e.returnType ?? { kind: "option", inner: t.value, absence: "undefined" })
  }
  if (t?.kind !== "seq") return
  if (e.name === "StrJoinSlots") return term({ ...e, args: [subject.expr, key.expr] }, "other", PRIM_STRING)
  if ((e.name === "SeqAt" || e.name === "SeqAtOption") && args.length === 2) {
    return term({ ...e, args: [subject.expr, ctx.index(key)] }, "other", e.returnType ?? { kind: "option", inner: t.elem, absence: "undefined" })
  }
  const includes = e.name === "SeqIncludes" || e.name === "SeqIncludesFrom"
  const lookup = ["SeqIndexOf", "SeqIndexOfClamp", "SeqLastIndexOf", "SeqLastIndexOfClamp"].includes(e.name)
  if (!includes && !lookup) return
  const element = ctx.select(t.elem, key)
  // The order code divided towards zero by 2^64 agrees with
  // ToIntegerOrInfinity for array search. The NaN sentinel truncates to 0
  // and the two infinities truncate beyond either end of every JS array.
  const offset: IrExpr | undefined = !from ? undefined : from.form === "rank" && !ctx.fp ? { kind: "call", name: "SpUtf16OrderTrunc", args: [from.expr] } : ctx.index(from)
  const call = { ...e, args: [subject.expr, element, ...(offset ? [offset] : [])] }
  const elem = ctx.base(t.elem)
  let payload = element
  let type = elem
  let present: IrExpr | undefined
  const aliases = new Set<string>()
  while (type?.kind === "option") {
    const guard: IrExpr = { kind: "isVariant", target: payload, ctorName: "Some" }
    present = present ? bin("&&", present, guard) : guard
    payload = { kind: "field", target: payload, field: "value", unwrapOption: true }
    if (type.inner.kind === "named") {
      if (aliases.has(type.inner.name)) return cannotEncode()
      aliases.add(type.inner.name)
    }
    type = ctx.base(type.inner)
  }
  if (ctx.physical(type) !== "rank") return term(call, includes ? "other" : "integer", includes ? PRIM_BOOL : PRIM_INT)
  // NaN is a match under SameValueZero (includes) but never under
  // strict equality (indexOf). The order encoding canonicalizes ±0.
  if (ctx.fp || ctx.signedZero) return cannotEncode()
  if (includes) return term(call, "other", PRIM_BOOL)
  const isNaN = bin("==", payload, { kind: "int", value: Number(NUMBER_ORDER_NAN), raw: NUMBER_ORDER_NAN.toString() })
  const nan = present ? bin("&&", present, isNaN) : isNaN
  // JS still evaluates the receiver and fromIndex when the needle is NaN.
  const miss: IrExpr = { kind: "let", name: "spObservedSearch", value: call, body: { kind: "int", value: -1 } }
  return term({ kind: "ternary", cond: nan, thenExpr: miss, elseExpr: call }, "integer", PRIM_INT)
}

/** JS numeric relational comparison. ToNumber(undefined) is NaN, so
 * absence makes the comparison false. Null instead converts to +0.
 * Compare payloads in the actual carrier (ordered encoding or Float64). */
export const compareOptionalNumbers = (
  op: IrBinOp,
  left: Term,
  right: Term,
  ctx: NumericContext,
  compare: (op: IrBinOp, a: Term, b: Term) => Term,
  constant: (n: number) => Term
): Term | undefined => {
  if (!["<", ">", "<=", ">="].includes(op)) return undefined
  const l = numericOperand(left, ctx, constant)
  const r = numericOperand(right, ctx, constant)
  return l === left && r === right ? undefined : compare(op, l, r)
}

/** A sparse numeric slot carries an Option. Compare its payload using the
 * source equality operation. Datatype equality alone makes NaN reflexive,
 * and an eager .value lookup would misclassify holes as invalid accesses. */
export const optionalNumericEquality = (left: Term, right: Term, ctx: NumericContext, strict: boolean, equal: (l: Term, r: Term) => Term): Term | undefined => {
  const l = optionalOperand(left, ctx)
  const r = optionalOperand(right, ctx)
  if (!l && !r) return undefined
  if (!l && left.form !== "rank" && left.form !== "integer") return undefined
  if (!r && right.form !== "rank" && right.form !== "integer") return undefined
  let present = equal(l?.payload ?? left, r?.payload ?? right).expr
  if (l) present = bin("&&", l.test("Some"), present)
  if (r) present = bin("&&", r.test("Some"), present)
  if (!l || !r) {
    // A missing operand cannot equal a number, but JS still evaluates both.
    const other = l ? right : left
    const absent: IrExpr = { kind: "let", name: "spObservedOperand", value: other.expr, body: { kind: "bool", value: false } }
    return term({ kind: "ternary", cond: (l ?? r)!.test("Some"), thenExpr: equal(l?.payload ?? left, r?.payload ?? right).expr, elseExpr: absent }, "other", PRIM_BOOL)
  }
  const absent = strict
    ? bin("||", bin("&&", l.test("None"), r.test("None")), bin("&&", l.test("Null"), r.test("Null")))
    : bin("&&", { kind: "unop", op: "!", expr: l.test("Some") }, { kind: "unop", op: "!", expr: r.test("Some") })
  return term(bin("||", absent, present), "other", PRIM_BOOL)
}

/** The logical sequence sort also contains lengths unavailable to a JS
 * caller. Apply the same input domain to a bound variable and a parameter.
 * This keeps quantified calls to length-sensitive helpers well-formed. */
export const runtimeLengthBound = (name: string, type: IrType | undefined, context: NumericContext, recordReads?: ReadonlySet<string>): IrExpr[] => {
  const int = (value: number): IrExpr => ({ kind: "int", value })
  const bound = (target: IrExpr, limit: number): IrExpr => bin("<=", { kind: "len", target }, int(limit))
  let serial = 0
  const visit = (target: IrExpr, child: IrType, path: ReadonlySet<string>, arraysOnly = false): IrExpr[] => {
    if (child.kind === "named" && path.has(child.name)) return []
    const nested = child.kind === "named" ? new Set([...path, child.name]) : path
    const t = context.base(child)
    if (t?.kind === "prim" && t.name === "string" && !arraysOnly) return [bound(target, Number.MAX_SAFE_INTEGER)]
    if (t?.kind === "option") {
      const guard: IrExpr = { kind: "isVariant", target, ctorName: "Some" }
      return visit({ kind: "field", target, field: "value", unwrapOption: true }, t.inner, nested, arraysOnly).map((fact) => bin("==>", guard, fact))
    }
    if (t?.kind === "seq") {
      // Every present nested array has the same ECMAScript length
      // domain as a top-level argument. No slot is assumed to exist.
      const key = `${name}_spIndex${++serial}`
      const index: IrExpr = { kind: "var", name: key }
      const guard = bin("&&", bin("<=", int(0), index), bin("<", index, { kind: "len", target }))
      const facts = visit({ kind: "index", target, index }, t.elem, nested, arraysOnly)
      return [
        bound(target, 0xffffffff),
        ...facts.map((fact): IrExpr => ({
          kind: "quant",
          quantifier: "forall",
          vars: [{ name: key, type: PRIM_INT }],
          body: bin("==>", guard, fact),
        })),
      ]
    }
    if (t?.kind === "map" && t.objectProperties && recordReads?.has(typeKey(t))) {
      // Bind array lengths to the ECMAScript domain under own dictionary
      // keys. Leave string lengths below the dictionary unconstrained to
      // avoid quantifying over every entry of arrays of text.
      const keyType = context.base(t.key)
      if (keyType?.kind !== "prim" || keyType.name !== "string") return []
      const key = `${name}_spKey${++serial}`
      const index: IrExpr = { kind: "var", name: key }
      const facts = visit({ kind: "index", target, index }, t.value, nested, true)
      if (!facts.length) return []
      return [
        {
          kind: "quant",
          quantifier: "forall",
          vars: [{ name: key, type: PRIM_STRING }],
          body: bin(
            "==>",
            bin("in", index, target),
            facts.reduce((a, b) => bin("&&", a, b))
          ),
        },
      ]
    }
    if (t?.kind === "tuple") return t.elems.flatMap((elem, position) => visit({ kind: "tupleItem", target, position, type: elem }, elem, nested, arraysOnly))
    if (t?.kind === "named" && !path.has(t.name)) {
      const decl = instDecl(t, context.decls)
      const next = new Set([...nested, t.name])
      if (decl?.kind === "record") return decl.fields.flatMap((field) => visit({ kind: "field", target, field: field.name }, field.type, next, arraysOnly))
    }
    return []
  }
  const root: IrExpr = { kind: "var", name }
  return type ? visit(root, type, new Set()) : []
}

// A record passed to another checked method after leaving a loop must
// still meet that method's length domain. Prove the bounds as invariants
// on carried arguments, excluding temporaries declared inside the body.
export const carriedRecordBounds = (body: readonly IrStmt[], vars: ReadonlyMap<string, { readonly type?: IrType }>, context: NumericContext) =>
  [...checkedInputViews(body)].flatMap((name) => {
    const type = context.base(vars.get(name)?.type)
    if (type?.kind !== "named" || context.decls.get(type.name)?.kind !== "record") return []
    return runtimeLengthBound(name, type, context)
  })

export const boundQuantifier = (e: Extract<IrExpr, { kind: "quant" }>, body: IrExpr, context: NumericContext): Extract<IrExpr, { kind: "quant" }> => {
  const op = e.quantifier === "forall" ? "==>" : "&&"
  const bounds = e.vars.flatMap((v) => runtimeLengthBound(v.name, context.base(v.type), context))
  return { ...e, body: bounds.reduceRight((term, bound) => bin(op, bound, term), body) }
}
