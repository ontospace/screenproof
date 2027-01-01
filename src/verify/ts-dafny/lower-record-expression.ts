import { flatMapAsync } from "../../lang/ts/async"
import { unwrapExpr, type TsExpression } from "../ast-utils"
import { childrenOf } from "./ir-children"
import { discriminantValue } from "./lower-discriminant"
import type { ExprLowerCtx } from "./lower-expr"
import { modelRecordField, type RecordValue } from "./lower-record-field"
import { dafnySafeName } from "./lower-stmt-helpers"
import { allowUndefined, resolveTypeAlias } from "./lower-type-aliases"
import { propertyName, supportedFieldName } from "./lower-type-members"
import { modelTypeRefinements } from "./lower-type-refinements"
import { formatIrType, instDecl, internRecord, typeParamNames } from "./lower-type-shapes"
import { constLiteral } from "./lower-type-query"
import { finiteTypeValues, PRIM_BOOL, UNKNOWN_TYPE } from "./lower-types"
import { joinValueTypes } from "./lower-value-types"
import { logicalFields, owned, ownFlag, ownProperty, readOwnFlag, unowned } from "./record-own-properties"
import type { IrExpr, IrField, IrRecordProperty, IrType, IrVariant } from "./types"

export { runtimeValueType } from "./lower-record-field"

type Infer = (expr: IrExpr, ctx: ExprLowerCtx) => IrType
type Fields = { readonly args: readonly IrRecordProperty[]; readonly refine: readonly IrField[]; readonly presenceChecks: readonly IrExpr[] }
type Slot = RecordValue & { readonly owned: IrExpr }

const missing: IrExpr = { kind: "null", isUndefined: true }

/** A constructor represents the allocation in source. A spread copies field
 * values and evaluates its operand once, retaining any nested reference values. */
export const lowerRecordExpression = async (
  expr: import("../../lang/ts").ObjectLiteralExpression,
  ctx: ExprLowerCtx,
  lower: (e: TsExpression, c: ExprLowerCtx) => IrExpr | Promise<IrExpr>,
  infer: Infer
): Promise<IrExpr> => {
  const { ts, typeEnv } = ctx
  const expected = resolveTypeAlias(ctx.expectedType ?? UNKNOWN_TYPE, ctx.typeDecls)
  const target = expected.kind === "option" ? resolveTypeAlias(expected.inner, ctx.typeDecls) : expected
  const decl = instDecl(target, ctx.typeDecls)
  const problem = (reason: string): IrExpr => {
    ctx.addTrustNote({ name: expr.getText().slice(0, 40), reason, line: ctx.lineOfPos(expr.getStart()), filePath: ctx.filePath, kind: "unlowerable-expr" })
    return { kind: "record", typeName: "", fields: [] }
  }
  let visibleVariant: IrVariant | undefined
  if (decl?.kind === "datatype" && decl.tagField !== undefined) {
    const literal = expr.properties.find((p) => ts.isPropertyAssignment(p) && propertyName(ts, p.name) === decl.tagField)
    if (literal !== undefined && ts.isPropertyAssignment(literal)) {
      const tag = constLiteral(ts, unwrapExpr(ts, literal.initializer))
      if (tag !== undefined) visibleVariant = decl.variants.find((v) => v.tag === tag)
    }
  }
  const expectedFields = decl?.kind === "record" ? decl.fields : visibleVariant?.fields
  const slots = new Map<string, Slot>()
  const openSpreads: { readonly fields: ReadonlySet<string>; readonly position: number }[] = []
  const knownWrites = new Map<string, number>()
  const evaluations: { readonly name: string; readonly value: IrExpr; readonly type: IrType }[] = []
  const hasSpread = expr.properties.some(ts.isSpreadAssignment)
  const capture = (value: IrExpr, type: IrType): RecordValue => {
    const name = ctx.freshTemp?.("spProp") ?? `spProp_${evaluations.length + 1}`
    evaluations.push({ name, value, type })
    return { value: { kind: "var", name }, type }
  }
  const insert = (name: string, slot: Slot, position: number): void => {
    const prior = slots.get(name)
    if (slot.owned === owned) knownWrites.set(name, position)
    if (slot.owned === owned || !prior) {
      slots.set(name, slot)
      return
    }
    slots.set(name, {
      value: { kind: "ternary", cond: slot.owned, thenExpr: slot.value, elseExpr: prior.value },
      type: joinValueTypes(slot.type, prior.type, ctx.typeDecls),
      owned: prior.owned === owned ? owned : { kind: "binop", op: "||", left: slot.owned, right: prior.owned },
    })
  }
  let spreadType: Extract<IrType, { kind: "named" }> | undefined
  for (const [position, prop] of expr.properties.entries()) {
    if (ts.isSpreadAssignment(prop)) {
      const value = await lower(prop.expression, { ...ctx, expectedType: undefined })
      const type = resolveTypeAlias(infer(value, ctx), ctx.typeDecls)
      const payload = type.kind === "option" ? resolveTypeAlias(type.inner, ctx.typeDecls) : type
      const base = instDecl(payload, ctx.typeDecls)
      if (type.kind === "option" && type.absentOnly) {
        capture(value, type)
        continue
      }
      if (base?.kind !== "record" || payload.kind !== "named") return problem("The object spread needs a resolved record operand with known fields.")
      if (type.kind !== "option" && expr.properties.length === 1) spreadType = payload
      const receiver = capture(value, type).value
      const some: IrExpr | undefined = type.kind === "option" ? { kind: "isVariant", target: receiver, ctorName: "Some" } : undefined
      const object: IrExpr = some ? { kind: "field", target: receiver, field: "value", unwrapOption: true } : receiver
      const keys = logicalFields(base.fields)
      const operand = unwrapExpr(ts, prop.expression)
      if (!ts.isObjectLiteralExpression(operand) || operand.properties.some(ts.isSpreadAssignment)) openSpreads.push({ fields: new Set(keys.map(({ name }) => name)), position })
      for (const field of keys) {
        const flag = ownFlag(base.fields, field.name)
        const member: IrExpr = { kind: "field", target: object, field: field.name }
        const read: IrExpr = some ? { kind: "ternary", cond: some, thenExpr: member, elseExpr: missing } : member
        const hasKey = flag ? readOwnFlag(object, flag) : owned
        const owns = some ? { kind: "binop" as const, op: "&&" as const, left: some, right: hasKey } : hasKey
        const saved = capture(read, some ? allowUndefined(field.type, ctx.typeDecls) : field.type)
        insert(field.name, { ...saved, owned: owns === owned ? owned : capture(owns, PRIM_BOOL).value }, position)
      }
      continue
    }
    if (!ts.isPropertyAssignment(prop) && !ts.isShorthandPropertyAssignment(prop)) return problem("This object literal uses a property form without a record model.")
    const name = propertyName(ts, prop.name)
    if (name === undefined || !supportedFieldName(name)) return problem("The object literal property key has no sound record representation.")
    if (!hasSpread && slots.has(name)) return problem(`The object literal repeats the property "${name}".`)
    const expectedType = expectedFields?.find((f) => f.name === name)?.type
    const propCtx = { ...ctx, expectedType }
    const value = await lower(ts.isPropertyAssignment(prop) ? prop.initializer : prop.name, propCtx)
    const type = infer(value, propCtx)
    // A literal tag is compile-time constructor data. Its evaluator has no effects.
    const retain = value.kind === "string" || value.kind === "int" || value.kind === "real" || value.kind === "bool" || value.kind === "null"
    insert(name, { ...(hasSpread && !retain ? capture(value, type) : { value, type }), owned }, position)
  }

  // Dafny constructor operands follow the declaration's property order.
  // Save source-order property evaluations before a helper can change a value
  // observed by a preceding initializer.
  const linkedCall = (value: IrExpr): boolean => (value.kind === "call" && ctx.fnReturnTypes?.has(value.name) === true) || childrenOf(value).some(linkedCall)
  if (!hasSpread && [...slots.values()].some(({ value }) => linkedCall(value))) {
    for (const [name, slot] of slots) {
      const { value, type } = slot
      if (value.kind !== "int" && value.kind !== "real" && value.kind !== "string" && value.kind !== "bool" && value.kind !== "null")
        slots.set(name, { ...capture(value, type), owned: slot.owned })
    }
  }

  const constructFields = async (fields: readonly IrField[], except?: string): Promise<Fields | string> => {
    const logical = logicalFields(fields)
    const extra = [...slots.keys()].find((key) => key !== except && !logical.some((field) => field.name === key))
    if (extra !== undefined && !hasSpread) return `unexpected property "${extra}"`
    const observed = [...logical.map(({ name }) => name), ...(except === undefined ? [] : [except])]
    const openKey = observed.find((name) => openSpreads.some((spread) => spread.position > (knownWrites.get(name) ?? -1) && !spread.fields.has(name)))
    if (openKey !== undefined) return `a spread operand may have an undeclared property "${openKey}" that changes the result`
    const args: IrRecordProperty[] = []
    const refine: IrField[] = []
    const presenceChecks: IrExpr[] = []
    for (const field of fields) {
      if (field.ownKey !== undefined) {
        args.push(ownProperty(field, slots.get(field.ownKey)?.owned ?? unowned))
        continue
      }
      const supplied = slots.get(field.name)
      if (supplied === undefined && !field.optional) return `missing required property "${field.name}"`
      const fieldValue = supplied === undefined ? { value: missing, check: false } : await modelRecordField(supplied, field.type, ctx, infer)
      if (fieldValue === undefined) return `property "${field.name}" has model type ${formatIrType(supplied!.type)}, expected ${formatIrType(field.type)}`
      if (fieldValue.check) refine.push(field)
      if (!field.optional && supplied && supplied.owned !== owned) presenceChecks.push(supplied.owned)
      args.push({ name: field.name, value: fieldValue.value })
    }
    return { args, refine, presenceChecks }
  }
  const withEvaluations = (result: IrExpr): IrExpr =>
    evaluations.reduceRight<IrExpr>((body, { name, value, type }) => ({ kind: "let", name, value, ...(type.kind === "unknown" ? {} : { bindingType: type }), body }), result)
  const constructed = async (value: IrExpr, type: IrType, fields: Fields): Promise<IrExpr> => {
    if (!typeEnv || !ctx.freshTemp || !(fields.refine.length || fields.presenceChecks.length)) return withEvaluations(value)
    const name = ctx.freshTemp("spRecordCheck")
    const body: IrExpr = { kind: "var", name }
    const checks = [
      ...fields.presenceChecks,
      ...(await flatMapAsync(fields.refine, async (field) => await modelTypeRefinements({ kind: "field", target: body, field: field.name }, field.type, typeEnv, ctx.freshTemp))),
    ]
    return withEvaluations(checks.length ? { kind: "let", name, value, bindingType: type, checks, body } : value)
  }

  if (decl?.kind === "datatype" && decl.tagField !== undefined) {
    const source = slots.get(decl.tagField)
    const finite = source === undefined || typeEnv === undefined ? undefined : await finiteTypeValues(source.type, typeEnv)
    const literalTag = source === undefined ? undefined : discriminantValue(source.value)
    const tag = literalTag ?? (finite?.length === 1 ? finite[0] : undefined)
    const variant = decl.variants.find((v) => v.tag === tag)
    if (variant === undefined) return problem(`The object literal does not establish a constructor of "${decl.name}".`)
    const args = await constructFields(variant.fields, decl.tagField)
    if (typeof args === "string") return problem(`The object literal fields conflict with constructor "${variant.name}": ${args}.`)
    // Preserve checks and evaluation of computed discriminants even though
    // Dafny records their value in the constructor instead of a field.
    if (literalTag === undefined && source !== undefined && !hasSpread) capture(source.value, source.type)
    return await constructed({ kind: "datatypeCtor", ctorName: variant.name, args: args.args }, target, args)
  }

  const record = decl?.kind === "record" ? decl : spreadType === undefined ? undefined : instDecl(spreadType, ctx.typeDecls)
  if (record?.kind === "record") {
    const fields = await constructFields(record.fields)
    return typeof fields === "string"
      ? problem(`The object literal fields conflict with record "${record.name}": ${fields}.`)
      : await constructed({ kind: "record", typeName: record.name, fields: fields.args }, decl?.kind === "record" ? target : spreadType!, fields)
  }

  if (typeEnv === undefined) return problem("The object literal needs a type environment to register its fields.")
  const fields = [...slots].map(([name, field]) => ({ name, type: field.type, ...(field.owned === owned ? {} : { optional: true }) }))
  if (fields.some((field) => field.type.kind === "unknown")) return problem("Cannot determine the type of an object literal field.")
  if (new Set(fields.map((field) => dafnySafeName(field.name))).size !== fields.length) return problem("Distinct object keys map to the same Dafny field.")
  const fresh = internRecord(fields, typeEnv, typeParamNames(ts, expr))
  const inferred = instDecl(fresh, ctx.typeDecls)
  if (inferred?.kind !== "record") return problem("Cannot register the inferred record type.")
  const modeled = await constructFields(inferred.fields)
  return typeof modeled === "string"
    ? problem(`The inferred object literal cannot be constructed: ${modeled}.`)
    : await constructed({ kind: "record", typeName: inferred.name, fields: modeled.args }, fresh, modeled)
}
