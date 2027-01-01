import { mapAsync } from "../../lang/ts/async"
import type { ExprLowerCtx } from "./lower-expr"
import type { TsExpression } from "../ast-utils"
import { inferExprType } from "./lower-expr-types"
import { fieldCarriersFit } from "./lower-record-field"
import { typeCovers } from "./lower-type-compatibility"
import { instDecl, typeKey } from "./lower-type-shapes"
import { substituteType } from "./lower-type-aliases"
import { lowerTypeNode, resolveTypeAlias } from "./lower-types"
import { projectUtf16Value } from "./lower-utf16"
import { liftReferenceOption } from "./reference-targets"
import { callTypeBindings } from "./reference-call-types"
import type { ModuleValue } from "./module-context"
import { logicalFields, owned, ownFlag, ownProperty, readOwnFlag } from "./record-own-properties"
import type { IrExpr, IrRecordProperty, IrType } from "./types"

/** A structural view is not an allocation. Bind the argument once so the
 * reference model can project both fields and their identity metadata. */
export const asRecordView = async (arg: IrExpr, expected: IrType | undefined, ctx: ExprLowerCtx): Promise<IrExpr> => {
  if (!expected || !ctx.typeEnv || !ctx.freshTemp) return arg
  const target = resolveTypeAlias(expected, ctx.typeDecls)
  if (target.kind !== "named") return arg
  const source = inferExprType(arg, ctx)
  if (typeKey(resolveTypeAlias(source, ctx.typeDecls)) === typeKey(target)) return arg
  const decl = instDecl(target, ctx.typeDecls)
  const actual = instDecl(source, ctx.typeDecls)
  if (decl?.kind !== "record" || actual?.kind !== "record" || !(await typeCovers(source, target, ctx.typeEnv))) return arg
  const name = ctx.freshTemp("spView")
  const fields = logicalFields(decl.fields).map((f) => f.name)
  const read: IrExpr = { kind: "var", name }
  const members: IrRecordProperty[] = []
  for (const field of decl.fields) {
    if (field.ownKey !== undefined) {
      const flag = ownFlag(actual.fields, field.ownKey)
      members.push(ownProperty(field, flag ? readOwnFlag(read, flag) : owned))
      continue
    }
    const actualField = actual.fields.find((member) => member.ownKey === undefined && member.name === field.name)
    // Extra keys may be hidden by a structural source type. A missing field
    // in that type cannot establish the JavaScript property is absent.
    if (!actualField) return arg
    const targetType = resolveTypeAlias(field.type, ctx.typeDecls)
    const sourceType = resolveTypeAlias(actualField.type, ctx.typeDecls)
    const lift = targetType.kind === "option" && sourceType.kind !== "option"
    if (!fieldCarriersFit(sourceType, lift ? targetType.inner : targetType, ctx.typeEnv.decls)) return arg
    const selected: IrExpr = { kind: "field", target: read, field: field.name }
    members.push({ name: field.name, value: lift ? { kind: "call", name: "Some", args: [selected] } : selected })
  }
  return {
    kind: "let",
    name,
    value: arg,
    structuralView: { source, target, fields },
    body: { kind: "record", typeName: target.name, fields: members },
  }
}

/** Project the present payload of an Option while preserving both absence tags. */
export const projectCallArgument = async (arg: IrExpr, type: IrType, ctx: ExprLowerCtx): Promise<IrExpr> => {
  const expected = resolveTypeAlias(type, ctx.typeDecls, true)
  const actual = resolveTypeAlias(inferExprType(arg, ctx), ctx.typeDecls, true)
  const project = async (value: IrExpr, target: IrType, context: ExprLowerCtx) => projectUtf16Value(await asRecordView(value, target, context), target, context)
  if (expected.kind !== "option") return await project(arg, expected, ctx)
  if (actual.kind !== "option") return liftReferenceOption(await project(arg, expected.inner, ctx), type, ctx)
  if (actual.absentOnly || typeKey(resolveTypeAlias(actual.inner, ctx.typeDecls)) === typeKey(resolveTypeAlias(expected.inner, ctx.typeDecls))) return arg
  if (!ctx.freshTemp) return arg
  const name = ctx.freshTemp("spCallOption")
  const owner: IrExpr = { kind: "var", name }
  const context = { ...ctx, irVarTypes: new Map(ctx.irVarTypes).set(name, actual) }
  const value = await project({ kind: "field", target: owner, field: "value", unwrapOption: true }, expected.inner, context)
  return {
    kind: "let",
    name,
    bindingType: actual,
    value: arg,
    body: {
      kind: "ternary",
      cond: { kind: "isVariant", target: owner, ctorName: "Some" },
      thenExpr: { kind: "call", name: "Some", args: [value] },
      elseExpr: {
        kind: "ternary",
        cond: { kind: "isVariant", target: owner, ctorName: "Null" },
        thenExpr: { kind: "null", isUndefined: false },
        elseExpr: { kind: "null", isUndefined: true },
      },
    },
  }
}

const withOptionalArguments = (ref: Extract<ModuleValue, { kind: "function" }>, args: readonly IrExpr[]): readonly IrExpr[] => {
  const missing = ref.optional?.slice(args.length)
  return missing?.length && missing.every(Boolean) ? [...args, ...missing.map((): IrExpr => ({ kind: "null", isUndefined: true }))] : args
}

export const lowerBoundCall = async (ref: ModuleValue, args: readonly IrExpr[], ctx: ExprLowerCtx, explicit?: readonly IrType[]): Promise<IrExpr | undefined> => {
  if (ref.kind !== "function") return undefined
  const supplied = withOptionalArguments(ref, args)
  const typeParams = ref.typeParameters ?? []
  const bindings = typeParams.length
    ? callTypeBindings(
        typeParams,
        ref.parameters,
        supplied.map((arg) => inferExprType(arg, ctx)),
        ctx.typeDecls,
        explicit
      )
    : undefined
  const typeArguments = bindings ? typeParams.map((name) => bindings.get(name)!) : explicit
  const parameters = bindings ? ref.parameters.map((parameter) => substituteType(parameter, bindings)) : ref.parameters
  return {
    kind: "call",
    name: ref.name,
    ...(typeArguments ? { typeArguments } : {}),
    ...(bindings && ref.returnType ? { returnType: substituteType(ref.returnType, bindings) } : {}),
    args: await mapAsync(supplied, async (arg, i) => {
      const type = parameters[i]
      return type ? await projectCallArgument(arg, type, ctx) : arg
    }),
  }
}

export const lowerBoundTsCall = async (
  ref: Extract<ModuleValue, { kind: "function" }>,
  node: import("../../lang/ts").CallExpression,
  ctx: ExprLowerCtx,
  lower: (expr: TsExpression, ctx: ExprLowerCtx) => IrExpr | Promise<IrExpr>
): Promise<IrExpr> => {
  const env = ctx.typeEnv
  const explicit = env && node.typeArguments && (await mapAsync(node.typeArguments, async (type) => await lowerTypeNode(ctx.ts, type, env, ctx.realMode)))
  const params = ref.typeParameters ?? []
  const bindings = explicit && callTypeBindings(params, ref.parameters, [], ctx.typeDecls, explicit)
  const parameterTypes = bindings ? ref.parameters.map((type) => substituteType(type, bindings)) : ref.parameters
  const args = await mapAsync(node.arguments, async (arg, i) => await lower(arg, { ...ctx, expectedType: parameterTypes[i] }))
  return (await lowerBoundCall(ref, args, ctx, explicit))!
}

export const boundContractCall = (ref: ModuleValue | undefined, args: readonly IrExpr[]): IrExpr | undefined =>
  ref?.kind === "function"
    ? {
        kind: "call",
        name: ref.name,
        args: withOptionalArguments(ref, args),
        parameterTypes: ref.parameters,
        ...(ref.typeParameters ? { typeParameters: ref.typeParameters } : {}),
        ...(ref.returnType ? { returnType: ref.returnType } : {}),
      }
    : undefined

export const boundConstant = (ref: ModuleValue | undefined, ctx: ExprLowerCtx, position: number): IrExpr | undefined => {
  if (ref?.kind === "constant") return { kind: "var", name: ref.name }
  if (ref?.kind === "enum-member") return ref.member.stringValue !== undefined ? { kind: "string", value: ref.member.stringValue } : { kind: "var", name: ref.member.ctor }
  if (ref?.kind === "unresolved-enum") {
    ctx.addTrustNote({ kind: "unlowerable-expr", name: ref.property, reason: ref.reason, filePath: ctx.filePath, line: ctx.lineOfPos(position) })
    return { kind: "raw", code: "/* unlowerable-enum */ __Unlowerable__" }
  }
  return undefined
}
