import type { refinementPredicates } from "./emit-refinements"
import { resolveTypeAlias, UNKNOWN_TYPE } from "./lower-types"
import type { IrType, IrTypeDecl } from "./types"

export interface EmitTypeEnv {
  readonly refinements?: ReturnType<typeof refinementPredicates>
  readonly typeDecls: ReadonlyMap<string, IrTypeDecl>
  readonly fnReturnTypes: ReadonlyMap<string, IrType>
  readonly constTypes: ReadonlyMap<string, IrType>
}

export interface EmitCtx {
  readonly inFrame?: true
  readonly bigintArithmetic?: boolean
  readonly realNames: ReadonlySet<string>
  readonly stringNames: ReadonlySet<string>
  readonly varTypes: ReadonlyMap<string, IrType>
  readonly retType: IrType
  readonly resultIdentity?: string
  readonly env: EmitTypeEnv
}

export const isStringIrType = (t: IrType | undefined, typeDecls: ReadonlyMap<string, IrTypeDecl>): boolean => {
  const resolved = resolveTypeAlias(t ?? UNKNOWN_TYPE, typeDecls)
  return resolved.kind === "prim" && resolved.name === "string"
}

export const withEmitBindings = (ctx: EmitCtx, bindings: readonly { readonly name: string; readonly type?: IrType | undefined }[]): EmitCtx => {
  const stringNames = new Set(ctx.stringNames)
  const varTypes = new Map(ctx.varTypes)
  for (const { name, type } of bindings) {
    if (isStringIrType(type, ctx.env.typeDecls)) stringNames.add(name)
    else stringNames.delete(name)
    if (type !== undefined) varTypes.set(name, type)
    else varTypes.delete(name)
  }
  return { ...ctx, stringNames, varTypes }
}
