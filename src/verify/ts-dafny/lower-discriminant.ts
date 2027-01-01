import { instDecl } from "./lower-type-shapes"
import { joinValueTypes } from "./lower-value-types"
import { PRIM_BOOL, PRIM_INT, PRIM_REAL, PRIM_STRING } from "./lower-types"
import type { IrExpr, IrType, IrTypeDecl, IrVariant } from "./types"

export type Discriminant = NonNullable<IrVariant["tag"]>

export const discriminantValue = (e: IrExpr): Discriminant | undefined => {
  if (e.kind === "string" || e.kind === "bool") return e.value
  if ((e.kind === "int" && e.raw === undefined) || e.kind === "real") return Number.isFinite(e.value) ? e.value : undefined
  if (e.kind === "unop" && e.op === "-") {
    const inner = discriminantValue(e.expr)
    return typeof inner === "number" ? -inner : undefined
  }
  return undefined
}

export const discriminantLiteral = (tag: Discriminant, real = false): IrExpr => {
  if (typeof tag === "string") return { kind: "string", value: tag }
  if (typeof tag === "boolean") return { kind: "bool", value: tag }
  return real || !Number.isSafeInteger(tag) ? { kind: "real", value: tag } : { kind: "int", value: tag }
}

export const discriminantType = (variants: readonly IrVariant[]): IrType | undefined => {
  const value = variants[0]?.tag
  if (typeof value === "string") return PRIM_STRING
  if (typeof value === "boolean") return PRIM_BOOL
  if (typeof value === "number") return variants.every((v) => typeof v.tag === "number" && Number.isSafeInteger(v.tag)) ? PRIM_INT : PRIM_REAL
  return undefined
}

export const modelFieldType = (type: IrType, key: string, decls: ReadonlyMap<string, IrTypeDecl> | undefined): IrType | undefined => {
  const d = instDecl(type, decls)
  if (d?.kind === "record") return d.fields.find((field) => field.name === key)?.type
  if (d?.kind !== "datatype") return undefined
  if (d.tagField === key) return discriminantType(d.variants)
  const fields = d.variants.flatMap((v) => v.fields.filter((f) => f.name === key))
  return fields.length === 0 ? undefined : fields.map((f) => f.type).reduce((a, b) => joinValueTypes(a, b, decls))
}

/** Extract an observable discriminant value from the runtime constructor.
 * Checking the constructor also keeps receiver well-formedness obligations. */
export const readDiscriminant = (receiver: IrExpr, field: string, type: IrType, decls: ReadonlyMap<string, IrTypeDecl>): IrExpr | undefined => {
  const declaration = instDecl(type, decls)
  if (declaration?.kind !== "datatype" || declaration.tagField !== field) return undefined
  const variants = declaration.variants
  const last = variants.at(-1)?.tag
  if (last === undefined) return undefined
  const actual = discriminantType(variants)
  const real = actual?.kind === "prim" && actual.name === "real"
  return variants.reduceRight<IrExpr>(
    (otherwise, branch) =>
      branch.tag === undefined
        ? otherwise
        : { kind: "ternary", cond: { kind: "isVariant", target: receiver, ctorName: branch.name }, thenExpr: discriminantLiteral(branch.tag, real), elseExpr: otherwise },
    discriminantLiteral(last, real)
  )
}
